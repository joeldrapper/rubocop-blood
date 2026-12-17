//! The single corrector: a port of Parser's `Source::TreeRewriter` (parser
//! 3.3.14.0, `lib/parser/source/tree_rewriter{,/action}.rb`) with the policy
//! RuboCop's `Cop::Corrector` gives it: `different_replacements: :raise`,
//! `swallowed_insertions: :raise`, `crossing_deletions: :accept`, and
//! `crossing_insertions` (not in the policy hash, so) `:raise`.
//!
//! Every correction in a run goes through this type: each offense's
//! correction is a `Corrector`, a cop's corrections are merged into the cop's
//! own (`Cop::Base#apply_correction`), and the cops' correctors are merged
//! into the file's in team order (`Cop::Team#collate_corrections`), native
//! cops and Ruby bridge cops alike. Merging is where conflicts are decided,
//! so the action tree, not a flat list of edits, is what has to match
//! upstream: two insertions at one position combine, while two different
//! replacements of one range clobber.
//!
//! Positions are byte offsets into the source the cops inspected. Upstream's
//! are character offsets into `Buffer#source`; the mapping between the two is
//! monotonic and injective, so every comparison the tree makes (and so its
//! shape and every policy decision) is the same in both.

// Parts of the cop-facing API (swap, wrap, ...) are for cops as they are
// ported.
#![allow(dead_code)]

use std::sync::Arc;

/// `Parser::ClobberingError`: the merge would lose or mix up a correction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Clobbering;

/// Why a corrector call failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CorrectorError {
    /// `Parser::ClobberingError`.
    Clobbering,
    /// `IndexError`: the range is outside the source.
    OutOfBounds,
}

impl From<Clobbering> for CorrectorError {
    fn from(_: Clobbering) -> Self {
        CorrectorError::Clobbering
    }
}

/// An action's replacement: the text, and for an object a cop passed that
/// is not a String (`corrector.replace(range, :sym)`, an upstream bug) that
/// object's class. Parser keeps the object as it is: two replacements are
/// equal only when both are (a Symbol never equals a String), `process`
/// joins it into the source as its text, and rubocop-md's
/// `Document#corrected_source` calls `gsub!` on it, which raises.
///
/// `encoding` is the Ruby encoding of a String replacement whose cop tagged
/// it ([`Corrector::replace_encoded`]); see [`RubyEncoding`].
#[derive(Debug, Clone)]
struct Replacement {
    text: Vec<u8>,
    class: Option<Arc<str>>,
    encoding: Option<RubyEncoding>,
}

impl Replacement {
    fn string(text: Vec<u8>) -> Replacement {
        Replacement {
            text,
            class: None,
            encoding: None,
        }
    }
}

/// `String#==` as far as it is modelled: the same bytes (and class), and,
/// for non-ASCII text, the same encoding (Ruby's strings are not
/// comparable otherwise). An untagged replacement's encoding is unknown
/// here, so it compares by its bytes alone, as it always did.
impl PartialEq for Replacement {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
            && self.class == other.class
            && match (self.encoding, other.encoding) {
                (Some(a), Some(b)) => a == b || self.text.is_ascii(),
                _ => true,
            }
    }
}

impl Eq for Replacement {}

/// The Ruby encoding of a replacement String, for the one place upstream's
/// corrector can fail on encodings: `TreeRewriter#process` builds the new
/// source with `chunks.join`, the unchanged runs of `Buffer#source` (UTF-8,
/// or ASCII-8BIT for a `# encoding: binary` file) between the
/// replacements. `Array#join` takes the encoding of the first chunk that
/// is not ASCII-only; a later non-ASCII chunk in another encoding raises
/// `Encoding::CompatibilityError` (`incompatible character encodings: <so
/// far> and <chunk>`), which nothing in RuboCop rescues: the run ends with
/// status 2 (see [`Corrector::incompatible_encodings`]). ASCII-only chunks
/// never matter.
///
/// Opt-in: a cop tags a replacement only where its Ruby string is known to
/// be in an encoding that can differ from the source's (a `"\u00e9"` value
/// Parser forces to UTF-8 in a binary file). An untagged replacement counts
/// as being in the source's encoding, so a corrector without tags never
/// fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RubyEncoding {
    Utf8,
    /// ASCII-8BIT (`# encoding: binary`).
    Binary,
}

impl RubyEncoding {
    /// `Encoding#to_s`, as the error message has it (Ruby 3.3).
    pub fn name(self) -> &'static str {
        match self {
            RubyEncoding::Utf8 => "UTF-8",
            RubyEncoding::Binary => "ASCII-8BIT",
        }
    }
}

/// One of `ordered_replacements`: `(begin, end, text, class)`, the class
/// of a replacement that is not a String.
type Ordered = (i64, i64, Vec<u8>, Option<Arc<str>>);

/// `TreeRewriter::Action`: immutable, shared between trees.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Action {
    begin: i64,
    end: i64,
    insert_before: Vec<u8>,
    replacement: Option<Replacement>,
    insert_after: Vec<u8>,
    children: Vec<Arc<Action>>,
}

/// The policy events `Action` reports to the enforcer.
#[derive(Clone, Copy)]
enum Event {
    CrossingDeletions,
    CrossingInsertions,
    DifferentReplacements,
    SwallowedInsertions,
}

/// RuboCop's `Corrector` policy.
fn enforce(event: Event) -> Result<(), Clobbering> {
    match event {
        Event::CrossingDeletions => Ok(()),
        Event::CrossingInsertions | Event::DifferentReplacements | Event::SwallowedInsertions => {
            Err(Clobbering)
        }
    }
}

/// A plain-data view of an action, for the bridge protocol and tests:
/// `[begin, end, insert_before, replacement, insert_after, children]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub begin: usize,
    pub end: usize,
    pub insert_before: Vec<u8>,
    pub replacement: Option<Vec<u8>>,
    /// The class of a replacement that is not a String (`"Symbol"`); see
    /// [`Corrector::replace_object`].
    pub replacement_class: Option<Arc<str>>,
    pub insert_after: Vec<u8>,
    pub children: Vec<Node>,
}

#[derive(Default)]
struct Family {
    parent: Option<Arc<Action>>,
    left: Vec<Arc<Action>>,
    right: Vec<Arc<Action>>,
    fusible: Option<Vec<Arc<Action>>>,
    child: Option<Vec<Arc<Action>>>,
}

impl Action {
    fn leaf(begin: i64, end: i64) -> Action {
        Action {
            begin,
            end,
            insert_before: vec![],
            replacement: None,
            insert_after: vec![],
            children: vec![],
        }
    }

    fn range_empty(&self) -> bool {
        self.begin == self.end
    }

    /// `Action#empty?`
    fn is_empty(&self) -> bool {
        self.insert_before.is_empty()
            && self.insert_after.is_empty()
            && self.children.is_empty()
            && self
                .replacement
                .as_ref()
                .is_none_or(|r| r.text.is_empty() && self.range_empty())
    }

    /// `Action#insertion?`
    fn is_insertion(&self) -> bool {
        !self.insert_before.is_empty()
            || !self.insert_after.is_empty()
            || self
                .replacement
                .as_ref()
                .is_some_and(|r| !r.text.is_empty())
    }

    /// `Action#combine`
    fn combine(self: &Arc<Self>, action: &Arc<Action>) -> Result<Arc<Action>, Clobbering> {
        if action.is_empty() {
            return Ok(self.clone());
        }
        self.do_combine(action)
    }

    fn do_combine(self: &Arc<Self>, action: &Arc<Action>) -> Result<Arc<Action>, Clobbering> {
        if action.begin == self.begin && action.end == self.end {
            self.merge(action)
        } else {
            self.place_in_hierarchy(action)
        }
    }

    /// `Action#with`: a copy with some attributes changed. Giving it a
    /// replacement swallows its children (`swallow`).
    fn with(
        &self,
        range: Option<(i64, i64)>,
        children: Option<Vec<Arc<Action>>>,
        insert_before: Option<Vec<u8>>,
        replacement: Option<Option<Replacement>>,
        insert_after: Option<Vec<u8>>,
    ) -> Result<Action, Clobbering> {
        let (begin, end) = range.unwrap_or((self.begin, self.end));
        let replacement = replacement.unwrap_or_else(|| self.replacement.clone());
        let mut children = children.unwrap_or_else(|| self.children.clone());
        if replacement.is_some() {
            children = swallow(children)?;
        }
        Ok(Action {
            begin,
            end,
            insert_before: insert_before.unwrap_or_else(|| self.insert_before.clone()),
            replacement,
            insert_after: insert_after.unwrap_or_else(|| self.insert_after.clone()),
            children,
        })
    }

    fn with_children(&self, children: Vec<Arc<Action>>) -> Result<Arc<Action>, Clobbering> {
        Ok(Arc::new(self.with(
            None,
            Some(children),
            None,
            None,
            None,
        )?))
    }

    fn place_in_hierarchy(
        self: &Arc<Self>,
        action: &Arc<Action>,
    ) -> Result<Arc<Action>, Clobbering> {
        let family = self.analyse_hierarchy(action)?;
        if let Some(fusible) = family.fusible {
            let mut others = family.left;
            others.extend(family.child.unwrap_or_default());
            others.extend(family.right);
            return self.fuse_deletions(action, fusible, others);
        }
        let extra = if let Some(parent) = family.parent {
            parent.do_combine(action)?
        } else if let Some(child) = family.child {
            action
                .with_children(child)?
                .combine_children(&action.children)?
        } else {
            action.clone()
        };
        let mut children = family.left;
        children.push(extra);
        children.extend(family.right);
        self.with_children(children)
    }

    fn combine_children(self: Arc<Self>, more: &[Arc<Action>]) -> Result<Arc<Action>, Clobbering> {
        let mut parent = self;
        for child in more {
            parent = parent.place_in_hierarchy(child)?;
        }
        Ok(parent)
    }

    fn fuse_deletions(
        &self,
        action: &Arc<Action>,
        fusible: Vec<Arc<Action>>,
        others: Vec<Arc<Action>>,
    ) -> Result<Arc<Action>, Clobbering> {
        let without = self.with_children(others)?;
        let begin = fusible.iter().map(|a| a.begin).fold(action.begin, i64::min);
        let end = fusible.iter().map(|a| a.end).fold(action.end, i64::max);
        let fused = Arc::new(action.with(Some((begin, end)), None, None, None, None)?);
        without.do_combine(&fused)
    }

    /// `(from...size).bsearch { |i| pred(children[i]) } || size`
    fn bsearch_child_index(&self, from: usize, pred: impl Fn(&Action) -> bool) -> usize {
        from + self.children[from..].partition_point(|c| !pred(c))
    }

    fn analyse_hierarchy(&self, action: &Action) -> Result<Family, Clobbering> {
        let (rb, re) = (action.begin, action.end);
        let mut left_index = self.bsearch_child_index(0, |c| c.end > rb);
        let start = left_index.saturating_sub(1);
        let mut right_index = self.bsearch_child_index(start, |c| c.begin >= re);
        let center = right_index as i64 - left_index as i64;
        let mut family = Family::default();
        match center {
            0 => {}
            -1 => {
                left_index -= 1;
                right_index += 1;
                family.parent = Some(self.children[left_index].clone());
            }
            _ => {
                let overlap_left = self.children[left_index].begin.cmp(&rb);
                let overlap_right = self.children[right_index - 1].end.cmp(&re);
                use std::cmp::Ordering::*;
                if center == 1 && overlap_left != Greater && overlap_right != Less {
                    family.parent = Some(self.children[left_index].clone());
                } else {
                    let mut contained: Vec<Arc<Action>> =
                        self.children[left_index..right_index].to_vec();
                    let first = if overlap_left == Less {
                        Some(contained.remove(0))
                    } else {
                        None
                    };
                    let last = if overlap_right == Greater {
                        contained.pop()
                    } else {
                        None
                    };
                    family.fusible = check_fusible(action, first, last)?;
                    family.child = Some(contained);
                }
            }
        }
        family.left = self.children[..left_index].to_vec();
        family.right = self.children[right_index..].to_vec();
        Ok(family)
    }

    fn merge(self: &Arc<Self>, action: &Arc<Action>) -> Result<Arc<Action>, Clobbering> {
        if let (Some(a), Some(b)) = (&self.replacement, &action.replacement)
            && a != b
        {
            enforce(Event::DifferentReplacements)?;
        }
        let mut before = action.insert_before.clone();
        before.extend_from_slice(&self.insert_before);
        let mut after = self.insert_after.clone();
        after.extend_from_slice(&action.insert_after);
        let replacement = action
            .replacement
            .clone()
            .or_else(|| self.replacement.clone());
        Arc::new(self.with(None, None, Some(before), Some(replacement), Some(after))?)
            .combine_children(&action.children)
    }

    /// `Action#ordered_replacements`, with the class of each replacement
    /// that is not a String (insertions always are: `wrap` calls `to_s`).
    fn ordered_replacements(&self, out: &mut Vec<Ordered>) {
        if !self.insert_before.is_empty() {
            out.push((self.begin, self.begin, self.insert_before.clone(), None));
        }
        if let Some(r) = &self.replacement {
            out.push((self.begin, self.end, r.text.clone(), r.class.clone()));
        }
        for c in &self.children {
            c.ordered_replacements(out);
        }
        if !self.insert_after.is_empty() {
            out.push((self.end, self.end, self.insert_after.clone(), None));
        }
    }

    /// [`Action::ordered_replacements`] with each text's encoding tag
    /// (insertions are never tagged).
    fn ordered_replacements_encoded(
        &self,
        out: &mut Vec<(i64, i64, Vec<u8>, Option<RubyEncoding>)>,
    ) {
        if !self.insert_before.is_empty() {
            out.push((self.begin, self.begin, self.insert_before.clone(), None));
        }
        if let Some(r) = &self.replacement {
            out.push((self.begin, self.end, r.text.clone(), r.encoding));
        }
        for c in &self.children {
            c.ordered_replacements_encoded(out);
        }
        if !self.insert_after.is_empty() {
            out.push((self.end, self.end, self.insert_after.clone(), None));
        }
    }

    /// The bridge's form; an encoding tag does not survive it (the bridge
    /// sends only Ruby cops' correctors, which are untagged).
    fn to_node(&self) -> Node {
        Node {
            begin: self.begin as usize,
            end: self.end as usize,
            insert_before: self.insert_before.clone(),
            replacement: self.replacement.as_ref().map(|r| r.text.clone()),
            replacement_class: self.replacement.as_ref().and_then(|r| r.class.clone()),
            insert_after: self.insert_after.clone(),
            children: self.children.iter().map(|c| c.to_node()).collect(),
        }
    }

    fn from_node(n: &Node) -> Arc<Action> {
        Arc::new(Action {
            begin: n.begin as i64,
            end: n.end as i64,
            insert_before: n.insert_before.clone(),
            replacement: n.replacement.as_ref().map(|t| Replacement {
                text: t.clone(),
                class: n.replacement_class.clone(),
                encoding: None,
            }),
            insert_after: n.insert_after.clone(),
            children: n.children.iter().map(Action::from_node).collect(),
        })
    }
}

/// `Action#swallow`: a replacement drops the actions inside it, which may
/// not insert anything.
fn swallow(children: Vec<Arc<Action>>) -> Result<Vec<Arc<Action>>, Clobbering> {
    if children.iter().any(|c| c.is_insertion()) {
        enforce(Event::SwallowedInsertions)?;
    }
    Ok(vec![])
}

/// `Action#check_fusible`
fn check_fusible(
    action: &Action,
    first: Option<Arc<Action>>,
    last: Option<Arc<Action>>,
) -> Result<Option<Vec<Arc<Action>>>, Clobbering> {
    let fusible: Vec<Arc<Action>> = first.into_iter().chain(last).collect();
    if fusible.is_empty() {
        return Ok(None);
    }
    for child in &fusible {
        let kind = if action.is_insertion() || child.is_insertion() {
            Event::CrossingInsertions
        } else {
            Event::CrossingDeletions
        };
        enforce(kind)?;
    }
    Ok(Some(fusible))
}

/// `RuboCop::Cop::Corrector`: a `TreeRewriter` over one source of `len`
/// bytes. Cheap to clone (the tree is shared).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Corrector {
    len: usize,
    root: Arc<Action>,
}

impl Corrector {
    pub fn new(len: usize) -> Corrector {
        Corrector {
            len,
            root: Arc::new(Action::leaf(-1, len as i64 + 1)),
        }
    }

    /// A corrector holding the actions `children` (the root's children, as
    /// the bridge sends them).
    pub fn from_nodes(len: usize, children: &[Node]) -> Corrector {
        let mut root = Action::leaf(-1, len as i64 + 1);
        root.children = children.iter().map(Action::from_node).collect();
        Corrector {
            len,
            root: Arc::new(root),
        }
    }

    pub fn nodes(&self) -> Vec<Node> {
        self.root.children.iter().map(|c| c.to_node()).collect()
    }

    pub fn source_len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_empty()
    }

    fn combine(
        &mut self,
        begin: usize,
        end: usize,
        insert_before: Vec<u8>,
        replacement: Option<Replacement>,
        insert_after: Vec<u8>,
    ) -> Result<(), CorrectorError> {
        if begin > end || end > self.len {
            return Err(CorrectorError::OutOfBounds);
        }
        let action = Arc::new(Action {
            begin: begin as i64,
            end: end as i64,
            insert_before,
            replacement,
            insert_after,
            children: vec![],
        });
        self.root = self.root.combine(&action)?;
        Ok(())
    }

    pub fn replace(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
    ) -> Result<(), CorrectorError> {
        let r = Replacement::string(content.into());
        self.combine(begin, end, vec![], Some(r), vec![])
    }

    /// `replace` with an object that is not a String, of class `class`
    /// (`"Symbol"`, `"Array"`) and written as `text` (`[object].join`):
    /// what an upstream cop does with `corrector.replace(range, :sym)`.
    /// It rewrites a Ruby file like the String `text`, but never equals a
    /// String replacement, and a Markdown file can't be rewritten with it
    /// ([`Corrector::object_replacement`]).
    pub fn replace_object(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
        class: &str,
    ) -> Result<(), CorrectorError> {
        let r = Replacement {
            text: content.into(),
            class: Some(Arc::from(class)),
            encoding: None,
        };
        self.combine(begin, end, vec![], Some(r), vec![])
    }

    /// `replace` with a String whose Ruby encoding is `encoding`, which can
    /// differ from the source's (see [`RubyEncoding`]): it rewrites the
    /// file like [`Corrector::replace`], but takes part in
    /// [`Corrector::incompatible_encodings`]. Only worth calling for
    /// non-ASCII `content`.
    pub fn replace_encoded(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
        encoding: RubyEncoding,
    ) -> Result<(), CorrectorError> {
        let r = Replacement {
            text: content.into(),
            class: None,
            encoding: Some(encoding),
        };
        self.combine(begin, end, vec![], Some(r), vec![])
    }

    /// `replace(range, content.to_sym)`.
    pub fn replace_symbol(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
    ) -> Result<(), CorrectorError> {
        self.replace_object(begin, end, content, "Symbol")
    }

    pub fn wrap(
        &mut self,
        begin: usize,
        end: usize,
        before: impl Into<Vec<u8>>,
        after: impl Into<Vec<u8>>,
    ) -> Result<(), CorrectorError> {
        self.combine(begin, end, before.into(), None, after.into())
    }

    pub fn remove(&mut self, begin: usize, end: usize) -> Result<(), CorrectorError> {
        self.replace(begin, end, Vec::new())
    }

    pub fn insert_before(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
    ) -> Result<(), CorrectorError> {
        self.wrap(begin, end, content, Vec::new())
    }

    pub fn insert_after(
        &mut self,
        begin: usize,
        end: usize,
        content: impl Into<Vec<u8>>,
    ) -> Result<(), CorrectorError> {
        self.wrap(begin, end, Vec::new(), content)
    }

    /// `Corrector#swap`, with the ranges' text taken from `source`.
    pub fn swap(
        &mut self,
        source: &[u8],
        r1: (usize, usize),
        r2: (usize, usize),
    ) -> Result<(), CorrectorError> {
        let text = |r: (usize, usize)| source.get(r.0..r.1).map(<[u8]>::to_vec);
        let (t1, t2) = (
            text(r1).ok_or(CorrectorError::OutOfBounds)?,
            text(r2).ok_or(CorrectorError::OutOfBounds)?,
        );
        if r1.1 == r2.0 {
            self.insert_before(r1.0, r1.1, t2)?;
            self.remove(r2.0, r2.1)
        } else if r2.1 == r1.0 {
            self.insert_before(r2.0, r2.1, t1)?;
            self.remove(r1.0, r1.1)
        } else {
            self.replace(r1.0, r1.1, t2)?;
            self.replace(r2.0, r2.1, t1)
        }
    }

    /// `TreeRewriter#merge!`. On `Err` the corrector is unchanged (upstream
    /// assigns the new root only once the combination succeeded).
    pub fn merge(&mut self, other: &Corrector) -> Result<(), Clobbering> {
        self.root = self.root.combine(&other.root)?;
        Ok(())
    }

    /// `TreeRewriter#as_replacements`: `(begin, end, text)`, in order.
    pub fn as_replacements(&self) -> Vec<(usize, usize, Vec<u8>)> {
        let mut out = vec![];
        self.root.ordered_replacements(&mut out);
        out.into_iter()
            .map(|(b, e, t, _)| (b.max(0) as usize, e.max(0) as usize, t))
            .collect()
    }

    /// The class of the first of `as_replacements` that is not a String,
    /// if any: rubocop-md's `Document#corrected_source` raises
    /// `NoMethodError` on it (``undefined method `gsub!' for an instance of
    /// Symbol``).
    pub fn object_replacement(&self) -> Option<Arc<str>> {
        let mut out = vec![];
        self.root.ordered_replacements(&mut out);
        out.into_iter().find_map(|(_, _, _, class)| class)
    }

    /// The message of the `Encoding::CompatibilityError` upstream's
    /// `TreeRewriter#process` raises on this corrector (see
    /// [`RubyEncoding`]), for a source of `len` bytes in `source` encoding
    /// whose run `begin..end` is ASCII-only when `ascii(begin, end)`.
    /// Untagged replacements are in `source` encoding, so this is `None`
    /// for a corrector with no [`Corrector::replace_encoded`] replacement.
    ///
    /// Not modelled: the same error from `Action#merge` interpolating two
    /// insertions on one range (no tagged replacement is an insertion).
    pub fn incompatible_encodings(
        &self,
        len: usize,
        source: RubyEncoding,
        ascii: impl Fn(usize, usize) -> bool,
    ) -> Option<String> {
        fn tagged(a: &Action) -> bool {
            a.replacement.as_ref().is_some_and(|r| r.encoding.is_some())
                || a.children.iter().any(|c| tagged(c))
        }
        if !tagged(&self.root) {
            return None;
        }
        let mut out = vec![];
        self.root.ordered_replacements_encoded(&mut out);
        // `chunks.join`: the encoding of the first non-ASCII chunk, once
        // there is one.
        let mut result: Option<RubyEncoding> = None;
        let mut append = |enc: RubyEncoding, is_ascii: bool| -> Option<String> {
            if is_ascii {
                return None;
            }
            match result {
                None => result = Some(enc),
                Some(r) if r != enc => {
                    return Some(format!(
                        "incompatible character encodings: {} and {}",
                        r.name(),
                        enc.name()
                    ));
                }
                Some(_) => {}
            }
            None
        };
        let mut last_end = 0usize;
        for (b, e, text, enc) in out {
            let (b, e) = (
                b.clamp(0, len as i64) as usize,
                e.clamp(0, len as i64) as usize,
            );
            if b > last_end
                && let Some(m) = append(source, ascii(last_end, b))
            {
                return Some(m);
            }
            if let Some(m) = append(enc.unwrap_or(source), text.is_ascii()) {
                return Some(m);
            }
            last_end = e;
        }
        if last_end < len {
            return append(source, ascii(last_end, len));
        }
        None
    }

    /// `TreeRewriter#process` on `source` as is (the bytes the positions
    /// index); see [`Corrector::rewrite_with`] for upstream's line ending and
    /// encoding conversion.
    pub fn rewrite(&self, source: &[u8]) -> Vec<u8> {
        self.rewrite_with(source.len(), |b, e, out| {
            out.extend_from_slice(&source[b..e])
        })
    }

    /// `TreeRewriter#process` over a source of `len` bytes, with `chunk`
    /// writing each unchanged run `begin..end` of it into the output (so a
    /// caller can convert it the way Parser's buffer had it). Replacements
    /// are written as they are.
    pub fn rewrite_with(
        &self,
        len: usize,
        mut chunk: impl FnMut(usize, usize, &mut Vec<u8>),
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        let mut last_end = 0usize;
        for (b, e, text) in self.as_replacements() {
            let b = b.min(len);
            if b > last_end {
                chunk(last_end, b, &mut out);
            }
            out.extend_from_slice(&text);
            last_end = e.min(len);
        }
        if last_end < len {
            chunk(last_end, len, &mut out);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply(
        src: &str,
        f: impl FnOnce(&mut Corrector) -> Result<(), CorrectorError>,
    ) -> Result<String, CorrectorError> {
        let mut c = Corrector::new(src.len());
        f(&mut c)?;
        Ok(String::from_utf8(c.rewrite(src.as_bytes())).unwrap())
    }

    #[test]
    fn insertions_combine() {
        let r = apply("puts(:hello, :world)", |c| {
            c.insert_before(5, 11, "[")?;
            c.insert_after(5, 11, "]")?;
            c.insert_before(5, 11, "{")?;
            c.insert_after(5, 11, "}")
        });
        assert_eq!(r.unwrap(), "puts({[:hello]}, :world)");
    }

    #[test]
    fn different_replacements_clobber() {
        let r = apply("abc", |c| {
            c.replace(0, 1, "x")?;
            c.replace(0, 1, "y")
        });
        assert_eq!(r, Err(CorrectorError::Clobbering));
        let r = apply("abc", |c| {
            c.replace(0, 1, "x")?;
            c.replace(0, 1, "x")
        });
        assert_eq!(r.unwrap(), "xbc");
    }

    #[test]
    fn swallowed_insertions_clobber() {
        let r = apply("abcdef", |c| {
            c.insert_before(2, 3, "!")?;
            c.replace(0, 4, "x")
        });
        assert_eq!(r, Err(CorrectorError::Clobbering));
        // A deletion inside a replacement is swallowed silently.
        let r = apply("abcdef", |c| {
            c.remove(2, 3)?;
            c.replace(0, 4, "x")
        });
        assert_eq!(r.unwrap(), "xef");
    }

    #[test]
    fn crossing_deletions_fuse_and_insertions_clobber() {
        let r = apply("abcdef", |c| {
            c.remove(0, 3)?;
            c.remove(2, 5)
        });
        assert_eq!(r.unwrap(), "f");
        let r = apply("abcdef", |c| {
            c.replace(0, 3, "x")?;
            c.remove(2, 5)
        });
        assert_eq!(r, Err(CorrectorError::Clobbering));
    }

    #[test]
    fn merge_is_transactional() {
        let mut a = Corrector::new(3);
        a.replace(0, 1, "x").unwrap();
        let mut b = Corrector::new(3);
        b.insert_after(2, 3, "!").unwrap();
        b.replace(0, 1, "y").unwrap();
        assert_eq!(a.merge(&b), Err(Clobbering));
        assert_eq!(a.rewrite(b"abc"), b"xbc");
        assert_eq!(Corrector::from_nodes(3, &a.nodes()), a);
    }

    #[test]
    fn symbol_replacements() {
        // Rewritten as their text, and reported for rubocop-md.
        let mut c = Corrector::new(6);
        c.replace_symbol(0, 6, "$stdout").unwrap();
        assert_eq!(c.rewrite(b"STDOUT"), b"$stdout");
        assert_eq!(c.object_replacement().as_deref(), Some("Symbol"));
        let mut s = Corrector::new(6);
        s.replace(0, 6, "$stdout").unwrap();
        assert_eq!(s.object_replacement(), None);
        // A Symbol never equals a String (`@replacement != action.replacement`).
        assert_eq!(s.clone().merge(&c), Err(Clobbering));
        assert_eq!(c.clone().merge(&s), Err(Clobbering));
        let mut c2 = Corrector::new(6);
        c2.replace_symbol(0, 6, "$stdout").unwrap();
        assert!(c2.merge(&c).is_ok());
        assert_eq!(c2.object_replacement().as_deref(), Some("Symbol"));
        // Insertions on the same range keep it (`action.replacement ||
        // @replacement`), whichever comes first.
        let mut w = Corrector::new(6);
        w.wrap(0, 6, "(", ")").unwrap();
        let mut m = w.clone();
        m.merge(&c).unwrap();
        assert_eq!(m.rewrite(b"STDOUT"), b"($stdout)");
        assert_eq!(m.object_replacement().as_deref(), Some("Symbol"));
        let mut m = c.clone();
        m.merge(&w).unwrap();
        assert_eq!(m.object_replacement().as_deref(), Some("Symbol"));
        // A String replacement of the same text after it on a wider range
        // swallows it: an insertion, so that clobbers.
        let mut wide = Corrector::new(8);
        wide.replace_symbol(0, 6, "$stdout").unwrap();
        assert_eq!(wide.replace(0, 8, "x"), Err(CorrectorError::Clobbering));
        // An empty Symbol inside a wider replacement is swallowed silently.
        let mut e = Corrector::new(8);
        e.replace_symbol(2, 2, "").unwrap();
        assert!(e.is_empty());
        let mut e = Corrector::new(8);
        e.replace_symbol(2, 4, "").unwrap();
        e.replace(0, 8, "x").unwrap();
        assert_eq!(e.object_replacement(), None);
        // The class survives the bridge's node form.
        let back = Corrector::from_nodes(6, &m.nodes());
        assert_eq!(back, m);
        assert_eq!(back.nodes()[0].replacement_class.as_deref(), Some("Symbol"));
    }

    #[test]
    fn encoded_replacements_join_like_ruby() {
        use RubyEncoding::{Binary, Utf8};
        let check = |src: &[u8], enc: RubyEncoding, c: &Corrector| {
            c.incompatible_encodings(src.len(), enc, |b, e| src[b..e].is_ascii())
        };
        // Binary source `a/x/y\xff`: a UTF-8 replacement, then a non-ASCII
        // binary chunk (source or replacement) raises, either order.
        let src = b"a/x/y\xff";
        let mut c = Corrector::new(src.len());
        c.replace_encoded(2, 3, "\u{e9}", Utf8).unwrap();
        assert_eq!(
            check(src, Binary, &c).as_deref(),
            Some("incompatible character encodings: UTF-8 and ASCII-8BIT")
        );
        // The file is still rewritten as before by `rewrite`.
        assert_eq!(
            c.rewrite(src),
            "a/\u{e9}/y".bytes().chain([0xff]).collect::<Vec<_>>()
        );
        let src2 = b"\xff/x/";
        let mut c = Corrector::new(src2.len());
        c.replace_encoded(2, 3, "\u{e9}", Utf8).unwrap();
        assert_eq!(
            check(src2, Binary, &c).as_deref(),
            Some("incompatible character encodings: ASCII-8BIT and UTF-8")
        );
        let src3 = b"x y";
        let mut c = Corrector::new(src3.len());
        c.replace_encoded(0, 1, "\u{e9}", Utf8).unwrap();
        c.replace_encoded(2, 3, b"\xff".to_vec(), Binary).unwrap();
        assert_eq!(
            check(src3, Binary, &c).as_deref(),
            Some("incompatible character encodings: UTF-8 and ASCII-8BIT")
        );
        // An untagged replacement is in the source's encoding.
        let mut c = Corrector::new(src3.len());
        c.replace_encoded(0, 1, "\u{e9}", Utf8).unwrap();
        c.replace(2, 3, b"\xff".to_vec()).unwrap();
        assert!(check(src3, Utf8, &c).is_none());
        assert!(check(src3, Binary, &c).is_some());
        // ASCII-only chunks never matter; nor does an all-UTF-8 result.
        let mut c = Corrector::new(src3.len());
        c.replace_encoded(0, 1, "\u{e9}", Utf8).unwrap();
        c.replace_encoded(2, 3, "b", Binary).unwrap();
        assert!(check(src3, Binary, &c).is_none());
        assert!(check(b"x \xff", Utf8, &Corrector::new(3)).is_none());
        // Without a tag nothing is checked, whatever the bytes.
        let mut c = Corrector::new(src.len());
        c.replace(2, 3, "\u{e9}").unwrap();
        assert!(check(src, Binary, &c).is_none());
    }

    #[test]
    fn encoded_replacements_compare_like_ruby_strings() {
        use RubyEncoding::{Binary, Utf8};
        // Same bytes in two encodings: different non-ASCII strings clobber.
        let mut a = Corrector::new(3);
        a.replace_encoded(0, 1, "\u{e9}", Utf8).unwrap();
        let mut b = Corrector::new(3);
        b.replace_encoded(0, 1, "\u{e9}", Binary).unwrap();
        assert_eq!(a.clone().merge(&b), Err(Clobbering));
        // ASCII text is comparable across encodings; untagged text compares
        // by its bytes alone.
        let mut x = Corrector::new(3);
        x.replace_encoded(0, 1, "a", Utf8).unwrap();
        let mut y = Corrector::new(3);
        y.replace_encoded(0, 1, "a", Binary).unwrap();
        assert!(x.merge(&y).is_ok());
        let mut u = Corrector::new(3);
        u.replace(0, 1, "\u{e9}").unwrap();
        assert!(a.merge(&u).is_ok());
    }

    #[test]
    fn swap_adjacent_and_apart() {
        let src = "ab cd";
        assert_eq!(
            apply(src, |c| c.swap(src.as_bytes(), (0, 2), (3, 5))).unwrap(),
            "cd ab"
        );
        assert_eq!(
            apply(src, |c| c.swap(src.as_bytes(), (0, 2), (2, 3))).unwrap(),
            " abcd"
        );
    }
}

/// Upstream's Corrector on random calls and merges
/// (`ruby/gen_corrector_cases.rb`): which correctors raise, which merges
/// clobber, and the rewritten source must all match.
#[cfg(test)]
mod upstream_cases {
    use super::*;
    use serde_json::Value;

    fn call(c: &mut Corrector, call: &[Value]) -> Result<(), CorrectorError> {
        let s = |i: usize| call[i].as_str().unwrap().as_bytes().to_vec();
        let (b, e) = (
            call[1].as_u64().unwrap() as usize,
            call[2].as_u64().unwrap() as usize,
        );
        match call[0].as_str().unwrap() {
            "replace" => c.replace(b, e, s(3)),
            "remove" => c.remove(b, e),
            "insert_before" => c.insert_before(b, e, s(3)),
            "insert_after" => c.insert_after(b, e, s(3)),
            "wrap" => c.wrap(b, e, s(3), s(4)),
            k => panic!("unknown call {k}"),
        }
    }

    #[test]
    fn matches_upstream() {
        let cases: Vec<Value> =
            serde_json::from_str(include_str!("../tests/fixtures/corrector/cases.json")).unwrap();
        assert!(cases.len() > 1000);
        for (i, case) in cases.iter().enumerate() {
            let src = case["src"].as_str().unwrap();
            let mut team = Corrector::new(src.len());
            for k in case["correctors"].as_array().unwrap() {
                let mut c = Corrector::new(src.len());
                let mut raised = false;
                for cl in k["calls"].as_array().unwrap() {
                    match call(&mut c, cl.as_array().unwrap()) {
                        Ok(()) => {}
                        Err(CorrectorError::Clobbering) => {
                            raised = true;
                            break;
                        }
                        Err(e) => panic!("case {i}: {e:?}"),
                    }
                }
                assert_eq!(raised, k["raised"].as_bool().unwrap(), "case {i}: {case}");
                if !raised {
                    let merged = team.merge(&c).is_ok();
                    assert_eq!(merged, k["merged"].as_bool().unwrap(), "case {i}: {case}");
                }
            }
            let out = String::from_utf8(team.rewrite(src.as_bytes())).unwrap();
            assert_eq!(out, case["result"].as_str().unwrap(), "case {i}: {case}");
            let reps: Vec<Value> = team
                .as_replacements()
                .into_iter()
                .map(|(b, e, t)| serde_json::json!([b, e, String::from_utf8(t).unwrap()]))
                .collect();
            assert_eq!(&Value::Array(reps), &case["replacements"], "case {i}");
        }
    }
}
