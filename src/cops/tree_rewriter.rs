//! A cop-local corrector with the semantics of RuboCop's `Corrector`, i.e.
//! the Parser gem's `Source::TreeRewriter` (parser 3.3.14.0) with
//! `different_replacements: :raise, swallowed_insertions: :raise,
//! crossing_deletions: :accept` (and `crossing_insertions`, which has no
//! policy, raising).
//!
//! Cops whose corrections combine several edits that may touch or nest use
//! it to produce exactly the edit list upstream reports
//! (`Corrector#as_replacements`, i.e. `ordered_replacements`) and to detect
//! the `Parser::ClobberingError`s upstream raises. It only collects edits
//! for one offense; it is not the run's corrector (milestone 2 owns that).
//!
//! Positions are byte offsets into the raw source. Upstream works in
//! character offsets, which order the same way.

use crate::offense::Edit;

/// `Parser::ClobberingError`, or an invalid range (`IndexError`,
/// `ArgumentError`): upstream raises in either case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clobbering;

#[derive(Debug, Clone)]
struct Action {
    begin: i64,
    end: i64,
    insert_before: Vec<u8>,
    replacement: Option<Vec<u8>>,
    insert_after: Vec<u8>,
    children: Vec<Action>,
}

type R<T> = Result<T, Clobbering>;

impl Action {
    fn new(begin: i64, end: i64) -> Action {
        Action {
            begin,
            end,
            insert_before: vec![],
            replacement: None,
            insert_after: vec![],
            children: vec![],
        }
    }

    fn empty(&self) -> bool {
        self.insert_before.is_empty()
            && self.insert_after.is_empty()
            && self.children.is_empty()
            && self
                .replacement
                .as_ref()
                .is_none_or(|r| r.is_empty() && self.begin == self.end)
    }

    fn insertion(&self) -> bool {
        !self.insert_before.is_empty()
            || !self.insert_after.is_empty()
            || self.replacement.as_ref().is_some_and(|r| !r.is_empty())
    }

    fn combine(self, action: Action) -> R<Action> {
        if action.empty() {
            return Ok(self);
        }
        self.do_combine(action)
    }

    /// `with`: a replacement swallows the children (raising for insertions).
    fn with_children(mut self, children: Vec<Action>) -> R<Action> {
        if self.replacement.is_some() {
            if children.iter().any(Action::insertion) {
                return Err(Clobbering);
            }
            self.children = vec![];
        } else {
            self.children = children;
        }
        Ok(self)
    }

    fn do_combine(self, action: Action) -> R<Action> {
        if action.begin == self.begin && action.end == self.end {
            self.merge(action)
        } else {
            self.place_in_hierarchy(action)
        }
    }

    fn place_in_hierarchy(self, action: Action) -> R<Action> {
        let fam = self.analyse_hierarchy(&action)?;
        let mut children = self.children.clone();
        let right: Vec<Action> = children.split_off(fam.right);
        let middle: Vec<Action> = children.split_off(fam.left);
        let left = children;
        if !fam.fusible.is_empty() {
            // fuse_deletions
            let mut others = left;
            let mut fused_begin = action.begin;
            let mut fused_end = action.end;
            for (i, c) in middle.into_iter().enumerate() {
                if fam.fusible.contains(&i) {
                    fused_begin = fused_begin.min(c.begin);
                    fused_end = fused_end.max(c.end);
                } else {
                    others.push(c);
                }
            }
            others.extend(right);
            let without = self.with_children(others)?;
            let mut fused = action;
            fused.begin = fused_begin;
            fused.end = fused_end;
            let children = std::mem::take(&mut fused.children);
            let fused = fused.with_children(children)?;
            return without.do_combine(fused);
        }
        let extra = if fam.parent {
            let parent = middle.into_iter().next().unwrap();
            parent.do_combine(action)?
        } else if !middle.is_empty() {
            let mut a = action;
            let more = std::mem::take(&mut a.children);
            let a = a.with_children(middle)?;
            more.into_iter()
                .try_fold(a, |p, c| p.place_in_hierarchy(c))?
        } else {
            action
        };
        let mut all = left;
        all.push(extra);
        all.extend(right);
        self.with_children(all)
    }

    fn analyse_hierarchy(&self, action: &Action) -> R<Family> {
        let (rb, re) = (action.begin, action.end);
        let n = self.children.len();
        let bsearch = |from: usize, f: &dyn Fn(&Action) -> bool| -> usize {
            (from..n).find(|&i| f(&self.children[i])).unwrap_or(n)
        };
        let mut left = bsearch(0, &|c| c.end > rb);
        let start = if left == 0 { 0 } else { left - 1 };
        let mut right = bsearch(start, &|c| c.begin >= re);
        let center = right as i64 - left as i64;
        let mut fam = Family::default();
        match center {
            0 => {}
            -1 => {
                left -= 1;
                right += 1;
                fam.parent = true;
            }
            _ => {
                let overlap_left = self.children[left].begin.cmp(&rb) as i32;
                let overlap_right = self.children[right - 1].end.cmp(&re) as i32;
                if center == 1 && overlap_left <= 0 && overlap_right >= 0 {
                    fam.parent = true;
                } else {
                    let count = right - left;
                    let mut candidates = vec![];
                    if overlap_left < 0 {
                        candidates.push(0);
                    }
                    if overlap_right > 0 && !(count == 1 && overlap_left < 0) {
                        candidates.push(count - 1);
                    }
                    for &i in &candidates {
                        let child = &self.children[left + i];
                        if action.insertion() || child.insertion() {
                            // crossing_insertions: no policy, raises.
                            return Err(Clobbering);
                        }
                    }
                    fam.fusible = candidates;
                }
            }
        }
        fam.left = left;
        fam.right = right;
        Ok(fam)
    }

    fn merge(self, action: Action) -> R<Action> {
        if let (Some(a), Some(b)) = (&self.replacement, &action.replacement)
            && a != b
        {
            return Err(Clobbering);
        }
        let mut insert_before = action.insert_before.clone();
        insert_before.extend_from_slice(&self.insert_before);
        let mut insert_after = self.insert_after.clone();
        insert_after.extend_from_slice(&action.insert_after);
        let replacement = action.replacement.clone().or(self.replacement.clone());
        let mut merged = Action {
            begin: self.begin,
            end: self.end,
            insert_before,
            replacement,
            insert_after,
            children: vec![],
        };
        merged = merged.with_children(self.children)?;
        action
            .children
            .into_iter()
            .try_fold(merged, |p, c| p.place_in_hierarchy(c))
    }

    fn ordered(&self, out: &mut Vec<Edit>) {
        let edit = |b: i64, e: i64, r: &[u8]| Edit {
            begin: b as usize,
            end: e as usize,
            replacement: r.to_vec(),
            replacement_json: None,
        };
        if !self.insert_before.is_empty() {
            out.push(edit(self.begin, self.begin, &self.insert_before));
        }
        if let Some(r) = &self.replacement {
            out.push(edit(self.begin, self.end, r));
        }
        for c in &self.children {
            c.ordered(out);
        }
        if !self.insert_after.is_empty() {
            out.push(edit(self.end, self.end, &self.insert_after));
        }
    }
}

#[derive(Default)]
struct Family {
    left: usize,
    right: usize,
    /// The single child in `left..right` contains the action.
    parent: bool,
    /// Indices (relative to `left`) of children crossing the action.
    fusible: Vec<usize>,
}

/// A corrector for one source of `len` bytes.
pub struct TreeRewriter {
    root: Action,
    len: usize,
}

impl TreeRewriter {
    pub fn new(len: usize) -> TreeRewriter {
        TreeRewriter {
            root: Action::new(-1, len as i64 + 1),
            len,
        }
    }

    fn combine(&mut self, begin: usize, end: usize, f: impl FnOnce(&mut Action)) -> R<()> {
        if begin > end || end > self.len {
            return Err(Clobbering);
        }
        let mut a = Action::new(begin as i64, end as i64);
        f(&mut a);
        let root = std::mem::replace(&mut self.root, Action::new(0, 0));
        self.root = root.combine(a)?;
        Ok(())
    }

    pub fn replace(&mut self, begin: usize, end: usize, content: &[u8]) -> R<()> {
        self.combine(begin, end, |a| a.replacement = Some(content.to_vec()))
    }

    pub fn remove(&mut self, begin: usize, end: usize) -> R<()> {
        self.replace(begin, end, b"")
    }

    /// `insert_before(range, content)`: the action covers the whole range.
    pub fn insert_before(&mut self, begin: usize, end: usize, content: &[u8]) -> R<()> {
        self.combine(begin, end, |a| a.insert_before = content.to_vec())
    }

    #[allow(dead_code)] // for cops that need it
    pub fn insert_after(&mut self, begin: usize, end: usize, content: &[u8]) -> R<()> {
        self.combine(begin, end, |a| a.insert_after = content.to_vec())
    }

    pub fn is_empty(&self) -> bool {
        self.root.empty()
    }

    /// `as_replacements`, as edits.
    pub fn edits(&self) -> Vec<Edit> {
        let mut out = vec![];
        self.root.ordered(&mut out);
        out
    }

    /// `process`: the corrected source.
    pub fn process(&self, src: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(src.len());
        let mut last = 0;
        for e in self.edits() {
            out.extend_from_slice(&src[last.min(e.begin)..e.begin]);
            out.extend_from_slice(&e.replacement);
            last = e.end;
        }
        out.extend_from_slice(&src[last..]);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edits(r: &TreeRewriter) -> Vec<(usize, usize, String)> {
        r.edits()
            .into_iter()
            .map(|e| (e.begin, e.end, String::from_utf8(e.replacement).unwrap()))
            .collect()
    }

    #[test]
    fn insertion_and_nested_replacements() {
        let mut r = TreeRewriter::new(35);
        r.insert_before(0, 35, b"bar = ").unwrap();
        r.replace(9, 16, b"1").unwrap();
        r.replace(24, 31, b"2").unwrap();
        r.insert_before(32, 35, b"      ").unwrap();
        assert_eq!(
            edits(&r),
            vec![
                (0, 0, "bar = ".into()),
                (9, 16, "1".into()),
                (24, 31, "2".into()),
                (32, 32, "      ".into())
            ]
        );
    }

    #[test]
    fn crossing_deletions_fuse() {
        let mut r = TreeRewriter::new(20);
        r.remove(2, 6).unwrap();
        r.remove(4, 9).unwrap();
        r.remove(4, 9).unwrap();
        assert_eq!(edits(&r), vec![(2, 9, String::new())]);
    }

    #[test]
    fn clobbering() {
        let mut r = TreeRewriter::new(20);
        r.replace(2, 6, b"x").unwrap();
        assert!(r.replace(2, 6, b"y").is_err());
        let mut r = TreeRewriter::new(20);
        r.insert_before(4, 8, b"x").unwrap();
        assert!(r.remove(2, 10).is_err());
        let mut r = TreeRewriter::new(20);
        r.insert_before(4, 8, b"x").unwrap();
        assert!(r.remove(2, 6).is_err());
    }

    #[test]
    fn processes() {
        let src = b"if a\n  b = 1\nend\n";
        let mut r = TreeRewriter::new(src.len());
        r.insert_before(0, 16, b"b = ").unwrap();
        r.replace(7, 12, b"1").unwrap();
        assert_eq!(r.process(src), b"b = if a\n  1\nend\n");
    }
}
