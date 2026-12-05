//! `Style/HashAsLastArrayItem`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `hash` whose parent is an
//! `array` with square brackets: when it is the array's last element, the
//! element before it is not a hash, and not every element is a hash already
//! in the enforced style, `braces` flags an unbraced hash and `no_braces` a
//! non-empty braced one. Parser-vs-Prism mapping:
//!
//! * A Parser `hash` inside an `array` is a Prism HashNode (braced) or
//!   KeywordHashNode (unbraced, `[1, a: 2]`) element of an ArrayNode. Parser
//!   puts hashes under an `array` nowhere else that matters: implicit arrays
//!   (`a = 1, {b: 2}`) have no `[` and are skipped by `square_brackets?`,
//!   and array patterns are `array_pattern`.
//! * `children.first&.kwsplat_type?` = the first element is an
//!   AssocSplatNode. The anonymous `**` (Parser's `forwarded_kwrestarg`)
//!   counts too: rubocop-ast's `KeywordSplatNode#kwsplat_type?` is true for
//!   it, so `[**]` is not flagged.
//! * `single_line?`/`same_line?` compare the hash's first/last lines and the
//!   hash's and array's first lines; `indent` is the hash's character column
//!   in spaces.
//! * The trailing-comma removal scans Parser's buffer (CRLF as LF) to the
//!   right of the hash over `[ \t]*` then newlines and removes a `,` there.

use super::util::column;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{ArrayNode, Node, Visit};

pub const COP_NAME: &str = "Style/HashAsLastArrayItem";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashAsLastArrayItem),
    notes: "0 diffs: spec corpus; src+default corpus; EnforcedStyle no_braces; TargetRubyVersion 3.4 (parser_prism) both styles; parser_whitequark 3.3; adversarial + ISO-8859-1/Shift_JIS LF/CRLF fixtures (offenses and -a/-A output byte-identical); difftest -a/-A repos and -A specs 0 diffs",
};

const MSG_BRACES: &str = "Wrap hash in `{` and `}`.";
const MSG_NO_BRACES: &str = "Omit the braces around the hash.";

pub struct HashAsLastArrayItem;

pub struct Cfg {
    braces: bool,
}

impl super::NativeCop for HashAsLastArrayItem {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let braces = match cop_config.str("EnforcedStyle") {
            Some("braces") => true,
            Some("no_braces") => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Cfg { braces }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            braces: self.braces,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    braces: bool,
    offenses: Vec<Offense>,
}

/// A Parser `hash`: `Some(braced)`.
fn hash_kind(node: &Node<'_>) -> Option<bool> {
    if node.as_hash_node().is_some() {
        Some(true)
    } else if node.as_keyword_hash_node().is_some() {
        Some(false)
    } else {
        None
    }
}

impl Walker<'_, '_> {
    fn on_array(&mut self, array: &ArrayNode<'_>) {
        if array.opening_loc().is_none_or(|l| l.as_slice() != b"[") {
            return;
        }
        let elements: Vec<Node<'_>> = array.elements().iter().collect();
        let Some(last) = elements.last() else {
            return;
        };
        let Some(braced) = hash_kind(last) else {
            return;
        };
        let pairs: Vec<Node<'_>> = match (last.as_hash_node(), last.as_keyword_hash_node()) {
            (Some(h), _) => h.elements().iter().collect(),
            (_, Some(h)) => h.elements().iter().collect(),
            _ => unreachable!(),
        };
        if pairs
            .first()
            .is_some_and(|p| p.as_assoc_splat_node().is_some())
        {
            return;
        }
        if elements
            .iter()
            .all(|e| hash_kind(e).is_some_and(|b| b == self.braces))
        {
            return;
        }
        if elements.len() >= 2 && hash_kind(&elements[elements.len() - 2]).is_some() {
            return;
        }
        let loc = last.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self.braces {
            if braced {
                return;
            }
            self.check_braces(array, begin, end);
        } else {
            if !braced || pairs.is_empty() {
                return;
            }
            self.check_no_braces(begin, end);
        }
    }

    fn check_braces(&mut self, array: &ArrayNode<'_>, begin: usize, end: usize) {
        let src = self.file.source;
        let idx = src.line_index();
        let mut c = Corrector::new(src.raw.len());
        let first_line = idx.line_of(begin);
        let single_line = first_line == idx.line_of(end);
        let same_line = first_line == idx.line_of(array.location().start() as usize);
        let res = if single_line || same_line {
            c.wrap(begin, end, "{", "}")
        } else {
            let indent = " ".repeat(column(src, begin));
            c.wrap(begin, end, format!("{{\n{indent}"), format!("\n{indent}}}"))
        };
        res.expect("wrap of a node range");
        self.push(MSG_BRACES, begin, end, c);
    }

    fn check_no_braces(&mut self, begin: usize, end: usize) {
        let raw = &self.file.source.raw;
        let mut c = Corrector::new(raw.len());
        // `range_with_surrounding_space(side: :right)`: `[ \t]*`, then
        // newlines (a CRLF is one LF in Parser's buffer).
        let mut p = end;
        while matches!(raw.get(p), Some(b' ' | b'\t')) {
            p += 1;
        }
        loop {
            match raw.get(p) {
                Some(b'\n') => p += 1,
                Some(b'\r') if raw.get(p + 1) == Some(&b'\n') => p += 2,
                _ => break,
            }
        }
        if raw.get(p) == Some(&b',') {
            c.remove(p, p + 1).expect("remove trailing comma");
        }
        c.remove(begin, begin + 1).expect("remove `{`");
        c.remove(end - 1, end).expect("remove `}`");
        self.push(MSG_NO_BRACES, begin, end, c);
    }

    fn push(&mut self, msg: &str, begin: usize, end: usize, corrector: Corrector) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        self.on_array(node);
        ruby_prism::visit_array_node(self, node);
    }
}
