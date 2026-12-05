//! `Style/SingleLineBlockParams`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has only `on_block` (no `numblock`/`itblock`
//! aliases, so blocks with numbered parameters or `it` are never checked):
//! a single-line block (`BlockNode#single_line?`: the opening `{`/`do` and
//! the closing `}`/`end` on one line, whatever the receiver spans) on a call with a receiver whose method is one of `Methods`'
//! first keys, with at least one block parameter, every one a plain `arg`
//! (no `mlhs`, `optarg`, `restarg`, `kwarg`, `blockarg`, `shadowarg`; a
//! trailing comma, Prism's `ImplicitRestNode`, adds nothing in Parser), and
//! no more parameters than configured names. The names, with leading
//! underscores removed, must equal the configured names' prefix.
//!
//! The offense is the parameter list with its pipes. The message and the
//! correction use a hash from each parameter's source to its preferred name
//! (`_` prepended when the parameter starts with `_`): with duplicate
//! parameters (`|_, _|`) the later one wins and the message lists one name.
//! The correction replaces the parameter list and every `lvar` anywhere in
//! the block node (the receiver and arguments included, nested blocks'
//! shadowing variables too) whose source is a key. A shorthand hash value
//! (`foo(a:)`) is an `lvar` whose source is the name without the colon.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, ImplicitNode, Location, Visit};

pub const COP_NAME: &str = "Style/SingleLineBlockParams";
pub const COP: super::Cop = super::Cop {
    native: Some(&SingleLineBlockParams),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A difftests (corpus + spec mini corpus), fixtures under default and custom Methods (extra methods, one-name and empty lists) at TargetRubyVersion 2.6/2.7/3.4 with -a/-A: procarg0 and trailing-comma params, csend, ::Const receiver, multi-line receiver, do..end, mlhs/rest/opt/kw/block/shadow params, _1/it blocks, underscore params, nested shadowing blocks, shorthand hash values, op-assign, heredoc/xstr/%w interpolation, disable directive, CRLF, binary and iso-8859-1 encodings.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SingleLineBlockParams;

impl super::NativeCop for SingleLineBlockParams {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let methods = parse_methods(cop_config.get("Methods"))?;
        Ok(Box::new(Configured { methods }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `Methods`: an array of hashes; each hash's first key (a string) is a
/// method name, and its value an array of strings. Anything else is left to
/// the bridge (upstream raises on most of it).
fn parse_methods(v: Option<&crate::config::Value>) -> Result<Vec<(String, Vec<String>)>, String> {
    let err = || "unsupported Methods".to_string();
    let list = v.and_then(|v| v.as_array()).ok_or_else(err)?;
    let mut out = vec![];
    for m in list.iter() {
        let h = m.as_hash().ok_or_else(err)?;
        let (k, val) = h.first().ok_or_else(err)?;
        let name = match k {
            crate::config::Value::Str(s) => s.clone(),
            _ => return Err(err()),
        };
        let names = val
            .as_array()
            .ok_or_else(err)?
            .iter()
            .map(|n| match n {
                crate::config::Value::Str(s) => Ok(s.clone()),
                _ => Err(err()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        out.push((name, names));
    }
    Ok(out)
}

struct Configured {
    methods: Vec<(String, Vec<String>)>,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            methods: &self.methods,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    methods: &'a [(String, Vec<String>)],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `Range#source`, as UTF-8.
    fn text(&self, begin: usize, end: usize) -> String {
        let mut out = vec![];
        self.source.buffer_bytes(begin, end, &mut out);
        String::from_utf8_lossy(&out).into_owned()
    }

    fn loc_text(&self, loc: &Location<'_>) -> String {
        self.text(loc.start() as usize, loc.end() as usize)
    }

    fn on_block(&mut self, call: &CallNode<'_>) {
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        // `BlockNode#single_line?`: the block's own delimiters (`{`/`do`
        // and `}`/`end`) share a line; the receiver may span several.
        let idx = self.source.line_index();
        let (open, close) = (block.opening_loc(), block.closing_loc());
        if idx.line_of(open.start() as usize) != idx.line_of(close.start() as usize) {
            return;
        }
        // `eligible_method?`
        if call.receiver().is_none() {
            return;
        }
        let method_name = self
            .source
            .decode_bytes(call.name().as_slice())
            .into_owned();
        let Some((_, target)) = self.methods.iter().find(|(n, _)| *n == method_name) else {
            return;
        };
        // `eligible_arguments?`: Numbered/It parameters are never `block`s.
        let Some(params) = block
            .parameters()
            .and_then(|p| p.as_block_parameters_node())
        else {
            return;
        };
        let mut args: Vec<Location<'_>> = vec![];
        let mut other = params.locals().iter().next().is_some();
        if let Some(p) = params.parameters() {
            for r in p.requireds().iter() {
                match r.as_required_parameter_node() {
                    Some(r) => args.push(r.location()),
                    None => other = true,
                }
            }
            other |= p.optionals().iter().next().is_some()
                || p.posts().iter().next().is_some()
                || p.keywords().iter().next().is_some()
                || p.keyword_rest().is_some()
                || p.block().is_some()
                || p.rest()
                    .is_some_and(|r| r.as_implicit_rest_node().is_none());
        }
        if other || args.is_empty() || args.len() > target.len() {
            return;
        }
        let names: Vec<String> = args.iter().map(|l| self.loc_text(l)).collect();
        // `args_match?`
        if names
            .iter()
            .zip(target)
            .all(|(n, t)| n.trim_start_matches('_') == t)
        {
            return;
        }
        // `build_preferred_arguments_map`: insertion-ordered, later wins.
        let mut map: Vec<(String, String)> = vec![];
        for (i, n) in names.iter().enumerate() {
            let pref = if n.starts_with('_') {
                format!("_{}", target[i])
            } else {
                target[i].clone()
            };
            match map.iter_mut().find(|(k, _)| k == n) {
                Some(e) => e.1 = pref,
                None => map.push((n.clone(), pref)),
            }
        }
        let joined = map
            .iter()
            .map(|(_, v)| v.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let ploc = params.location();
        let mut edits = vec![Edit {
            begin: ploc.start() as usize,
            end: ploc.end() as usize,
            replacement: format!("|{joined}|").into_bytes(),
            replacement_json: None,
        }];
        let mut lvars = LvarCollector { ranges: vec![] };
        lvars.visit_call_node(call);
        for (b, e) in lvars.ranges {
            let src = self.text(b, e);
            if let Some((_, pref)) = map.iter().find(|(k, _)| *k == src) {
                edits.push(Edit {
                    begin: b,
                    end: e,
                    replacement: pref.clone().into_bytes(),
                    replacement_json: None,
                });
            }
        }
        // The JSON lists a corrector's edits in source order (the receiver's
        // `lvar`s, on an earlier line, before the parameter list).
        edits.sort_by_key(|e| e.begin);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Name `{method_name}` block params `|{joined}|`."),
            begin: ploc.start() as usize,
            end: ploc.end() as usize,
            correctable: true,
            edits,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_block(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// Byte ranges of Parser's `lvar` nodes under a node.
struct LvarCollector {
    ranges: Vec<(usize, usize)>,
}

impl<'pr> Visit<'pr> for LvarCollector {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let l = node.location();
        self.ranges.push((l.start() as usize, l.end() as usize));
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        let l = node.location();
        self.ranges.push((l.start() as usize, l.end() as usize));
    }

    fn visit_implicit_node(&mut self, node: &ImplicitNode<'pr>) {
        // `foo(a:)`: Prism's read spans `a:`, Parser's `lvar` only `a`.
        if let Some(r) = node.value().as_local_variable_read_node() {
            let l = r.location();
            let end = l.end() as usize - usize::from(l.as_slice().ends_with(b":"));
            self.ranges.push((l.start() as usize, end));
            return;
        }
        ruby_prism::visit_implicit_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let methods = vec![("reduce".to_string(), vec!["acc".into(), "elem".into()])];
        let mut v = Checker {
            source: &file,
            methods: &methods,
            offenses: vec![],
        };
        v.visit(&result.node());
        v.offenses
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn single_line_is_the_block_delimiters() {
        let src = "x\n  .reduce { |a, b| a }\nx.reduce { |a, b|\n  a }\n";
        assert_eq!(
            run(src),
            vec![(
                "|a, b|".to_string(),
                "Name `reduce` block params `|acc, elem|`.".to_string()
            )]
        );
    }

    #[test]
    fn underscores_and_ineligible_params() {
        assert_eq!(
            run("x.reduce { |_, _| 1 }")[0].1,
            "Name `reduce` block params `|_elem|`."
        );
        assert!(run("x.reduce { |_acc, _elem| 1 }").is_empty());
        assert!(run("x.reduce { |a; b| 1 }").is_empty());
        assert!(run("x.reduce { |a, b, c| 1 }").is_empty());
        assert!(run("x.reduce { _1 }").is_empty());
        assert!(run("reduce { |a, b| 1 }").is_empty());
        assert_eq!(run("x.reduce { |a,| 1 }").len(), 1);
    }
}
