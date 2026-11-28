//! `Naming/MethodParameterName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `UncommunicativeName#check` on every
//! `def`/`defs` that has arguments, over the children of its `args` node.
//! For each argument it takes `arg.children.first.to_s` as the name, skips
//! `nil` names and `_`, strips leading underscores, skips `AllowedNames`, and
//! reports (one offense per range, the first that applies, since
//! `add_offense` drops a second offense at a range) a forbidden name, an
//! uppercase character, a name shorter than `MinNameLength`, or (unless
//! `AllowNamesEndingInNumbers`) a trailing digit. The range starts at the
//! argument and is as long as the unstripped name, plus 1 for a `restarg`
//! and 2 for a `kwrestarg`. Parser-vs-Prism mapping:
//!
//! * `def`/`defs` = a Prism DefNode (with or without a receiver);
//!   `node.arguments?` = DefNode#parameters is present (`def foo()` has
//!   none). Parser's `args` children are the ParametersNode's requireds,
//!   optionals, rest, posts, keywords, keyword rest and block, in source
//!   order (offense order does not matter).
//! * `arg` (RequiredParameterNode), `optarg` (OptionalParameterNode), `kwarg`
//!   (RequiredKeywordParameterNode, whose `name_loc` includes the `:`),
//!   `kwoptarg` (OptionalKeywordParameterNode): the name, and the argument
//!   starts at the name.
//! * `restarg` (RestParameterNode), `kwrestarg` (KeywordRestParameterNode),
//!   `blockarg` (BlockParameterNode): start at the `*`/`**`/`&`; anonymous
//!   ones have no name and are skipped. A `blockarg` gets no length
//!   adjustment upstream, so `&blk` is flagged as `&bl` (reproduced).
//! * `forward_arg` (`...`, ForwardingParameterNode) and `kwnilarg` (`**nil`,
//!   NoKeywordsParameterNode) have no children: skipped.
//! * `mlhs` (a MultiTargetNode, `def foo((a, b))`): its first child is a
//!   node, so the "name" is that node's `to_s`, Parser's s-expression
//!   (`(arg :a)`, `(restarg :b)`, `(restarg)`, or a nested `(mlhs ...)` over
//!   several lines). [`uncommunicative_name::params_of`] rebuilds it; the
//!   range starts at the mlhs's `(` and is as long as that text.
//! * Range lengths count characters, as Parser ranges do, over the
//!   buffer's characters from the argument's start (so `* args` with a
//!   space is flagged as `* arg`, as upstream does).

use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Naming/MethodParameterName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MethodParameterName),
    notes: "0 diffs: spec corpus, 5 repos src+default, and AllowNamesEndingInNumbers false, MinNameLength 1/6/10, ForbiddenNames, AllowedNames as array and as string (substring include?).",
};

pub struct MethodParameterName;

pub struct Cfg {
    settings: uncommunicative_name::Settings,
}

impl super::NativeCop for MethodParameterName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            settings: uncommunicative_name::Settings::from_config(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(params) = node.parameters() {
            let params = uncommunicative_name::params_of(self.file.source, &params);
            uncommunicative_name::check(
                self.file.source,
                COP_NAME,
                "method parameter",
                &self.cfg.settings,
                &params,
                &mut self.offenses,
            );
        }
        ruby_prism::visit_def_node(self, node);
    }
}

/// Upstream's `UncommunicativeName` mixin, shared with
/// `Naming/BlockParameterName`.
///
/// A cop builds the [`Param`]s of one node (upstream's `args` children:
/// [`params_of`] for a Prism ParametersNode, plus whatever else the cop's
/// Parser `args` holds, such as a block's shadow arguments), reads
/// [`Settings::from_config`] once in `configure`, and calls [`check`] with
/// its `name_type` (`"method parameter"`, `"block parameter"`).
pub mod uncommunicative_name {
    use crate::config::{CopConfig, Value};
    use crate::offense::{Offense, Severity};
    use crate::source::SourceFile;
    use ruby_prism::{Node, ParametersNode};

    const CASE_MSG: &str = "Only use lowercase characters for %<name_type>s.";
    const NUM_MSG: &str = "Do not end %<name_type>s with a number.";
    const LENGTH_MSG: &str = "%<name_type>s must be at least %<min>s characters long.";
    const FORBIDDEN_MSG: &str = "Do not use %<name>s as a name for a %<name_type>s.";

    /// Which length adjustment `check` gives an argument.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ParamKind {
        /// Every type but the two below (no adjustment).
        Plain,
        /// `restarg`: the range is one character longer (the `*`).
        Restarg,
        /// `kwrestarg`: two characters longer (the `**`).
        Kwrestarg,
    }

    /// One child of upstream's `args` node.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Param {
        /// Byte offset where the Parser node's expression starts.
        pub begin: usize,
        pub kind: ParamKind,
        /// `arg.children.first.to_s`; `None` when the first child is `nil`
        /// (anonymous `*`, `**`, `&`, `...`, `**nil`).
        pub name: Option<String>,
    }

    /// The cop options the mixin reads.
    pub struct Settings {
        allowed: Names,
        forbidden: Names,
        allow_nums: bool,
        min_length: i64,
    }

    /// An `include?` receiver: an Array (element `==`) or a String
    /// (substring).
    enum Names {
        List(Vec<String>),
        Substr(String),
    }

    impl Names {
        fn read(cop_config: &CopConfig, key: &str) -> Result<Names, String> {
            match cop_config.get(key) {
                Some(Value::Array(a)) => Ok(Names::List(
                    a.iter()
                        .filter_map(|v| v.as_str().map(str::to_string))
                        .collect(),
                )),
                Some(Value::Str(s)) => Ok(Names::Substr(s.clone())),
                _ => Err(format!("{key} is not an array")),
            }
        }

        fn include(&self, name: &str) -> bool {
            match self {
                Names::List(l) => l.iter().any(|n| n == name),
                Names::Substr(s) => s.contains(name),
            }
        }
    }

    impl Settings {
        /// `AllowedNames`, `ForbiddenNames`, `AllowNamesEndingInNumbers`,
        /// `MinNameLength`. `Err` for values upstream would raise on (or
        /// that are not plain arrays/strings/integers).
        pub fn from_config(cop_config: &CopConfig) -> Result<Settings, String> {
            let min_length = cop_config
                .int("MinNameLength")
                .ok_or("MinNameLength is not an integer")?;
            Ok(Settings {
                allowed: Names::read(cop_config, "AllowedNames")?,
                forbidden: Names::read(cop_config, "ForbiddenNames")?,
                allow_nums: cop_config
                    .get("AllowNamesEndingInNumbers")
                    .is_some_and(Value::truthy),
                min_length,
            })
        }
    }

    /// The children of the Parser `args` node built from `params` (a
    /// DefNode's, or a block's BlockParametersNode#parameters), without
    /// shadow arguments.
    pub fn params_of(src: &SourceFile, params: &ParametersNode<'_>) -> Vec<Param> {
        let mut nodes: Vec<Node<'_>> = vec![];
        nodes.extend(params.requireds().iter());
        nodes.extend(params.optionals().iter());
        nodes.extend(params.rest());
        nodes.extend(params.posts().iter());
        nodes.extend(params.keywords().iter());
        nodes.extend(params.keyword_rest());
        nodes.extend(params.block());
        nodes.iter().filter_map(|n| param(src, n)).collect()
    }

    fn text(src: &SourceFile, loc: &ruby_prism::Location<'_>) -> String {
        src.text(loc.start() as usize, loc.end() as usize)
            .into_owned()
    }

    /// One parameter node as a [`Param`]; `None` for nodes Parser has no
    /// `args` child for (an implicit rest).
    fn param(src: &SourceFile, node: &Node<'_>) -> Option<Param> {
        let begin = node.location().start();
        let (kind, name) = if let Some(n) = node.as_required_parameter_node() {
            (ParamKind::Plain, Some(text(src, &n.location())))
        } else if let Some(n) = node.as_optional_parameter_node() {
            (ParamKind::Plain, Some(text(src, &n.name_loc())))
        } else if let Some(n) = node.as_required_keyword_parameter_node() {
            (ParamKind::Plain, Some(keyword_name(src, &n.name_loc())))
        } else if let Some(n) = node.as_optional_keyword_parameter_node() {
            (ParamKind::Plain, Some(keyword_name(src, &n.name_loc())))
        } else if let Some(n) = node.as_rest_parameter_node() {
            (ParamKind::Restarg, n.name_loc().map(|l| text(src, &l)))
        } else if let Some(n) = node.as_keyword_rest_parameter_node() {
            (ParamKind::Kwrestarg, n.name_loc().map(|l| text(src, &l)))
        } else if let Some(n) = node.as_block_parameter_node() {
            (ParamKind::Plain, n.name_loc().map(|l| text(src, &l)))
        } else if let Some(n) = node.as_multi_target_node() {
            let first = n.lefts().iter().next().or_else(|| n.rest());
            (ParamKind::Plain, first.and_then(|f| sexp(src, &f, 0)))
        } else if node.as_implicit_rest_node().is_some() {
            return None;
        } else {
            // `...`, `**nil`: no children.
            (ParamKind::Plain, None)
        };
        Some(Param {
            begin: begin as usize,
            kind,
            name,
        })
    }

    /// A keyword parameter's `name_loc` without its trailing `:`.
    fn keyword_name(src: &SourceFile, loc: &ruby_prism::Location<'_>) -> String {
        let mut s = text(src, loc);
        if s.ends_with(':') {
            s.pop();
        }
        s
    }

    /// `AST::Node#to_sexp(indent)` of the Parser node for a destructuring
    /// parameter's element (`arg`, `restarg`, `mlhs`); `None` for an
    /// implicit rest, which Parser has no node for.
    fn sexp(src: &SourceFile, node: &Node<'_>, indent: usize) -> Option<String> {
        let mut out = "  ".repeat(indent);
        if let Some(m) = node.as_multi_target_node() {
            out.push_str("(mlhs");
            let mut children: Vec<Node<'_>> = m.lefts().iter().collect();
            children.extend(m.rest());
            children.extend(m.rights().iter());
            for c in &children {
                if let Some(s) = sexp(src, c, indent + 1) {
                    out.push('\n');
                    out.push_str(&s);
                }
            }
        } else if let Some(s) = node.as_splat_node() {
            out.push_str("(restarg");
            if let Some(e) = s.expression() {
                out.push_str(" :");
                out.push_str(&text(src, &e.location()));
            }
        } else if node.as_implicit_rest_node().is_some() {
            return None;
        } else {
            out.push_str("(arg :");
            out.push_str(&text(src, &node.location()));
        }
        out.push(')');
        Some(out)
    }

    /// `UncommunicativeName#check` over `params`, appending to `out` (which
    /// should hold only this cop's offenses: a range already in it is not
    /// reported again, as `add_offense` does).
    pub fn check(
        src: &SourceFile,
        cop_name: &str,
        name_type: &str,
        settings: &Settings,
        params: &[Param],
        out: &mut Vec<Offense>,
    ) {
        for p in params {
            let Some(full_name) = &p.name else { continue };
            if full_name == "_" {
                continue;
            }
            let name = full_name.trim_start_matches('_');
            if settings.allowed.include(name) {
                continue;
            }
            let mut length = full_name.chars().count();
            match p.kind {
                ParamKind::Plain => {}
                ParamKind::Restarg => length += 1,
                ParamKind::Kwrestarg => length += 2,
            }
            let begin_char = src.line_index().char_offset(p.begin);
            let end = crate::cops::util::byte_at_char(src, begin_char + length);
            let msgs = messages(name_type, settings, name);
            for message in msgs {
                add(out, cop_name, message, p.begin, end);
            }
        }
    }

    /// `issue_offenses`: the messages in upstream's order.
    fn messages(name_type: &str, settings: &Settings, name: &str) -> Vec<String> {
        let mut msgs = vec![];
        if settings.forbidden.include(name) {
            msgs.push(
                FORBIDDEN_MSG
                    .replace("%<name>s", name)
                    .replace("%<name_type>s", name_type),
            );
        }
        if name.chars().any(crate::unicode::is_upper) {
            msgs.push(CASE_MSG.replace("%<name_type>s", name_type));
        }
        if (name.chars().count() as i64) < settings.min_length {
            msgs.push(
                LENGTH_MSG
                    .replace("%<name_type>s", &capitalize(name_type))
                    .replace("%<min>s", &settings.min_length.to_string()),
            );
        }
        if !settings.allow_nums && name.chars().last().is_some_and(|c| c.is_ascii_digit()) {
            msgs.push(NUM_MSG.replace("%<name_type>s", name_type));
        }
        msgs
    }

    /// `String#capitalize` of an ASCII name type.
    fn capitalize(s: &str) -> String {
        let mut c = s.chars();
        match c.next() {
            Some(f) => f.to_ascii_uppercase().to_string() + &c.as_str().to_ascii_lowercase(),
            None => String::new(),
        }
    }

    fn add(out: &mut Vec<Offense>, cop_name: &str, message: String, begin: usize, end: usize) {
        if out.iter().any(|o| o.begin == begin && o.end == end) {
            return;
        }
        out.push(crate::cops::util::offense(
            cop_name,
            Severity::Convention,
            message,
            begin,
            end,
            None,
        ));
    }
}
