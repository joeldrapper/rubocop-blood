//! `Lint/UselessTimes`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `(send (int $_) :times (block-pass (sym
//! $_))?)` with a count of at most 1, on the `block`/`numblock`/`itblock`
//! when the send has a literal block, else on the send. Its corrector (only
//! when the node begins its line and its parent is not a `send`) removes the
//! node's whole lines for a count below 1 or an empty `block` (unless code
//! follows it on its last line), replaces a block-pass call with the
//! capture array `[:name]` (Parser's rewriter joins it into the name when
//! applying; `--format json` prints the array), and replaces a plain `block` with its body (the block
//! argument `gsub`bed to `0`, then each later line cut by `fix_indentation`)
//! when that is reducible. Parser-vs-Prism mapping:
//!
//! * `send` = a CallNode without `&.`. Parser's `int` receiver is an
//!   IntegerNode (Prism folds `-1`/`+1` as Parser does) or `__LINE__`
//!   (SourceLineNode: Parser emits `(int line)`). The `times` sends Parser
//!   nests in `op_asgn`/`or_asgn`/`and_asgn` (`1.times += x`) are
//!   CallOperatorWriteNode/CallOrWriteNode/CallAndWriteNode: flagged on
//!   `recv.times`, never corrected (the operator always follows on the line).
//! * No arguments: Prism `arguments` is empty and `block` is none, a
//!   BlockNode, or a BlockArgumentNode around a SymbolNode (Parser's
//!   `block-pass (sym)`).
//! * The offense node: the CallNode's whole location (it covers the literal
//!   block, i.e. Parser's `block` node, or the block-pass argument).
//! * `node.parent&.send_type?`: the Parser nodes whose parent is a `send` are
//!   the receiver and arguments of a non-`&.` CallNode (not the `=~` call of a
//!   MatchWriteNode, which is Parser's `match_with_lvasgn`), and the receiver
//!   and arguments of the index/attribute operator-writes and multiple
//!   assignment targets (Parser's `(send recv :[] ...)`, `(send recv :x=)`).
//!   Their ranges are collected while walking down.
//! * `block`/`numblock`/`itblock`: `util::block_kind`. `node.body` is the
//!   BlockNode body: a StatementsNode spans first..last statement as
//!   Parser's `begin` does; an implicit BeginNode (do-block with
//!   `rescue`/`ensure`) gets Parser's `rescue`/`ensure` expression rebuilt
//!   from its clauses ([`parser_body_range`]).
//! * `node.arguments.size`: requireds, optionals, rest (not Prism's
//!   ImplicitRestNode of `|a,|`, which Parser drops), posts, keywords,
//!   keyword rest, block parameter and block-locals (`shadowarg`). The
//!   `(args (arg $_))` capture is a lone RequiredParameterNode.
//! * `next`/`break`/`redo` orphaned: none of their ancestors up to the block
//!   is a `block`/`numblock`/`itblock` (a call/`super` with a literal block,
//!   whose receiver and arguments sit inside Parser's `block` too, or a
//!   LambdaNode), a `while`/`until` (not the `begin ... end while` form,
//!   Parser's `while_post`) or a `for`.
//! * `block_reassigns_arg?`: `lvasgn` (LocalVariable{Write,OperatorWrite,
//!   OrWrite,AndWrite}Node, and the LocalVariableTargetNode of a multiple
//!   assignment, `for`, `rescue =>`), `match_var` (a LocalVariableTargetNode
//!   in a pattern) and a named capture of `match_with_lvasgn` (a
//!   MatchWriteNode target) with the block argument's name.
//! * `fix_indentation`'s `line[range] = ''` raises `RangeError` when a later
//!   line is shorter than the block's column; upstream's callback then
//!   records the error and adds no offense, reproduced with `cop_error`.

use super::nodes::Kind;
use super::util::{BlockKind, begins_its_line, block_kind, column, offense, whole_lines_removal};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BeginNode, BlockNode, CallNode, Location, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Lint/UselessTimes";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessTimes),
    notes: "0 diffs: spec corpus, rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config; no cop options), autocorrect -a/-A on rails/mastodon/discourse and -A on the spec corpus; fix_indentation RangeError reproduced.",
};

pub struct UselessTimes;

pub struct Cfg;

impl super::NativeCop for UselessTimes {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        // Only a `times` send is ever reported (`on_send`,
        // `on_op_asgn_send`); without one the walk finds nothing.
        let times = |n: &[u8]| n == b"times";
        if !nodes.calls().any(|(_, c)| times(c.name().as_slice()))
            && !nodes.of(Kind::CallOperatorWriteNode).any(|(_, n)| {
                times(
                    n.as_call_operator_write_node()
                        .unwrap()
                        .read_name()
                        .as_slice(),
                )
            })
            && !nodes
                .of(Kind::CallOrWriteNode)
                .any(|(_, n)| times(n.as_call_or_write_node().unwrap().read_name().as_slice()))
            && !nodes
                .of(Kind::CallAndWriteNode)
                .any(|(_, n)| times(n.as_call_and_write_node().unwrap().read_name().as_slice()))
        {
            return vec![];
        }
        let mut w = Walker {
            file,
            offenses: vec![],
            send_children: HashSet::new(),
            whitequark: file.config.parser_engine() == "parser_whitequark",
            signs: HashMap::new(),
        };
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
            Kind::CallTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => {
                    // A `MatchWriteNode`'s call (Parser's `match_with_lvasgn`)
                    // was walked into without `visit_call_node`: its operands'
                    // parent is not a `send`.
                    if nodes.parent(id).map(|p| nodes.kind(p)) != Some(Kind::MatchWriteNode) {
                        w.walk_call_node(&node.as_call_node().unwrap());
                    }
                }
                Kind::CallOperatorWriteNode => {
                    w.walk_call_operator_write_node(&node.as_call_operator_write_node().unwrap())
                }
                Kind::CallOrWriteNode => {
                    w.walk_call_or_write_node(&node.as_call_or_write_node().unwrap())
                }
                Kind::CallAndWriteNode => {
                    w.walk_call_and_write_node(&node.as_call_and_write_node().unwrap())
                }
                Kind::IndexOperatorWriteNode => {
                    w.walk_index_operator_write_node(&node.as_index_operator_write_node().unwrap())
                }
                Kind::IndexOrWriteNode => {
                    w.walk_index_or_write_node(&node.as_index_or_write_node().unwrap())
                }
                Kind::IndexAndWriteNode => {
                    w.walk_index_and_write_node(&node.as_index_and_write_node().unwrap())
                }
                Kind::IndexTargetNode => {
                    w.walk_index_target_node(&node.as_index_target_node().unwrap())
                }
                _ => w.walk_call_target_node(&node.as_call_target_node().unwrap()),
            }
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
    /// Ranges of the Parser nodes whose parent is a `send`.
    send_children: HashSet<(usize, usize)>,
    /// Under parser_whitequark.
    whitequark: bool,
    /// The literals a spaced sign folds into (`- 1.times`): literal start to
    /// the sign's start and whether it negates.
    signs: HashMap<usize, (usize, bool)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// The integer's decimal text and whether it is at most 1, negated when a
/// spaced sign folds into it (`negate`).
fn int_count(
    node: &Node<'_>,
    src: &crate::source::SourceFile,
    negate: bool,
) -> Option<(String, bool)> {
    if let Some(i) = node.as_integer_node() {
        let value = i.value();
        let (negative, digits) = value.to_u32_digits();
        let negative = negative != negate;
        let zero = digits.iter().all(|&d| d == 0);
        let small =
            digits.iter().skip(1).all(|&d| d == 0) && digits.first().is_none_or(|&d| d <= 1);
        let text = decimal(digits);
        return Some(if negative && !zero {
            (format!("-{text}"), true)
        } else {
            (text, small)
        });
    }
    if node.as_source_line_node().is_some() {
        let line = super::util::line0(src, node.location().start() as usize) + 1;
        return Some((line.to_string(), line <= 1));
    }
    None
}

/// Decimal text of a little-endian base-2^32 magnitude.
fn decimal(digits: &[u32]) -> String {
    let mut mag: Vec<u32> = digits.to_vec();
    while mag.len() > 1 && *mag.last().unwrap() == 0 {
        mag.pop();
    }
    // Prism may give zero as an empty magnitude.
    if mag.len() <= 1 {
        return mag.first().copied().unwrap_or(0).to_string();
    }
    let mut out = Vec::new();
    while !(mag.len() == 1 && mag[0] == 0) {
        let mut rem: u64 = 0;
        for d in mag.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*d);
            *d = (cur / 10) as u32;
            rem = cur % 10;
        }
        out.push(b'0' + rem as u8);
        while mag.len() > 1 && *mag.last().unwrap() == 0 {
            mag.pop();
        }
    }
    out.reverse();
    String::from_utf8(out).unwrap()
}

/// What the corrector block does.
enum Correction {
    None,
    Edit(Edit),
    /// `fix_indentation` raised `RangeError` with this message.
    RangeError(String),
}

impl<'a, 'f> Walker<'a, 'f> {
    fn src(&self) -> &'f crate::source::SourceFile {
        self.file.source
    }

    /// The folded sign (start, negates) of a literal receiver.
    fn sign(&self, recv: &Node<'_>) -> Option<(usize, bool)> {
        self.signs.get(&(recv.location().start() as usize)).copied()
    }

    fn register(&mut self, node: &Node<'_>) {
        self.send_children.insert(range(&node.location()));
    }

    fn register_args(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>) {
        if let Some(args) = args {
            for a in args.arguments().iter() {
                self.register(&a);
            }
        }
    }

    fn message(count: &str) -> String {
        format!("Useless call to `{count}.times` detected.")
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation()
            || call.name().as_slice() != b"times"
            || call.arguments().is_some()
        {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        let sign = self.sign(&recv);
        let Some((count, small)) = int_count(&recv, self.src(), sign.is_some_and(|s| s.1)) else {
            return;
        };
        let mut block = None;
        let mut proc_name = None;
        match call.block() {
            None => {}
            Some(b) => {
                if let Some(bn) = b.as_block_node() {
                    block = Some(bn);
                } else if let Some(ba) = b.as_block_argument_node() {
                    match ba.expression().and_then(|e| e.as_symbol_node()) {
                        Some(sym) => proc_name = Some(sym.unescaped().to_vec()),
                        None => return,
                    }
                } else {
                    return;
                }
            }
        }
        if !small {
            return;
        }
        let negative_or_zero = count.starts_with('-') || count == "0";
        let (begin, end) = range(&call.location());
        // Parser's send starts at a folded sign.
        let begin = sign.map_or(begin, |s| s.0);
        let correction =
            if !begins_its_line(self.src(), begin) || self.send_children.contains(&(begin, end)) {
                Correction::None
            } else {
                self.autocorrect(negative_or_zero, begin, end, block.as_ref(), proc_name)
            };
        let msg = Self::message(&count);
        match correction {
            Correction::None => {
                self.push(offense(COP_NAME, Severity::Warning, msg, begin, end, None))
            }
            Correction::Edit(e) => {
                // An array replacement (`proc_name`): `--format json` prints
                // the array, while Parser's rewriter joins it when applying,
                // so the correction itself goes in a corrector (where it is
                // still an Array: rubocop-md can't rewrite Markdown with it).
                let applied = e.replacement_json.as_ref().map(|_| {
                    let mut c = crate::corrector::Corrector::new(self.src().raw.len());
                    c.replace_object(e.begin, e.end, e.replacement.clone(), "Array")
                        .expect("one replacement");
                    c
                });
                let mut o = offense(COP_NAME, Severity::Warning, msg, begin, end, Some(vec![e]));
                o.corrector = applied;
                self.push(o);
            }
            Correction::RangeError(message) => {
                if self.file.enabled_lines(COP_NAME, begin, end) {
                    let (line, col) = self.src().line_index().line_col(begin);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(col as u64),
                        class: "RangeError".into(),
                        message,
                    });
                } else {
                    self.push(offense(COP_NAME, Severity::Warning, msg, begin, end, None));
                }
            }
        }
    }

    fn push(&mut self, o: Offense) {
        if !self
            .offenses
            .iter()
            .any(|x| x.begin == o.begin && x.end == o.end)
        {
            self.offenses.push(o);
        }
    }

    /// The `times` send of an `op_asgn`/`or_asgn`/`and_asgn`: flagged, never
    /// corrected (code always follows it on its line).
    fn on_op_asgn_send(
        &mut self,
        recv: Option<Node<'_>>,
        safe_nav: bool,
        read_name: &[u8],
        message_loc: Option<Location<'_>>,
    ) {
        if safe_nav || read_name != b"times" {
            return;
        }
        let (Some(recv), Some(msg_loc)) = (recv, message_loc) else {
            return;
        };
        let sign = self.sign(&recv);
        let Some((count, small)) = int_count(&recv, self.src(), sign.is_some_and(|s| s.1)) else {
            return;
        };
        if !small {
            return;
        }
        let begin = sign.map_or(recv.location().start() as usize, |s| s.0);
        let end = msg_loc.end() as usize;
        self.push(offense(
            COP_NAME,
            Severity::Warning,
            Self::message(&count),
            begin,
            end,
            None,
        ));
    }

    fn autocorrect(
        &self,
        negative_or_zero: bool,
        begin: usize,
        end: usize,
        block: Option<&BlockNode<'_>>,
        proc_name: Option<Vec<u8>>,
    ) -> Correction {
        let plain_block = block.filter(|b| block_kind(b) == BlockKind::Block);
        let never = negative_or_zero || plain_block.is_some_and(|b| b.body().is_none());
        if never {
            return self.remove_node(begin, end);
        }
        if let Some(name) = proc_name {
            // Upstream replaces with the capture array (`[:name]`).
            let name = String::from_utf8_lossy(&name).into_owned();
            let json = serde_json::to_string(&[&name]).expect("string array");
            return Correction::Edit(Edit {
                begin,
                end,
                replacement: name.into_bytes(),
                replacement_json: Some(crate::offense::ReplacementJson::Object(json)),
            });
        }
        if let Some(b) = plain_block {
            return self.autocorrect_block(begin, end, b);
        }
        Correction::None
    }

    fn remove_node(&self, begin: usize, end: usize) -> Correction {
        // `code_after?`: `/\A\s*[^\s#]/` on the rest of the last line.
        let raw = &self.src().raw;
        let line_end = super::util::line_end_of(raw, end);
        let rest = &raw[end..line_end.max(end)];
        let code_after = rest
            .iter()
            .find(|&&b| !super::util::is_space(b))
            .is_some_and(|&b| b != b'#');
        if code_after {
            return Correction::None;
        }
        Correction::Edit(whole_lines_removal(raw, begin, end))
    }

    fn autocorrect_block(&self, begin: usize, end: usize, block: &BlockNode<'_>) -> Correction {
        let Some(body) = block.body() else {
            return Correction::None;
        };
        let (count, block_arg) = block_arguments(block);
        if count > 1 || orphans_loop_control_keyword(&body) {
            return Correction::None;
        }
        if count == 1 && block_arg.is_none() {
            return Correction::None;
        }
        if let Some(name) = &block_arg {
            let mut f = ReassignFinder { name, found: false };
            f.visit(&body);
            if f.found {
                return Correction::None;
            }
        }
        let src = self.src();
        let (bb, be) = parser_body_range(&body);
        let mut source = src.text(bb, be).into_owned();
        if let Some(name) = &block_arg {
            let name = String::from_utf8_lossy(name);
            if let Ok(re) = crate::config::regex::compile(&format!("\\b{name}\\b"), 0) {
                source = re.replace_all(&source, "0");
            }
        }
        let from = column(src, begin);
        let to = column(src, bb);
        match fix_indentation(&source, from, to) {
            Ok(text) => Correction::Edit(Edit {
                begin,
                end,
                replacement: text.into_bytes(),
                replacement_json: None,
            }),
            Err(msg) => Correction::RangeError(msg),
        }
    }
}

/// `fix_indentation(source, from...to)`: Ruby's `split("\n")` (trailing
/// empty strings dropped), then `line[from...to] = ''` on each later
/// non-empty line, by characters.
fn fix_indentation(source: &str, from: usize, to: usize) -> Result<String, String> {
    let mut lines: Vec<String> = source.split('\n').map(str::to_string).collect();
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    for line in lines.iter_mut().skip(1) {
        if line.is_empty() {
            continue;
        }
        let chars: Vec<char> = line.chars().collect();
        if from > chars.len() {
            return Err(format!("{from}...{to} out of range"));
        }
        let stop = to.max(from).min(chars.len());
        let kept: String = chars[..from].iter().chain(chars[stop..].iter()).collect();
        *line = kept;
    }
    Ok(lines.join("\n"))
}

/// Parser's argument count for the block and the `(args (arg $_))` name.
fn block_arguments(block: &BlockNode<'_>) -> (usize, Option<Vec<u8>>) {
    let Some(params) = block.parameters() else {
        return (0, None);
    };
    let Some(bp) = params.as_block_parameters_node() else {
        return (0, None);
    };
    let mut count = bp.locals().iter().count();
    let mut lone = None;
    if let Some(p) = bp.parameters() {
        let requireds: Vec<Node<'_>> = p.requireds().iter().collect();
        count += requireds.len()
            + p.optionals().iter().count()
            + p.posts().iter().count()
            + p.keywords().iter().count();
        if p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
        {
            count += 1;
        }
        if p.keyword_rest().is_some() {
            count += 1;
        }
        if p.block().is_some() {
            count += 1;
        }
        if let [r] = requireds.as_slice() {
            lone = r
                .as_required_parameter_node()
                .map(|r| r.name().as_slice().to_vec());
        }
    }
    let arg = if count == 1 { lone } else { None };
    (count, arg)
}

/// Parser's expression of a block body.
fn parser_body_range(body: &Node<'_>) -> (usize, usize) {
    match body.as_begin_node() {
        Some(b) if b.begin_keyword_loc().is_none() => begin_body_range(&b),
        _ => range(&body.location()),
    }
}

/// Parser's `rescue`/`ensure` expression (`eh_keyword_map`) for an implicit
/// BeginNode.
fn begin_body_range(b: &BeginNode<'_>) -> (usize, usize) {
    let stmts = b.statements().map(|s| range(&s.location()));
    let mut compound = stmts;
    if let Some(first) = b.rescue_clause() {
        let mut last_end = 0;
        let mut clause = Some(first);
        let first_kw = clause
            .as_ref()
            .map(|c| c.keyword_loc().start() as usize)
            .unwrap();
        while let Some(c) = clause {
            last_end = resbody_end(&c);
            clause = c.subsequent();
        }
        let start = stmts.map_or(first_kw, |s| s.0);
        let end = match b.else_clause() {
            Some(e) => match e.statements() {
                Some(s) => s.location().end() as usize,
                None => e.else_keyword_loc().end() as usize,
            },
            None => last_end,
        };
        compound = Some((start, end));
    }
    if let Some(ens) = b.ensure_clause() {
        let kw = range(&ens.ensure_keyword_loc());
        let start = compound.map_or(kw.0, |c| c.0);
        let end = ens
            .statements()
            .map_or(kw.1, |s| s.location().end() as usize);
        compound = Some((start, end));
    }
    compound.unwrap_or_else(|| range(&b.location()))
}

/// End of Parser's `resbody` expression: its body, else its variable, else
/// its last exception class, else the `rescue` keyword.
fn resbody_end(r: &ruby_prism::RescueNode<'_>) -> usize {
    if let Some(s) = r.statements() {
        return s.location().end() as usize;
    }
    if let Some(v) = r.reference() {
        return v.location().end() as usize;
    }
    if let Some(e) = r.exceptions().iter().last() {
        return e.location().end() as usize;
    }
    r.keyword_loc().end() as usize
}

fn orphans_loop_control_keyword(body: &Node<'_>) -> bool {
    let mut f = LoopControlFinder {
        depth: 0,
        found: false,
    };
    f.visit(body);
    f.found
}

/// Finds a `next`/`break`/`redo` with no block or loop around it.
struct LoopControlFinder {
    depth: usize,
    found: bool,
}

impl LoopControlFinder {
    fn control(&mut self) {
        if self.depth == 0 {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for LoopControlFinder {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let blk = node.block().is_some_and(|b| b.as_block_node().is_some());
        self.depth += usize::from(blk);
        ruby_prism::visit_call_node(self, node);
        self.depth -= usize::from(blk);
    }
    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let blk = node.block().is_some_and(|b| b.as_block_node().is_some());
        self.depth += usize::from(blk);
        ruby_prism::visit_super_node(self, node);
        self.depth -= usize::from(blk);
    }
    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let blk = node.block().is_some();
        self.depth += usize::from(blk);
        ruby_prism::visit_forwarding_super_node(self, node);
        self.depth -= usize::from(blk);
    }
    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.depth += 1;
        ruby_prism::visit_lambda_node(self, node);
        self.depth -= 1;
    }
    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.depth += 1;
        ruby_prism::visit_for_node(self, node);
        self.depth -= 1;
    }
    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        let lp = !node.is_begin_modifier();
        self.depth += usize::from(lp);
        ruby_prism::visit_while_node(self, node);
        self.depth -= usize::from(lp);
    }
    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        let lp = !node.is_begin_modifier();
        self.depth += usize::from(lp);
        ruby_prism::visit_until_node(self, node);
        self.depth -= usize::from(lp);
    }
    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.control();
        ruby_prism::visit_next_node(self, node);
    }
    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.control();
        ruby_prism::visit_break_node(self, node);
    }
    fn visit_redo_node(&mut self, _node: &ruby_prism::RedoNode<'pr>) {
        self.control();
    }
}

/// `block_reassigns_arg?`: an `lvasgn`, `match_var` or named capture of the
/// block argument's name.
struct ReassignFinder<'n> {
    name: &'n [u8],
    found: bool,
}

impl ReassignFinder<'_> {
    fn check(&mut self, name: &[u8]) {
        if name == self.name {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for ReassignFinder<'_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.check(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }
    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }
    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }
    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }
    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        self.check(node.name().as_slice());
    }
}

/// The old walk's `visit_*` overrides, in the index's preorder.
impl<'pr> Walker<'_, '_> {
    fn walk_call_node(&mut self, node: &CallNode<'pr>) {
        // Parser folds a spaced sign into the literal under a postfix chain
        // (`- 1.times` is `(send (int -1) :times)`): the sign call is Parser's
        // operand, whose range starts at the sign, so the operand is not a
        // `send` child.
        let fold = self
            .whitequark
            .then(|| super::util::signed_numeric_operand(node))
            .flatten();
        if let Some((_, lit)) = &fold {
            let neg = node.name().as_slice() == b"-@";
            self.signs.insert(
                lit.location().start() as usize,
                (node.location().start() as usize, neg),
            );
        } else if !node.is_safe_navigation() {
            if let Some(r) = node.receiver() {
                self.register(&r);
            }
            self.register_args(node.arguments());
        }
        self.on_send(node);
    }

    fn walk_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver().filter(|_| !node.is_safe_navigation()) {
            self.register(&r);
        }
        self.on_op_asgn_send(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn walk_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if let Some(r) = node.receiver().filter(|_| !node.is_safe_navigation()) {
            self.register(&r);
        }
        self.on_op_asgn_send(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn walk_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if let Some(r) = node.receiver().filter(|_| !node.is_safe_navigation()) {
            self.register(&r);
        }
        self.on_op_asgn_send(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn walk_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            if let Some(r) = node.receiver() {
                self.register(&r);
            }
            self.register_args(node.arguments());
        }
    }

    fn walk_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            if let Some(r) = node.receiver() {
                self.register(&r);
            }
            self.register_args(node.arguments());
        }
    }

    fn walk_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            if let Some(r) = node.receiver() {
                self.register(&r);
            }
            self.register_args(node.arguments());
        }
    }

    fn walk_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        if !node.is_safe_navigation() {
            self.register(&node.receiver());
            self.register_args(node.arguments());
        }
    }

    fn walk_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        if !node.is_safe_navigation() {
            self.register(&node.receiver());
        }
    }
}
