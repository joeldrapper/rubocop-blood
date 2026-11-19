//! A port of the parts of Ruby's OptionParser (optparse 0.4.0, Ruby 3.3)
//! that RuboCop's option definitions exercise: switch styles, abbreviated
//! long options, `--no-` forms, attached short values, `--opt=value`,
//! combined short flags, `--`, `POSIXLY_CORRECT`, error messages with
//! "Did you mean?", `--help` summaries and the officious completion
//! switches (`--*-completion-bash`, `--*-completion-zsh`).
//!
//! Upstream quirks kept on purpose:
//! - A short option that is not defined is completed against the *long*
//!   options, case-sensitively: `-h` is `--help`, `-e` is ambiguous.
//! - `-f=j` gives the formatter `=j` (the `=` is only special for long
//!   options).
//! - A required argument takes the next word even when it looks like an
//!   option (`-f -v` is the formatter `-v`).

use super::spell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    NoArg,
    Required,
    Optional,
    Placed,
}

/// What an argument is matched against and converted to.
#[derive(Clone, Copy, Debug)]
pub enum Pattern {
    /// No pattern (officious switches): the argument as is.
    None,
    /// `Object` for a plain switch: converts to `true`.
    Object,
    /// `FalseClass` for `--no-` switches: converts to `false`.
    False,
    /// `NilClass`, i.e. `/.*/m`: any string.
    Any,
    /// A CompletingHash of keyword → value, in insertion order.
    Keywords(&'static [(&'static str, &'static str)]),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    True,
    False,
    Nil,
    Str(String),
    Sym(&'static str),
}

pub struct Switch<A> {
    /// Short forms as written, e.g. `-l` (`sdesc`).
    pub sdesc: Vec<String>,
    /// Long forms as written, e.g. `--[no-]color` (`ldesc`).
    pub ldesc: Vec<String>,
    /// Argument placeholder, e.g. ` FILE` or ` [COP1,COP2,...]`.
    pub arg: Option<String>,
    pub desc: Vec<String>,
    pub style: Style,
    pub pattern: Pattern,
    pub action: A,
}

#[derive(Default)]
struct List {
    long: Vec<(String, usize)>,
    short: Vec<(String, usize)>,
    /// Summary items: switches and separator text.
    items: Vec<Item>,
}

enum Item {
    Switch(usize),
    Text(String),
}

impl List {
    fn long_get(&self, k: &str) -> Option<usize> {
        self.long.iter().find(|(key, _)| key == k).map(|(_, s)| *s)
    }
    fn short_get(&self, k: &str) -> Option<usize> {
        self.short.iter().find(|(key, _)| key == k).map(|(_, s)| *s)
    }
    fn set(map: &mut Vec<(String, usize)>, k: String, sw: usize) {
        match map.iter_mut().find(|(key, _)| *key == k) {
            Some(e) => e.1 = sw,
            None => map.push((k, sw)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrKind {
    AmbiguousOption,
    NeedlessArgument,
    MissingArgument,
    InvalidOption,
    InvalidArgument,
    AmbiguousArgument,
}

/// `OptionParser::ParseError`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub kind: ErrKind,
    pub args: Vec<String>,
    /// The "Did you mean?" suffix, already rendered.
    pub additional: String,
}

impl ParseError {
    pub fn new(kind: ErrKind, args: Vec<String>) -> ParseError {
        ParseError {
            kind,
            args,
            additional: String::new(),
        }
    }

    fn set_option(mut self, opt: &str, eq: bool) -> ParseError {
        if eq {
            if self.args.is_empty() {
                self.args.push(opt.to_string());
            } else {
                self.args[0] = opt.to_string();
            }
        } else {
            self.args.insert(0, opt.to_string());
        }
        self
    }

    pub fn reason(&self) -> &'static str {
        match self.kind {
            ErrKind::AmbiguousOption => "ambiguous option",
            ErrKind::NeedlessArgument => "needless argument",
            ErrKind::MissingArgument => "missing argument",
            ErrKind::InvalidOption => "invalid option",
            ErrKind::InvalidArgument => "invalid argument",
            ErrKind::AmbiguousArgument => "ambiguous argument",
        }
    }

    pub fn message(&self) -> String {
        format!(
            "{}: {}{}",
            self.reason(),
            self.args.join(" "),
            self.additional
        )
    }
}

/// Why parsing stopped early.
pub enum Stop<E> {
    Parse(ParseError),
    /// Raised by a switch's action.
    Action(E),
    /// `--` (the terminate switch was hit).
    Terminate,
}

impl<E> From<ParseError> for Stop<E> {
    fn from(e: ParseError) -> Self {
        Stop::Parse(e)
    }
}

/// An OptionParser with RuboCop's three lists: the user's (top), the
/// officious one (base) and `DefaultList` (just `--`).
pub struct OptionParser<A> {
    switches: Vec<Switch<A>>,
    lists: [List; 3],
    pub banner: String,
    pub summary_width: usize,
    pub summary_indent: String,
}

const TOP: usize = 0;
const BASE: usize = 1;
const DEFAULT: usize = 2;

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `Completion.regexp(key, icase) === candidate`: each run of word
/// characters in `key` may be extended by more word characters; the
/// match is anchored at the start only.
pub fn completion_match(key: &str, cand: &str, icase: bool) -> bool {
    let k: Vec<char> = key.chars().collect();
    let c: Vec<char> = cand.chars().collect();
    let eq = |a: char, b: char| {
        if icase {
            a.eq_ignore_ascii_case(&b)
        } else {
            a == b
        }
    };
    let (mut i, mut p) = (0, 0);
    while i < k.len() {
        if is_word(k[i]) {
            while i < k.len() && is_word(k[i]) {
                if p >= c.len() || !eq(k[i], c[p]) {
                    return false;
                }
                i += 1;
                p += 1;
            }
            while p < c.len() && is_word(c[p]) {
                p += 1;
            }
        } else {
            if p >= c.len() || !eq(k[i], c[p]) {
                return false;
            }
            i += 1;
            p += 1;
        }
    }
    true
}

enum Completed<T> {
    Found(T),
    Ambiguous,
    None,
}

/// `Completion#complete` over `(name, value)` pairs in insertion order.
fn complete_in<T: PartialEq + Copy>(entries: &[(&str, T)], key: &str, icase: bool) -> Completed<T> {
    let mut cands: Vec<(&str, T)> = entries
        .iter()
        .filter(|(k, _)| completion_match(key, k, icase))
        .copied()
        .collect();
    cands.sort_by_key(|(k, _)| k.chars().count());
    let Some(&(mut cn, mut sw)) = cands.first() else {
        return Completed::None;
    };
    for &(kn, v) in &cands[1..] {
        if v == sw {
            continue;
        }
        if cn.starts_with(kn) {
            (cn, sw) = (kn, v);
            continue;
        } else if kn.starts_with(cn) {
            continue;
        }
        return Completed::Ambiguous;
    }
    Completed::Found(sw)
}

/// What a switch's `parse` gives back: the unconsumed part of an attached
/// argument (for combined short flags) and the converted value.
struct Parsed {
    rest: Option<String>,
    value: Value,
}

impl<A: Copy> OptionParser<A> {
    pub fn new(banner: String) -> OptionParser<A> {
        OptionParser {
            switches: Vec::new(),
            lists: [List::default(), List::default(), List::default()],
            banner,
            summary_width: 32,
            summary_indent: " ".repeat(4),
        }
    }

    fn add(&mut self, sw: Switch<A>) -> usize {
        self.switches.push(sw);
        self.switches.len() - 1
    }

    /// `opts.separator(text)`.
    pub fn separator(&mut self, text: &str) {
        self.lists[TOP].items.push(Item::Text(text.to_string()));
    }

    /// The officious `--help`-style switches, registered in the base list
    /// under `name` (not shown in the summary).
    pub fn officious(&mut self, name: &str, style: Style, action: A) {
        let id = self.add(Switch {
            sdesc: vec![],
            ldesc: vec![],
            arg: None,
            desc: vec![],
            style,
            pattern: Pattern::None,
            action,
        });
        List::set(&mut self.lists[BASE].long, name.to_string(), id);
    }

    /// `DefaultList.long[''] = Switch::NoArgument.new { throw :terminate }`.
    pub fn default_terminator(&mut self, action: A) {
        let id = self.add(Switch {
            sdesc: vec![],
            ldesc: vec![],
            arg: None,
            desc: vec![],
            style: Style::NoArg,
            pattern: Pattern::None,
            action,
        });
        List::set(&mut self.lists[DEFAULT].long, String::new(), id);
    }

    /// `opts.on(short, long, *desc)` for the forms RuboCop uses: `-x`,
    /// `--name`, `--name ARG`, `--name [ARG]`, `--[no-]name`, `--no-name`.
    /// `keywords` makes the argument a CompletingHash.
    pub fn on(
        &mut self,
        short: Option<&str>,
        long: &str,
        desc: &[String],
        keywords: Option<&'static [(&'static str, &'static str)]>,
        action: A,
    ) {
        let split = |s: &str| -> (String, Option<String>) {
            match s.find(|c: char| c == '[' || c == ']' || c == '=' || c.is_whitespace()) {
                Some(i) => (s[..i].to_string(), Some(s[i..].to_string())),
                None => (s.to_string(), None),
            }
        };
        let guess = |a: &str| -> Style {
            if a.is_empty() {
                Style::NoArg
            } else if a.starts_with('[') || a.starts_with("=[") {
                Style::Optional
            } else if a.trim_start().starts_with('[') && a.starts_with(char::is_whitespace) {
                Style::Placed
            } else {
                Style::Required
            }
        };
        let mut longs = vec![];
        let mut nolongs = vec![];
        let ldesc;
        let mut style = Style::NoArg;
        let mut pattern = Pattern::Object;
        let mut arg = None;
        if let Some(rest) = long.strip_prefix("--[no-]") {
            let (q, a) = split(rest);
            assert!(a.is_none(), "unsupported: --[no-] with an argument");
            ldesc = format!("--[no-]{q}");
            let o = q.to_lowercase().replace('_', "-");
            nolongs.push(format!("no-{o}"));
            longs.push(o);
        } else if let Some(rest) = long.strip_prefix("--no-") {
            let (q, a) = split(rest);
            assert!(a.is_none(), "unsupported: --no- with an argument");
            ldesc = format!("--no-{q}");
            longs.push(format!("no-{}", q.to_lowercase().replace('_', "-")));
            pattern = Pattern::False;
        } else {
            let rest = long.strip_prefix("--").expect("long option");
            let (q, a) = split(rest);
            ldesc = format!("--{q}");
            longs.push(q.to_lowercase().replace('_', "-"));
            if let Some(a) = a {
                style = guess(&a);
                pattern = Pattern::Any;
                arg = Some(a);
            }
        }
        if let Some(kw) = keywords {
            pattern = Pattern::Keywords(kw);
        }
        let sdesc: Vec<String> = short.map(|s| s.to_string()).into_iter().collect();
        let id = self.add(Switch {
            sdesc: sdesc.clone(),
            ldesc: vec![ldesc.clone()],
            arg,
            desc: desc.to_vec(),
            style,
            pattern,
            action,
        });
        let nid = (!nolongs.is_empty()).then(|| {
            self.add(Switch {
                sdesc: sdesc.clone(),
                ldesc: vec![ldesc.clone()],
                arg: None,
                desc: desc.to_vec(),
                style: Style::NoArg,
                pattern: Pattern::False,
                action,
            })
        });
        let top = &mut self.lists[TOP];
        for s in &sdesc {
            List::set(&mut top.short, s[1..].to_string(), id);
        }
        for l in longs {
            List::set(&mut top.long, l, id);
        }
        if let Some(nid) = nid {
            for l in nolongs {
                List::set(&mut top.long, l, nid);
            }
        }
        top.items.push(Item::Switch(id));
    }

    pub fn switch(&self, id: usize) -> &Switch<A> {
        &self.switches[id]
    }

    /// All long option names, as `additional_message` collects them.
    fn long_candidates(&self) -> Vec<&str> {
        self.lists
            .iter()
            .flat_map(|l| l.long.iter().map(|(k, _)| k.as_str()))
            .collect()
    }

    /// `OptionParser#complete(:long, opt, icase)`.
    fn complete_long(&self, opt: &str, icase: bool) -> Result<usize, ParseError> {
        for l in &self.lists {
            if let Some(id) = l.long_get(opt) {
                return Ok(id);
            }
        }
        let mut ambiguous = false;
        for l in &self.lists {
            let entries: Vec<(&str, usize)> =
                l.long.iter().map(|(k, v)| (k.as_str(), *v)).collect();
            match complete_in(&entries, opt, icase) {
                Completed::Found(id) => return Ok(id),
                Completed::Ambiguous => {
                    ambiguous = true;
                    break;
                }
                Completed::None => {}
            }
        }
        let kind = if ambiguous {
            ErrKind::AmbiguousOption
        } else {
            ErrKind::InvalidOption
        };
        let dict = self.long_candidates();
        let all = spell::correct(&dict, opt);
        // `all_candidates & corrections`: dictionary order, no duplicates.
        let mut picked: Vec<&str> = vec![];
        for c in &dict {
            if all.contains(c) && !picked.contains(c) {
                picked.push(c);
            }
        }
        Err(ParseError {
            kind,
            args: vec![opt.to_string()],
            additional: spell::message_for(&picked),
        })
    }

    fn search_short(&self, c: &str) -> Option<usize> {
        self.lists.iter().find_map(|l| l.short_get(c))
    }

    /// `Switch#parse_arg` + `conv_arg`; `Err` is what the error block gets.
    fn match_arg(&self, sw: &Switch<A>, arg: &str) -> Result<Value, ParseError> {
        match sw.pattern {
            Pattern::None | Pattern::Any => Ok(Value::Str(arg.to_string())),
            Pattern::Object => Ok(Value::True),
            Pattern::False => Ok(Value::False),
            Pattern::Keywords(kw) => {
                // CompletingHash#match: keys are Symbols, so `fetch` with a
                // String never hits and every lookup goes through completion.
                match complete_in(kw, arg, false) {
                    Completed::Found(v) => Ok(Value::Sym(v)),
                    Completed::None => Err(ParseError::new(
                        ErrKind::InvalidArgument,
                        vec![arg.to_string()],
                    )),
                    Completed::Ambiguous => Err(ParseError {
                        kind: ErrKind::AmbiguousArgument,
                        args: vec![arg.to_string()],
                        additional: String::new(),
                    }),
                }
            }
        }
    }

    /// The value a switch converts to when it gets no argument.
    fn no_arg_value(sw: &Switch<A>) -> Value {
        match sw.pattern {
            Pattern::Object => Value::True,
            Pattern::False => Value::False,
            _ => Value::Nil,
        }
    }

    /// `Switch#parse(arg, argv, &error)`. `raise_soft` says whether the
    /// error block raises (always for long options; only with `=` for short).
    fn parse_switch(
        &self,
        sw: &Switch<A>,
        arg: Option<String>,
        argv: &mut Vec<String>,
        raise_soft: bool,
    ) -> Result<Parsed, ParseError> {
        match sw.style {
            Style::NoArg => {
                if let Some(a) = &arg
                    && raise_soft
                {
                    return Err(ParseError::new(ErrKind::NeedlessArgument, vec![a.clone()]));
                }
                Ok(Parsed {
                    rest: arg,
                    value: Self::no_arg_value(sw),
                })
            }
            Style::Required => {
                let a = match arg {
                    Some(a) => a,
                    None => {
                        if argv.is_empty() {
                            return Err(ParseError::new(ErrKind::MissingArgument, vec![]));
                        }
                        argv.remove(0)
                    }
                };
                self.parse_arg_soft(sw, &a, raise_soft, true)
            }
            Style::Optional => match arg {
                Some(a) => self.parse_arg_soft(sw, &a, raise_soft, false),
                None => Ok(Parsed {
                    rest: None,
                    value: Value::Nil,
                }),
            },
            Style::Placed => {
                let val = match &arg {
                    Some(a) => a.clone(),
                    None => {
                        let looks_like_option = |s: &str| {
                            let mut c = s.chars();
                            c.next() == Some('-') && matches!(c.next(), Some(x) if x != '\n')
                        };
                        match argv.first() {
                            Some(v) if !looks_like_option(v) => v.clone(),
                            _ => {
                                return Ok(Parsed {
                                    rest: None,
                                    value: Value::Nil,
                                });
                            }
                        }
                    }
                };
                let p = self.parse_arg_soft(sw, &val, raise_soft, false)?;
                if arg.is_none() {
                    argv.remove(0);
                }
                Ok(Parsed {
                    rest: None,
                    value: p.value,
                })
            }
        }
    }

    /// `parse_arg` with the error block: a soft error is raised when
    /// `raise_soft` (or always for a required argument, whose block is
    /// `method(:raise)`); otherwise the value converts as if absent.
    fn parse_arg_soft(
        &self,
        sw: &Switch<A>,
        a: &str,
        raise_soft: bool,
        required: bool,
    ) -> Result<Parsed, ParseError> {
        match self.match_arg(sw, a) {
            Ok(value) => Ok(Parsed { rest: None, value }),
            Err(e) if e.kind == ErrKind::AmbiguousArgument => Err(e),
            Err(e) if raise_soft || required => Err(e),
            Err(_) => Ok(Parsed {
                rest: Some(a.to_string()),
                value: Value::Nil,
            }),
        }
    }

    /// `parse!` (permute mode, or order mode under `POSIXLY_CORRECT`).
    /// `on_switch` runs each switch's action as it is reached. Returns the
    /// non-option arguments.
    pub fn parse<E>(
        &self,
        mut argv: Vec<String>,
        posixly_correct: bool,
        mut on_switch: impl FnMut(&Self, A, Value) -> Result<(), Stop<E>>,
    ) -> Result<Vec<String>, Stop<E>> {
        let mut nonopts = Vec::new();
        while !argv.is_empty() {
            let arg = argv.remove(0);
            if let Some(body) = arg.strip_prefix("--") {
                // /\A--([^=]*)(?:=(.*))?/m
                let (opt, rest) = match body.find('=') {
                    Some(i) => (&body[..i], Some(body[i + 1..].to_string())),
                    None => (body, None),
                };
                let opt = opt.replace('_', "-");
                let id = self
                    .complete_long(&opt, true)
                    .map_err(|e| e.set_option(&arg, true))?;
                let sw = &self.switches[id];
                let eq = rest.is_some();
                let parsed = self
                    .parse_switch(sw, rest, &mut argv, true)
                    .map_err(|e| e.set_option(&arg, eq))?;
                match on_switch(self, sw.action, parsed.value) {
                    Ok(()) => {}
                    Err(Stop::Parse(e)) => return Err(Stop::Parse(e.set_option(&arg, eq))),
                    Err(Stop::Terminate) => break,
                    Err(other) => return Err(other),
                }
            } else if arg.starts_with('-') && arg.chars().count() >= 2 {
                // /\A-(.)((=).*|.+)?/m
                let mut chars = arg.chars();
                chars.next();
                let c = chars.next().unwrap().to_string();
                let rest_s: String = chars.collect();
                let rest = (!rest_s.is_empty()).then_some(rest_s);
                let mut eq = rest.as_deref().is_some_and(|r| r.starts_with('='));
                let long_err = arg.chars().count() > 2;
                let id = match self.search_short(&c) {
                    Some(id) => id,
                    None => {
                        // complete(:short) can only succeed on an exact key,
                        // which search already ruled out; fall back to long.
                        let id = self
                            .complete_long(&c, false)
                            .map_err(|e| e.set_option(&arg, true))?;
                        eq = eq || rest.is_none();
                        id
                    }
                };
                let sw = &self.switches[id];
                let parsed = self
                    .parse_switch(sw, rest.clone(), &mut argv, eq)
                    .map_err(|e| e.set_option(&arg, long_err))?;
                if let Some(opt) = parsed.rest
                    && rest.is_some()
                {
                    let next = format!("-{}", opt.trim_start_matches('-'));
                    if next != "-" {
                        argv.insert(0, next);
                    }
                }
                match on_switch(self, sw.action, parsed.value) {
                    Ok(()) => {}
                    Err(Stop::Parse(e)) => return Err(Stop::Parse(e.set_option(&arg, long_err))),
                    Err(Stop::Terminate) => break,
                    Err(other) => return Err(other),
                }
            } else if posixly_correct {
                argv.insert(0, arg);
                break;
            } else {
                nonopts.push(arg);
            }
        }
        nonopts.extend(argv);
        Ok(nonopts)
    }

    /// `OptionParser#help`.
    pub fn help(&self) -> String {
        let mut out = self.banner.clone();
        if out.ends_with('\n') {
            // `sub(/\n?\z/, "\n")` leaves a single trailing newline.
        } else {
            out.push('\n');
        }
        let width = self.summary_width;
        let max = width - 1;
        for item in &self.lists[TOP].items {
            match item {
                Item::Text(t) => {
                    if t.is_empty() {
                        out.push('\n');
                    }
                    for line in t.split_inclusive('\n') {
                        out.push_str(line);
                        if !line.ends_with('\n') {
                            out.push('\n');
                        }
                    }
                }
                Item::Switch(id) => {
                    for line in summarize(&self.switches[*id], width, max, &self.summary_indent) {
                        out.push_str(&line);
                        out.push('\n');
                    }
                }
            }
        }
        out
    }

    /// `OptionParser#candidate(word)`, behind `--*-completion-bash=WORD`.
    pub fn candidate(&self, word: &str) -> Vec<String> {
        let (word, long, short) = if word == "-" {
            (word.to_string(), true, true)
        } else if word.starts_with("--") {
            (word.split('=').next().unwrap().to_string(), true, false)
        } else if word.starts_with('-') {
            (word.to_string(), false, true)
        } else {
            (word.to_string(), false, false)
        };
        let mut list = Vec::new();
        for item in &self.lists[TOP].items {
            let Item::Switch(id) = item else { continue };
            let sw = &self.switches[*id];
            let mut opts: Vec<&String> = vec![];
            if long {
                opts.extend(&sw.ldesc);
            }
            if short {
                opts.extend(&sw.sdesc);
            }
            list.extend(
                opts.into_iter()
                    .filter(|o| completion_match(&word, o, long))
                    .cloned(),
            );
        }
        list
    }

    /// `OptionParser#compsys(to, name)`, behind `--*-completion-zsh`.
    pub fn compsys(&self, name: &str) -> String {
        let mut to = format!("#compdef {name}\n");
        to.push_str("\ntypeset -A opt_args\nlocal context state line\n\n_arguments -s -S \\\n");
        let esc = |d: &str| {
            let mut s = String::new();
            for c in d.chars() {
                if matches!(c, '"' | '[' | ']') {
                    s.push('\\');
                }
                s.push(c);
            }
            s
        };
        for item in &self.lists[TOP].items {
            let Item::Switch(id) = item else { continue };
            let sw = &self.switches[*id];
            let d = esc(&sw.desc.join(""));
            for opt in sw.sdesc.iter().chain(&sw.ldesc) {
                if let Some(o) = opt.strip_prefix("--[no-]") {
                    to.push_str(&format!("  \"--{o}[{d}]\" \\\n"));
                    to.push_str(&format!("  \"--no-{o}[{d}]\" \\\n"));
                } else {
                    to.push_str(&format!("  \"{opt}[{d}]\" \\\n"));
                }
            }
        }
        to.push_str("  '*:file:_files' && return 0\n");
        to
    }
}

/// `Switch#summarize`.
fn summarize<A>(sw: &Switch<A>, width: usize, max: usize, indent: &str) -> Vec<String> {
    let len = |s: &str| s.chars().count();
    let sopts = &sw.sdesc;
    let mut lopts: Vec<&String> = sw.ldesc.iter().collect();
    let mut left: Vec<String> = vec![sopts.join(", ")];
    let mut right: Vec<String> = sw.desc.clone();
    while !lopts.is_empty() {
        let s = lopts.remove(0);
        let mut l = len(left.last().unwrap()) + len(s);
        if left.len() == 1
            && let Some(a) = &sw.arg
        {
            l += len(a);
        }
        if !(l < max || sopts.is_empty()) {
            left.push(String::new());
        }
        let last = left.last_mut().unwrap();
        if last.is_empty() {
            last.push_str("    ");
        } else {
            last.push_str(", ");
        }
        last.push_str(s);
    }
    if let Some(a) = &sw.arg {
        if left.len() > 1 {
            let a = if let Some(r) = a.strip_prefix("[=") {
                format!("[{r},")
            } else if let Some(r) = a.strip_prefix('=') {
                format!("{r},")
            } else {
                format!("{a},")
            };
            left[0].push_str(&a);
        } else {
            left[0].push_str(a);
        }
    }
    let mut out = Vec::new();
    let mut mlen = left.iter().map(|s| len(s)).max().unwrap_or(0);
    while mlen > width && !left.is_empty() {
        let mut l = left.remove(0);
        if len(&l) == mlen {
            mlen = left.iter().map(|s| len(s)).max().unwrap_or(0);
        }
        if len(&l) < width
            && let Some(r) = right.first()
            && !r.is_empty()
        {
            l = format!("{l:<width$} {r}");
            right.remove(0);
        }
        out.push(format!("{indent}{l}"));
    }
    loop {
        let l = (!left.is_empty()).then(|| left.remove(0));
        let r = (!right.is_empty()).then(|| right.remove(0));
        if l.is_none() && r.is_none() {
            break;
        }
        let mut line = l.unwrap_or_default();
        if let Some(r) = r
            && !r.is_empty()
        {
            line = format!("{line:<width$} {r}");
        }
        out.push(format!("{indent}{line}"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completion_regexp() {
        assert!(completion_match("onl", "only", true));
        assert!(completion_match("fa-le", "fail-level", true));
        assert!(completion_match("ONLY", "only-guide-cops", true));
        assert!(!completion_match("ONLY", "only", false));
        assert!(completion_match("", "anything", false));
        assert!(!completion_match("x-y", "xy", false));
        assert!(completion_match(
            "d-o-f",
            "display-only-fail-level-offenses",
            false
        ));
    }
}
