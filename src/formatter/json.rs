//! `JSONFormatter`, written as it goes instead of building a hash.
//!
//! Upstream writes the whole document in `finished`; this formatter streams
//! it when it is the only writer of its output, and otherwise collects it
//! in memory and writes it in `finished`, so that output shared with other
//! formatters interleaves as upstream's does.

use super::path::{self, smart_path};
use super::{Formatter, FormatterOptions, Output};
use crate::offense::{Offense, ReplacementJson};
use crate::rstring::{Cr, RStr, RubyError, State};
use crate::source::SourceFile;
use std::collections::HashMap;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// The `metadata` object: the Ruby and RuboCop the run claims to be.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonMetadata {
    pub rubocop_version: String,
    pub ruby_engine: String,
    pub ruby_version: String,
    /// `RUBY_PATCHLEVEL.to_s`.
    pub ruby_patchlevel: String,
    pub ruby_platform: String,
}

impl Default for JsonMetadata {
    /// RuboCop 1.92.3 on the Ruby the project pins (3.3.6p108, x86_64-linux).
    fn default() -> Self {
        JsonMetadata {
            rubocop_version: "1.92.3".into(),
            ruby_engine: "ruby".into(),
            ruby_version: "3.3.6".into(),
            ruby_patchlevel: "108".into(),
            ruby_platform: "x86_64-linux".into(),
        }
    }
}

pub struct JsonFormatter {
    out: Output,
    /// The document so far, when not streaming.
    buf: Vec<u8>,
    pwd: PathBuf,
    metadata: JsonMetadata,
    offense_count: usize,
    target_file_count: Option<usize>,
    files_written: usize,
    started: bool,
    /// `file_problems` waiting for their `file_finished`: the entry's
    /// `errors`/`warnings` members and how many of each.
    problems: HashMap<PathBuf, (Vec<u8>, usize, usize)>,
    error_count: usize,
    warning_count: usize,
    /// What generating the document raises (a message or replacement that
    /// is not UTF-8), found on the way.
    error: Option<RubyError>,
}

/// How much of the document a formatter that has its output to itself
/// holds back before it writes as it goes. Upstream writes nothing when
/// generating the document raises; past this size rubocop-native has
/// already written the start of it.
const STREAM_AFTER: usize = 64 << 20;

impl JsonFormatter {
    pub fn new(out: Output, opts: &FormatterOptions) -> JsonFormatter {
        JsonFormatter {
            out,
            buf: Vec::new(),
            pwd: opts.pwd.clone(),
            metadata: opts.metadata.clone(),
            offense_count: 0,
            target_file_count: None,
            files_written: 0,
            started: false,
            problems: HashMap::new(),
            error_count: 0,
            warning_count: 0,
            error: None,
        }
    }

    /// Adds to the document. It is held back, as upstream writes it all in
    /// `finished` (where generating it can raise and write nothing); only a
    /// formatter with its output to itself writes a large document as it
    /// goes ([`STREAM_AFTER`]).
    fn emit(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.buf.extend_from_slice(bytes);
        if self.out.exclusive && self.buf.len() >= STREAM_AFTER {
            let buf = std::mem::take(&mut self.buf);
            self.out.write_all(&buf)?;
        }
        Ok(())
    }

    /// Generating the document raises `e` (in upstream's `finished`).
    fn fail(&mut self, e: RubyError) -> io::Result<()> {
        self.error = Some(e);
        self.buf.clear();
        Ok(())
    }

    fn head(&self, w: &mut Vec<u8>) {
        let m = &self.metadata;
        w.extend_from_slice(b"{\"metadata\":{\"rubocop_version\":");
        string(w, &m.rubocop_version);
        w.extend_from_slice(b",\"ruby_engine\":");
        string(w, &m.ruby_engine);
        w.extend_from_slice(b",\"ruby_version\":");
        string(w, &m.ruby_version);
        w.extend_from_slice(b",\"ruby_patchlevel\":");
        string(w, &m.ruby_patchlevel);
        w.extend_from_slice(b",\"ruby_platform\":");
        string(w, &m.ruby_platform);
        w.extend_from_slice(b"},\"files\":[");
    }

    /// Makes sure the document has begun (upstream builds the metadata in
    /// the constructor, so it is there even without `started`).
    fn begin(&mut self) -> io::Result<()> {
        if !self.started {
            self.started = true;
            let mut w = Vec::new();
            self.head(&mut w);
            self.emit(&w)?;
        }
        Ok(())
    }
}

/// A JSON string as Ruby's json 2.7 generator writes it: `"` `\` and
/// control characters escaped (`\b \f \n \r \t`, else `\u00XX`), nothing
/// else (no `/`, no non-ASCII escaping).
pub(super) fn string(w: &mut Vec<u8>, s: &str) {
    bytes_string(w, s.as_bytes());
}

/// A Ruby string as json 2.7.2's generator writes it, or the
/// `JSON::GeneratorError` it raises. A binary string is exported to UTF-8
/// first, which only works when Ruby takes it for ASCII; a string Ruby
/// takes for ASCII (rightly or not: `format` of a binary string) is copied
/// as is, any other is checked as UTF-8 character by character
/// (`convert_UTF8_to_JSON`), the first bad character deciding the message.
fn ruby_string(w: &mut Vec<u8>, s: &RStr) -> Result<(), RubyError> {
    if s.cr() != Cr::SevenBit {
        check_utf8(&s.bytes)?;
    }
    bytes_string(w, &s.bytes);
    Ok(())
}

/// The bytes of a string json 2.7.2's generator does not take for ASCII:
/// `trailingBytesForUTF8` and `isLegalUTF8` of the ConvertUTF code it uses.
fn check_utf8(s: &[u8]) -> Result<(), RubyError> {
    let error = |m: &str| RubyError {
        class: "JSON::GeneratorError",
        message: m.to_string(),
    };
    let mut i = 0;
    while i < s.len() {
        let c = s[i];
        if c < 0x80 {
            i += 1;
            continue;
        }
        let len = 1 + match c {
            0xC0..=0xDF => 1,
            0xE0..=0xEF => 2,
            0xF0..=0xF7 => 3,
            0xF8..=0xFB => 4,
            0xFC..=0xFF => 5,
            _ => 0,
        };
        if i + len > s.len() {
            return Err(error("partial character in source, but hit end"));
        }
        if !legal_utf8(&s[i..i + len]) {
            return Err(error("source sequence is illegal/malformed utf-8"));
        }
        i += len;
    }
    Ok(())
}

/// ConvertUTF's `isLegalUTF8`.
fn legal_utf8(src: &[u8]) -> bool {
    let first = src[0];
    let len = src.len();
    if len > 4 {
        return false;
    }
    if len >= 2 {
        for &t in &src[2..] {
            if !(0x80..=0xBF).contains(&t) {
                return false;
            }
        }
        let a = src[1];
        if a > 0xBF {
            return false;
        }
        let ok = match first {
            0xE0 => a >= 0xA0,
            0xED => a <= 0x9F,
            0xF0 => a >= 0x90,
            0xF4 => a <= 0x8F,
            _ => a >= 0x80,
        };
        if !ok {
            return false;
        }
    }
    if (0x80..0xC2).contains(&first) {
        return false;
    }
    first <= 0xF4
}

fn bytes_string(w: &mut Vec<u8>, s: &[u8]) {
    w.push(b'"');
    let mut start = 0;
    for (i, &b) in s.iter().enumerate() {
        let esc: &[u8] = match b {
            b'"' => b"\\\"",
            b'\\' => b"\\\\",
            b'\n' => b"\\n",
            b'\r' => b"\\r",
            b'\t' => b"\\t",
            0x08 => b"\\b",
            0x0C => b"\\f",
            0x00..=0x1F => b"",
            _ => continue,
        };
        w.extend_from_slice(&s[start..i]);
        if esc.is_empty() {
            w.extend_from_slice(format!("\\u{b:04x}").as_bytes());
        } else {
            w.extend_from_slice(esc);
        }
        start = i + 1;
    }
    w.extend_from_slice(&s[start..]);
    w.push(b'"');
}

fn number(w: &mut Vec<u8>, n: usize) {
    w.extend_from_slice(n.to_string().as_bytes());
}

fn boolean(w: &mut Vec<u8>, b: bool) {
    w.extend_from_slice(if b { b"true" } else { b"false" });
}

/// `hash_for_offense`, or what generating it raises.
fn offense(w: &mut Vec<u8>, o: &Offense, source: &SourceFile) -> Result<(), RubyError> {
    let source = o.source.as_deref().unwrap_or(source);
    let idx = source.line_index();
    w.extend_from_slice(b"{\"severity\":");
    string(w, o.severity.name());
    w.extend_from_slice(b",\"message\":");
    match o.message_state {
        None => string(w, &o.message),
        Some(_) => ruby_string(w, &o.message_rstr())?,
    }
    w.extend_from_slice(b",\"cop_name\":");
    string(w, &o.cop_name);
    w.extend_from_slice(b",\"corrected\":");
    boolean(w, o.is_corrected());
    w.extend_from_slice(b",\"correctable\":");
    boolean(w, o.is_correctable());
    // hash_for_location; a global offense is at NO_LOCATION (1:0, size 0).
    let ((line, col), (last_line, last_col), length) = if o.global {
        ((1, 0), (1, 0), 0)
    } else {
        (
            idx.line_col(o.begin),
            idx.line_col(o.end),
            idx.char_len(o.begin, o.end),
        )
    };
    w.extend_from_slice(b",\"location\":{\"start_line\":");
    number(w, line);
    w.extend_from_slice(b",\"start_column\":");
    number(w, col + 1);
    w.extend_from_slice(b",\"last_line\":");
    number(w, last_line);
    w.extend_from_slice(b",\"last_column\":");
    number(w, if last_col == 0 { 1 } else { last_col });
    w.extend_from_slice(b",\"length\":");
    number(w, length);
    w.extend_from_slice(b",\"line\":");
    number(w, line);
    w.extend_from_slice(b",\"column\":");
    number(w, col + 1);
    w.push(b'}');
    if o.disabled {
        w.extend_from_slice(b",\"suppressed\":true,\"justification\":");
        match &o.justification {
            Some(j) => string(w, j),
            None => w.extend_from_slice(b"null"),
        }
    }
    if !o.edits.is_empty() {
        w.extend_from_slice(b",\"correction\":{\"safe\":");
        boolean(w, o.correction_safe);
        w.extend_from_slice(b",\"edits\":[");
        for (i, e) in o.edits.iter().enumerate() {
            if i > 0 {
                w.push(b',');
            }
            let (l, c) = idx.line_col(e.begin);
            let (ll, lc) = idx.line_col(e.end);
            w.extend_from_slice(b"{\"start_line\":");
            number(w, l);
            w.extend_from_slice(b",\"start_column\":");
            number(w, c + 1);
            w.extend_from_slice(b",\"last_line\":");
            number(w, ll);
            w.extend_from_slice(b",\"last_column\":");
            number(w, if lc == 0 { 1 } else { lc });
            w.extend_from_slice(b",\"begin_pos\":");
            number(w, idx.char_offset(e.begin));
            w.extend_from_slice(b",\"end_pos\":");
            number(w, idx.char_offset(e.end));
            w.extend_from_slice(b",\"replacement\":");
            match &e.replacement_json {
                Some(ReplacementJson::Object(json)) => w.extend_from_slice(json.as_bytes()),
                Some(ReplacementJson::String(state)) => {
                    ruby_string(w, &RStr::new(e.replacement.clone(), *state))?
                }
                // The replacement's bytes; not valid UTF-8 only from a
                // binary source, where Ruby's string is binary too.
                None => ruby_string(w, &RStr::new(e.replacement.clone(), State::BINARY))?,
            }
            w.push(b'}');
        }
        w.extend_from_slice(b"]}");
    }
    w.push(b'}');
    Ok(())
}

/// `hash_for_problems` for one list: messages that only differ in the
/// file's location suffix (`/abs/path:12:3`) are reported once, and the
/// absolute path is shown as the smart path.
fn problem_list(messages: &[String], abs: &str, shown: &str) -> Vec<String> {
    // `/#{Regexp.escape(abs)}((?::\d+)*)/` replaced by `with(suffix)`.
    let replace = |m: &str, with: &dyn Fn(&str) -> String| -> String {
        let mut out = String::new();
        let mut rest = m;
        while let Some(i) = rest.find(abs) {
            out.push_str(&rest[..i]);
            let after = &rest[i + abs.len()..];
            let mut n = 0;
            let ab = after.as_bytes();
            while n < ab.len() && ab[n] == b':' {
                let digits = ab[n + 1..]
                    .iter()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
                if digits == 0 {
                    break;
                }
                n += 1 + digits;
            }
            out.push_str(&with(&after[..n]));
            rest = &after[n..];
        }
        out.push_str(rest);
        out
    };
    let mut seen = Vec::new();
    let mut out = Vec::new();
    for m in messages {
        let key = replace(m, &|_| String::new());
        if seen.contains(&key) {
            continue;
        }
        seen.push(key);
        out.push(replace(m, &|suffix| format!("{shown}{suffix}")));
    }
    out
}

impl Formatter for JsonFormatter {
    fn started(&mut self, target_files: &[PathBuf]) -> io::Result<()> {
        self.target_file_count = Some(target_files.len());
        self.begin()
    }

    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }

    fn file_problems(
        &mut self,
        path: &Path,
        errors: &[String],
        warnings: &[String],
    ) -> io::Result<()> {
        if errors.is_empty() && warnings.is_empty() {
            self.problems.insert(path.to_path_buf(), (Vec::new(), 0, 0));
            return Ok(());
        }
        let abs = String::from_utf8_lossy(&path::bytes(path)).into_owned();
        let shown = String::from_utf8_lossy(&smart_path(path, &self.pwd)).into_owned();
        let mut w = Vec::new();
        let mut counts = [0, 0];
        for (k, (key, list)) in [("errors", errors), ("warnings", warnings)]
            .into_iter()
            .enumerate()
        {
            if list.is_empty() {
                continue;
            }
            let list = problem_list(list, &abs, &shown);
            counts[k] = list.len();
            w.extend_from_slice(b",\"");
            w.extend_from_slice(key.as_bytes());
            w.extend_from_slice(b"\":[");
            for (i, m) in list.iter().enumerate() {
                if i > 0 {
                    w.push(b',');
                }
                string(&mut w, m);
            }
            w.push(b']');
        }
        self.problems
            .insert(path.to_path_buf(), (w, counts[0], counts[1]));
        Ok(())
    }

    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        self.begin()?;
        if self.error.is_some() {
            return Ok(());
        }
        let mut w = Vec::with_capacity(128 + offenses.len() * 320);
        if self.files_written > 0 {
            w.push(b',');
        }
        self.files_written += 1;
        w.extend_from_slice(b"{\"path\":");
        if let Err(e) = ruby_string(&mut w, &RStr::utf8(smart_path(path, &self.pwd))) {
            return self.fail(e);
        }
        w.extend_from_slice(b",\"offenses\":[");
        for (i, o) in offenses.iter().enumerate() {
            if i > 0 {
                w.push(b',');
            }
            if let Err(e) = offense(&mut w, o, source) {
                return self.fail(e);
            }
        }
        w.push(b']');
        if let Some((p, errors, warnings)) = self.problems.remove(path) {
            self.error_count += errors;
            self.warning_count += warnings;
            w.extend_from_slice(&p);
        }
        w.push(b'}');
        self.offense_count += offenses.len();
        self.emit(&w)
    }

    fn finished(&mut self, inspected_files: &[PathBuf]) -> io::Result<()> {
        self.begin()?;
        if let Some(e) = self.error.take() {
            // Upstream generates the document here and raises: it writes
            // nothing.
            self.buf.clear();
            self.out.flush()?;
            return Err(e.into_io());
        }
        let mut w = Vec::new();
        w.extend_from_slice(b"],\"summary\":{\"offense_count\":");
        number(&mut w, self.offense_count);
        if let Some(t) = self.target_file_count {
            w.extend_from_slice(b",\"target_file_count\":");
            number(&mut w, t);
        }
        w.extend_from_slice(b",\"inspected_file_count\":");
        number(&mut w, inspected_files.len());
        if self.error_count > 0 {
            w.extend_from_slice(b",\"error_count\":");
            number(&mut w, self.error_count);
        }
        if self.warning_count > 0 {
            w.extend_from_slice(b",\"warning_count\":");
            number(&mut w, self.warning_count);
        }
        w.extend_from_slice(b"}}");
        self.emit(&w)?;
        let buf = std::mem::take(&mut self.buf);
        self.out.write_all(&buf)?;
        self.out.flush()
    }
}
