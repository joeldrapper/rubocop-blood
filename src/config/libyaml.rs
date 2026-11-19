//! libyaml's event parser (via `unsafe-libyaml`, a line-for-line Rust
//! translation of libyaml 0.2.5, the version Psych 5.1.2 links against on
//! the pinned Ruby), behind a safe pull interface.
//!
//! Upstream parses config files with Psych, so which documents are
//! accepted, and the wording and position of every syntax error, are
//! libyaml's. `Psych::Parser#parse` presets the UTF-8 encoding for a UTF-8
//! string (`yaml_parser_set_encoding`), as done here.

use std::ffi::CStr;
use std::mem::MaybeUninit;

/// One parser event, with the data the loader needs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    StreamStart,
    StreamEnd,
    DocumentStart,
    DocumentEnd,
    Alias {
        anchor: String,
    },
    Scalar {
        anchor: Option<String>,
        tag: Option<String>,
        value: String,
        /// libyaml's `quoted_implicit`: a quoted (or block) scalar with no
        /// tag, which Psych never resolves (`Nodes::Scalar#quoted`).
        quoted: bool,
        /// 1-based line of the scalar's start.
        line: usize,
    },
    SequenceStart {
        anchor: Option<String>,
        tag: Option<String>,
    },
    SequenceEnd,
    MappingStart {
        anchor: Option<String>,
        tag: Option<String>,
    },
    MappingEnd,
}

/// A libyaml error, with Psych's message (`Psych::SyntaxError#message`
/// without the `(<file>): ` prefix): `<problem> <context> at line <l>
/// column <c>`, where the position is the context mark, 1-based, as
/// `make_exception` in Psych's `psych_parser.c` reports it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxError {
    pub message: String,
}

pub struct Parser<'a> {
    // Boxed: libyaml keeps pointers into the parser struct.
    parser: Box<MaybeUninit<unsafe_libyaml::yaml_parser_t>>,
    _input: &'a [u8],
    done: bool,
}

impl<'a> Parser<'a> {
    pub fn new(input: &'a str) -> Parser<'a> {
        let mut parser: Box<MaybeUninit<unsafe_libyaml::yaml_parser_t>> =
            Box::new(MaybeUninit::uninit());
        let bytes = input.as_bytes();
        // SAFETY: `parser` is initialised by `yaml_parser_initialize` before
        // any other use, and `bytes` outlives the parser (`'a`).
        unsafe {
            let p = parser.as_mut_ptr();
            if unsafe_libyaml::yaml_parser_initialize(p).fail {
                panic!("libyaml: out of memory");
            }
            unsafe_libyaml::yaml_parser_set_encoding(p, unsafe_libyaml::YAML_UTF8_ENCODING);
            unsafe_libyaml::yaml_parser_set_input_string(p, bytes.as_ptr(), bytes.len() as u64);
        }
        Parser {
            parser,
            _input: bytes,
            done: false,
        }
    }

    /// The next event; `None` after `StreamEnd` or an error.
    pub fn next_event(&mut self) -> Option<Result<Event, SyntaxError>> {
        if self.done {
            return None;
        }
        let mut event = MaybeUninit::<unsafe_libyaml::yaml_event_t>::uninit();
        // SAFETY: the parser is initialised; a successfully parsed event is
        // read and then freed with `yaml_event_delete`.
        unsafe {
            let p = self.parser.as_mut_ptr();
            if unsafe_libyaml::yaml_parser_parse(p, event.as_mut_ptr()).fail {
                self.done = true;
                return Some(Err(error(p)));
            }
            let ev = event.assume_init_mut();
            let out = convert(ev);
            unsafe_libyaml::yaml_event_delete(ev);
            if out == Event::StreamEnd {
                self.done = true;
            }
            Some(Ok(out))
        }
    }
}

impl Drop for Parser<'_> {
    fn drop(&mut self) {
        // SAFETY: initialised in `new`.
        unsafe { unsafe_libyaml::yaml_parser_delete(self.parser.as_mut_ptr()) }
    }
}

unsafe fn opt_str(p: *const u8) -> Option<String> {
    if p.is_null() {
        None
    } else {
        // SAFETY: libyaml's strings are NUL-terminated.
        Some(
            unsafe { CStr::from_ptr(p.cast()) }
                .to_string_lossy()
                .into_owned(),
        )
    }
}

unsafe fn convert(ev: &unsafe_libyaml::yaml_event_t) -> Event {
    // SAFETY: the union member read is the one `type_` selects.
    unsafe {
        match ev.type_ {
            unsafe_libyaml::YAML_STREAM_START_EVENT => Event::StreamStart,
            unsafe_libyaml::YAML_STREAM_END_EVENT => Event::StreamEnd,
            unsafe_libyaml::YAML_DOCUMENT_START_EVENT => Event::DocumentStart,
            unsafe_libyaml::YAML_DOCUMENT_END_EVENT => Event::DocumentEnd,
            unsafe_libyaml::YAML_ALIAS_EVENT => Event::Alias {
                anchor: opt_str(ev.data.alias.anchor).unwrap_or_default(),
            },
            unsafe_libyaml::YAML_SCALAR_EVENT => {
                let s = &ev.data.scalar;
                let bytes = std::slice::from_raw_parts(s.value, s.length as usize);
                Event::Scalar {
                    anchor: opt_str(s.anchor),
                    tag: opt_str(s.tag),
                    value: String::from_utf8_lossy(bytes).into_owned(),
                    quoted: s.quoted_implicit,
                    line: ev.start_mark.line as usize + 1,
                }
            }
            unsafe_libyaml::YAML_SEQUENCE_START_EVENT => Event::SequenceStart {
                anchor: opt_str(ev.data.sequence_start.anchor),
                tag: opt_str(ev.data.sequence_start.tag),
            },
            unsafe_libyaml::YAML_SEQUENCE_END_EVENT => Event::SequenceEnd,
            unsafe_libyaml::YAML_MAPPING_START_EVENT => Event::MappingStart {
                anchor: opt_str(ev.data.mapping_start.anchor),
                tag: opt_str(ev.data.mapping_start.tag),
            },
            unsafe_libyaml::YAML_MAPPING_END_EVENT => Event::MappingEnd,
            _ => unreachable!("libyaml returned no event"),
        }
    }
}

unsafe fn error(p: *mut unsafe_libyaml::yaml_parser_t) -> SyntaxError {
    // SAFETY: `p` is an initialised parser; its error fields are public
    // through `Deref` to `yaml_parser_t_prefix`.
    unsafe {
        let e: &unsafe_libyaml::yaml_parser_t = &*p;
        let problem = opt_str(e.problem.cast());
        let context = opt_str(e.context.cast());
        let err = [problem, context]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>()
            .join(" ");
        SyntaxError {
            message: format!(
                "{err} at line {} column {}",
                e.context_mark.line + 1,
                e.context_mark.column + 1
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn err(s: &str) -> String {
        let mut p = Parser::new(s);
        while let Some(ev) = p.next_event() {
            if let Err(e) = ev {
                return e.message;
            }
        }
        panic!("no error for {s:?}");
    }

    #[test]
    fn errors_read_like_psych() {
        // Messages checked against `YAML.safe_load` on Ruby 3.3.6.
        assert_eq!(
            err("A:\n  B: [:be, 1]\n"),
            "did not find expected node content while parsing a flow node at line 2 column 7"
        );
        assert_eq!(
            err("A:\n  B: [be, 1\n"),
            "did not find expected ',' or ']' while parsing a flow sequence at line 2 column 6"
        );
    }

    #[test]
    fn scalars() {
        let mut p = Parser::new("a: &x 'b'\nc: *x\n");
        let mut evs = vec![];
        while let Some(ev) = p.next_event() {
            evs.push(ev.unwrap());
        }
        assert_eq!(evs.len(), 10);
        assert_eq!(
            evs[4],
            Event::Scalar {
                anchor: Some("x".into()),
                tag: None,
                value: "b".into(),
                quoted: true,
                line: 1
            }
        );
        assert_eq!(evs[6], Event::Alias { anchor: "x".into() });
    }
}
