//! The comment list RuboCop gets from its parser, from Prism's.
//!
//! Upstream (both the Parser gem for target Ruby < 3.3 and Prism's
//! translation layer for >= 3.3) lists every `#` comment, shebang and magic
//! comments included, and every `=begin`/`=end` block as one comment that
//! runs through the newline after `=end`. Nothing after `__END__` is a
//! comment, and `#` inside strings and heredocs is not one. Prism agrees on
//! all of that; the only adjustment is CRLF: Parser's source buffer turns
//! every `\r\n` into `\n`, so a `#` comment never ends with `\r`, while
//! Prism's (on raw bytes) may.
//!
//! Files with syntax errors (upstream behaviour): the Parser gem returns the
//! comments it lexed before the parser gave up, which is often only a
//! prefix of the file, and none at all when the parser raises (e.g. a
//! `RegexpError`); Prism's translation layer returns all of them. Only
//! `Lint/Syntax` reports on such files and it can't be disabled by name, so
//! this hardly matters (see `CommentConfig` for the one exception); this
//! module always returns Prism's full list.

use ruby_prism::{CommentType, ParseResult};

/// Byte range of one comment in the file's raw bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Comment {
    pub begin: usize,
    pub end: usize,
}

impl Comment {
    pub fn text<'a>(&self, src: &'a [u8]) -> &'a [u8] {
        &src[self.begin..self.end]
    }
}

/// The comments of a parsed file, in source order, as Parser lists them.
pub fn comments(parse: &ParseResult<'_>) -> Vec<Comment> {
    let line_offsets = parse.line_offsets();
    parse
        .comments()
        .map(|c| {
            let loc = c.location();
            let (begin, mut end) = (loc.start() as usize, loc.end() as usize);
            if c.type_() == CommentType::InlineComment
                && loc.as_slice().last() == Some(&b'\r')
                && line_offsets.binary_search(&(end as u32 + 1)).is_ok()
            {
                end -= 1;
            }
            Comment { begin, end }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(src: &[u8]) -> Vec<String> {
        let parse = ruby_prism::parse(src);
        comments(&parse)
            .iter()
            .map(|c| String::from_utf8_lossy(c.text(src)).into_owned())
            .collect()
    }

    #[test]
    fn matches_parser_comment_list() {
        let src = b"#!/usr/bin/env ruby\n# frozen_string_literal: true\nx = 1 # c1\n=begin\nfoo # rubocop:disable X\n=end\ny = <<~EOS\n  # not comment\nEOS\nz = \"a\n# no\nb\" # c2\nfoo\n  # c3\n  .bar\n__END__\n# data\n";
        assert_eq!(
            texts(src),
            [
                "#!/usr/bin/env ruby",
                "# frozen_string_literal: true",
                "# c1",
                "=begin\nfoo # rubocop:disable X\n=end\n",
                "# c2",
                "# c3"
            ]
        );
    }

    #[test]
    fn crlf_is_not_part_of_the_comment() {
        assert_eq!(texts(b"x = 1\r\n# c\r\ny = 2 # d\r\n"), ["# c", "# d"]);
        assert_eq!(
            texts(b"=begin\r\nx\r\n=end\r\ny\r\n"),
            ["=begin\r\nx\r\n=end\r\n"]
        );
    }

    #[test]
    fn syntax_errors_still_list_comments() {
        assert_eq!(texts(b"# a\nend end\n# b\n"), ["# a", "# b"]);
    }
}
