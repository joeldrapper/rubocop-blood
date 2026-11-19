//! Source positions.
//!
//! Everything inside the engine works in byte offsets into the file's source.
//! RuboCop reports 1-based lines and 0-based *character* columns (Parser's
//! convention), so conversion happens only at the reporting boundary, here.

/// Maps byte offsets to RuboCop's line / character-column convention.
pub struct LineIndex<'a> {
    src: &'a [u8],
    /// Byte offset at which each line starts. `line_starts[0] == 0`.
    line_starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(src: &'a [u8]) -> Self {
        let mut line_starts = vec![0];
        for (i, b) in src.iter().enumerate() {
            if *b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        LineIndex { src, line_starts }
    }

    /// 0-based line index containing `byte`.
    pub fn line_of(&self, byte: usize) -> usize {
        match self.line_starts.binary_search(&byte) {
            Ok(i) => i,
            Err(i) => i - 1,
        }
    }

    /// Byte offset where the 0-based line `line` starts.
    pub fn line_start(&self, line: usize) -> usize {
        self.line_starts[line]
    }

    /// (1-based line, 0-based character column) of a byte offset.
    pub fn line_col(&self, byte: usize) -> (usize, usize) {
        let line = self.line_of(byte);
        let col = self.char_len(self.line_starts[line], byte);
        (line + 1, col)
    }

    /// Number of characters in the byte range `begin..end`, as RuboCop
    /// counts them: Parser's source buffer replaces every CRLF with LF, so a
    /// `\r` directly followed by `\n` is not a character.
    pub fn char_len(&self, begin: usize, end: usize) -> usize {
        let crs = self.src[begin..end]
            .iter()
            .enumerate()
            .filter(|(i, b)| **b == b'\r' && self.src.get(begin + i + 1) == Some(&b'\n'))
            .count();
        char_count(&self.src[begin..end]) - crs
    }
}

/// Counts UTF-8 characters (every byte that is not a continuation byte).
/// Non-UTF-8 encodings are a milestone 1 concern.
pub fn char_count(bytes: &[u8]) -> usize {
    bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
}

#[cfg(test)]
mod tests {
    use super::LineIndex;

    #[test]
    fn columns_are_characters() {
        let src = "x = 'é'\ny".as_bytes();
        let idx = LineIndex::new(src);
        assert_eq!(idx.line_col(src.len() - 1), (2, 0));
        assert_eq!(idx.char_len(4, 8), 3); // 'é' is 4 bytes, 3 chars
    }

    #[test]
    fn crlf_counts_as_one_character() {
        let src = b"a = 1\r\nb";
        let idx = LineIndex::new(src);
        // Range over "1\r\n": Parser sees "1\n".
        assert_eq!(idx.char_len(4, 7), 2);
        // Column of the position just before LF is the line length.
        assert_eq!(idx.line_col(6), (1, 5));
        assert_eq!(idx.line_col(7), (2, 0));
    }
}
