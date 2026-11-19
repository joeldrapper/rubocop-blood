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
        let col = char_count(&self.src[self.line_starts[line]..byte]);
        (line + 1, col)
    }

    /// Number of characters in the byte range `begin..end`.
    pub fn char_len(&self, begin: usize, end: usize) -> usize {
        char_count(&self.src[begin..end])
    }
}

/// Counts UTF-8 characters (every byte that is not a continuation byte).
/// Non-UTF-8 encodings and CRLF normalisation are milestone 1 concerns.
pub fn char_count(bytes: &[u8]) -> usize {
    bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
}
