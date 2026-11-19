//! Files a plugin turns into Ruby before RuboCop reads them (rubocop-md:
//! Markdown with its prose commented out behind a marker and code-block
//! indentation removed). Upstream reads the directives from that Ruby's
//! comments and reports offenses in the file's own lines, so the directive
//! machinery runs on the processed Ruby and positions move between the two
//! line by line, as `Markdown::Document#original_range` moves them.

/// Byte offsets between a file and the Ruby made of it, which has the same
/// lines with different starts (`line_offset`: processed line length minus
/// the file's).
pub struct LineMap {
    raw: Vec<(usize, usize)>,
    processed: Vec<(usize, usize)>,
}

/// `(start, length without the line break)` of every line.
fn lines(b: &[u8]) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut start = 0;
    for (i, &c) in b.iter().enumerate() {
        if c == b'\n' {
            let mut end = i;
            if end > start && b[end - 1] == b'\r' {
                end -= 1;
            }
            out.push((start, end - start));
            start = i + 1;
        }
    }
    out.push((start, b.len() - start));
    out
}

fn map(off: usize, from: &[(usize, usize)], to: &[(usize, usize)]) -> usize {
    let line = from.partition_point(|&(s, _)| s <= off).saturating_sub(1);
    let Some(&(to_start, to_len)) = to.get(line).or(to.last()) else {
        return off;
    };
    let (from_start, from_len) = from[line];
    let col = (off - from_start) as isize + to_len as isize - from_len as isize;
    to_start + col.clamp(0, to_len as isize) as usize
}

impl LineMap {
    pub fn new(raw: &[u8], processed: &[u8]) -> LineMap {
        LineMap {
            raw: lines(raw),
            processed: lines(processed),
        }
    }

    pub fn to_processed(&self, off: usize) -> usize {
        map(off, &self.raw, &self.processed)
    }

    pub fn to_raw(&self, off: usize) -> usize {
        map(off, &self.processed, &self.raw)
    }
}

#[cfg(test)]
mod tests {
    use super::LineMap;

    #[test]
    fn maps_marker_and_indentation() {
        let raw = b"Prose\r\n  x = 1\n";
        let processed = b"#<--rubocop/md-->Prose\nx = 1\n";
        let m = LineMap::new(raw, processed);
        assert_eq!(m.to_processed(2), 19); // "o" of Prose
        assert_eq!(m.to_raw(19), 2);
        assert_eq!(m.to_processed(9), 23); // "x"
        assert_eq!(m.to_raw(23), 9);
        assert_eq!(m.to_raw(1), 0); // inside the marker
    }
}
