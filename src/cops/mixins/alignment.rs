//! Upstream's `Alignment` mixin (`lib/rubocop/cop/mixin/alignment.rb`): the
//! parts that do not depend on a cop's own offense bookkeeping. A cop keeps
//! its `register_offense` (the `@current_offenses` check and the
//! `AlignmentCorrector` call) itself.

use crate::config::{Config, CopConfig, Value};
use crate::cops::util::{begins_its_line, display_column, is_space, line_start_of, line0};
use crate::source::SourceFile;

/// `configured_indentation_width`: `cop_config['IndentationWidth'] ||
/// config.for_cop('Layout/IndentationWidth')['Width'] || 2`. A value that
/// is not an integer is left to the bridge.
pub fn configured_indentation_width(
    cop_config: &CopConfig,
    config: &Config,
) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

/// `using_tabs?`: `Layout/IndentationStyle: EnforcedStyle: tabs`.
pub fn using_tabs(config: &Config) -> bool {
    config
        .for_cop("Layout/IndentationStyle")
        .and_then(|c| c.str("EnforcedStyle"))
        == Some("tabs")
}

/// `/\S.*/.match(line).begin(0)` for the line holding `byte`: how many
/// whitespace characters start it (the `with_fixed_indentation` base of
/// the alignment cops, before adding the indentation width).
pub fn line_indentation(src: &SourceFile, byte: usize) -> usize {
    let start = line_start_of(src, byte);
    src.raw[start..]
        .iter()
        .take_while(|&&b| is_space(b))
        .count()
}

/// `each_bad_alignment(items, base_column)`: for every item (a
/// `(begin, end)` range, in order) that starts a new line and begins it,
/// with a `column_delta` (`base_column - display_column`) that is not 0,
/// calls `bad(begin, end, column_delta)`.
pub fn each_bad_alignment(
    src: &SourceFile,
    items: &[(usize, usize)],
    base_column: i64,
    mut bad: impl FnMut(usize, usize, i64),
) {
    let mut prev_line: i64 = -1;
    for &(begin, end) in items {
        let line = line0(src, begin) as i64;
        if line > prev_line && begins_its_line(src, begin) {
            let column_delta = base_column - display_column(src, begin) as i64;
            if column_delta != 0 {
                bad(begin, end, column_delta);
            }
        }
        prev_line = line;
    }
}
