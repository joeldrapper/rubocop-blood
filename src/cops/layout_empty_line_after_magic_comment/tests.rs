//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, char length, message) of each offense.
type Summary = Vec<(usize, usize, usize, String)>;

/// The offenses, and the source with the corrections applied.
fn run(src: &[u8], number: Option<i64>) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elamc-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let option = number.map_or(String::new(), |n| format!("  NumberOfEmptyLines: {n}\n"));
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n  Enabled: true\n{option}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EmptyLineAfterMagicComment
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let offenses = cop.investigate(&file);
    let idx = source.line_index();
    let mut out = src.to_vec();
    let summary = offenses
        .iter()
        .map(|o| {
            if let Some(c) = &o.corrector {
                out = c.rewrite(&source.raw);
            }
            let (l, c) = idx.line_col(o.begin);
            (l, c + 1, idx.char_len(o.begin, o.end), o.message.clone())
        })
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    (summary, out)
}

fn msg(expected: usize, actual: usize) -> String {
    let lines = if expected == 1 { "line" } else { "lines" };
    format!("Expected at least {expected} empty {lines} after magic comments; found {actual}.")
}

fn offense_at(src: &[u8], line: usize) {
    let (offenses, _) = run(src, None);
    assert_eq!(
        offenses,
        [(line, 1, 1, msg(1, 0))],
        "{:?}",
        String::from_utf8_lossy(src)
    );
}

fn no_offense(src: &[u8]) {
    let (offenses, _) = run(src, None);
    assert_eq!(offenses, [], "{:?}", String::from_utf8_lossy(src));
}

#[test]
fn shebang_and_several_magic_comments() {
    let (offenses, out) = run(
        b"#!/usr/bin/env ruby\n# frozen_string_literal: true\nclass A; end\n",
        None,
    );
    assert_eq!(offenses, [(3, 1, 1, msg(1, 0))]);
    assert_eq!(
        out,
        b"#!/usr/bin/env ruby\n# frozen_string_literal: true\n\nclass A; end\n"
    );
    no_offense(b"#!/usr/bin/env ruby\nclass A; end\n");
    offense_at(
        b"# encoding: utf-8\n# frozen_string_literal: true\n# typed: true\nx = 1\n",
        4,
    );
    offense_at(
        b"# -*- coding: utf-8 -*-\n# typed: strict\n# not magic\n\nx\n",
        3,
    );
}

#[test]
fn magic_comment_followed_by_a_normal_comment() {
    offense_at(
        b"# frozen_string_literal: true\n# Some doc\nclass A; end\n",
        2,
    );
    offense_at(b"# frozen_string_literal: true\n# \xe6\x97\xa5\nx = 1\n", 2);
}

#[test]
fn begin_end_blocks() {
    no_offense(b"=begin\n# frozen_string_literal: true\n=end\nx = 1\n");
    // Unanchored editor patterns match inside the block; counting starts
    // at the block's first line.
    offense_at(b"=begin\n-*- coding: utf-8 -*-\n=end\nx = 1\n", 2);
    offense_at(
        b"=begin\n# vim: ft=ruby, fileencoding=utf-8\n=end\nx = 1\n",
        2,
    );
    offense_at(b"# typed: true\n=begin\nfoo\n=end\nx\n", 2);
}

#[test]
fn blank_lines_and_magic_only_files() {
    no_offense(b"# frozen_string_literal: true\n\nx = 1\n");
    no_offense(b"# frozen_string_literal: true\n   \t\nx\n");
    no_offense(b"# frozen_string_literal: true\n\0\nx\n");
    no_offense(b"# frozen_string_literal: true\n");
    no_offense(b"# frozen_string_literal: true");
    no_offense(b"# frozen_string_literal: true\n\n\n");
    // `processed_source.lines` ends at `__END__`.
    no_offense(b"# frozen_string_literal: true\n__END__\nfoo\n");
    no_offense(b"# frozen_string_literal: true\n\n__END__\n");
    offense_at(b"# frozen_string_literal: true\nx\n# typed: true\n", 2);
    no_offense(b"x = 1 # frozen_string_literal: true\ny = 2\n");
}

#[test]
fn crlf_and_bom() {
    let (offenses, out) = run(b"# frozen_string_literal: true\r\nx = 1\r\n", None);
    assert_eq!(offenses, [(2, 1, 1, msg(1, 0))]);
    assert_eq!(out, b"# frozen_string_literal: true\r\n\nx = 1\r\n");
    offense_at(b"\xef\xbb\xbf# frozen_string_literal: true\nx = 1\n", 2);
    no_offense(b"\xef\xbb\xbf# frozen_string_literal: true\r\n\r\nx = 1\r\n");
}

#[test]
fn number_of_empty_lines() {
    let src = b"# frozen_string_literal: true\r\n\r\nx = 1\r\n";
    let (offenses, out) = run(src, Some(2));
    assert_eq!(offenses, [(2, 1, 1, msg(2, 1))]);
    assert_eq!(out, b"# frozen_string_literal: true\r\n\n\r\nx = 1\r\n");
    let (offenses, out) = run(b"# typed: true\nx\n", Some(3));
    assert_eq!(offenses, [(2, 1, 1, msg(3, 0))]);
    assert_eq!(out, b"# typed: true\n\n\n\nx\n");
}

#[test]
fn magic_comment_styles() {
    for text in [
        "# frozen_string_literal: true",
        "# FROZEN-STRING-LITERAL: TRUE",
        "# frozen_string_literal: yes",
        "# encoding: utf-8",
        "# coding: utf-8 extra",
        "# rbs_inline: enabled",
        "# warn_indent: true",
        "# shareable_constant_value: literal",
        "# typed: \u{fc}",
        "# -*- encoding: utf-8; frozen_string_literal: true -*-",
        "# vim: ft=ruby, fileencoding=utf-8",
        "#vim: a=b, fileencoding=x",
    ] {
        assert!(magic_comment(text), "{text}");
    }
    for text in [
        "# rbs_inline: maybe",
        "# vim: fileencoding=utf-8",
        "# vim: fileencoding=x, ",
        "# -*- ; ; -*- frozen_string_literal: true",
        "# frozen_string_literal: true # x",
        "# typed: \u{fffd}",
        "# rubocop:disable Foo",
    ] {
        assert!(!magic_comment(text), "{text}");
    }
}

#[test]
fn rejects_invalid_number() {
    let dir = std::env::temp_dir().join(format!("rubocop-native-elamc-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("{COP_NAME}:\n  NumberOfEmptyLines: 0\n"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    assert!(
        EmptyLineAfterMagicComment
            .configure(&cop_config, &config)
            .is_err()
    );
    let _ = std::fs::remove_dir_all(&dir);
}
