//! `Style/HashTransformValues`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) is the `HashTransformMethod` mixin plus the
//! same four node patterns as `Style/HashTransformKeys` with the sides
//! swapped: the key must be `(lvar <key argument>)` and the value is
//! transformed. Both are [`hash_transform_method`] (see its docs for the
//! Parser-vs-Prism mapping) with [`Side::Values`]. The minimum target Ruby
//! (2.4) is applied by the runner.

use super::style_hash_transform_keys::hash_transform_method::{self, Side};
use crate::config::{Config, CopConfig};

pub const COP_NAME: &str = "Style/HashTransformValues";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashTransformValues),
    notes: "shares `hash_transform_method` with Style/HashTransformKeys; verified 0 diffs (offenses + edits): spec corpus g01-g04 (Ruby 2.3/2.4/2.5/2.6), full corpus own + default config, `--only` run, copdiff variants (Safe: true, SafeAutoCorrect: false, AutoCorrect: false/contextual, Ruby 2.5), `-a`/`-A` on repos and spec corpus, adversarial files (CRLF, Latin-1, binary, UTF-8, comments/heredocs/disable directives in blocks, `&.`, numblock/itblock, destructuring, nested offenses) at Ruby 2.3-2.7 (Parser), 3.3/3.4 (Prism) and no TargetRubyVersion",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashTransformValues;

impl super::NativeCop for HashTransformValues {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(hash_transform_method::Configured::new(
            COP_NAME,
            Side::Values,
            cop_config,
            config,
        )))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::hash_transform_method::{Configured, Side};
    use crate::source::SourceFile;
    use std::path::PathBuf;

    /// (message, source after that offense's correction) of each offense.
    fn run_at(src: &str, ruby: f64) -> Vec<(String, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
        let cop = Configured::with(super::COP_NAME, Side::Values, ruby, false);
        let mut offs = cop.check(&file, &parse.node(), b"/x/t.rb");
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (o.message.clone(), String::from_utf8(out).unwrap())
            })
            .collect()
    }

    fn run(src: &str) -> Vec<(String, String)> {
        run_at(src, 3.4)
    }

    #[test]
    fn values_side() {
        assert_eq!(
            run("{a: 1}.each_with_object({}) { |(k, v), h| h[k] = foo(v) }\n"),
            vec![(
                "Prefer `transform_values` over `each_with_object`.".to_string(),
                "{a: 1}.transform_values { |v| foo(v) }\n".to_string()
            )]
        );
        assert_eq!(
            run("Hash[x.to_h.map { |k, v| [k, v.to_s] }]\n")[0].1,
            "x.to_h.transform_values { |v| v.to_s }\n"
        );
        assert_eq!(
            run("x.to_h.map { |k, v| [k, v.to_s] }.to_h\n")[0].1,
            "x.to_h.transform_values { |v| v.to_s }\n"
        );
        assert_eq!(
            run("x.to_h.to_h { |k, v| [k, v.to_s] }\n")[0].1,
            "x.to_h.transform_values { |v| v.to_s }\n"
        );
        assert!(run_at("x.to_h.to_h { |k, v| [k, v.to_s] }\n", 2.5).is_empty());
        // The key side must stay the key argument; the transformed side
        // must not be the bare value or read the memo or the key.
        for src in [
            "x.to_h.map { |k, v| [k.to_s, v] }.to_h\n",
            "x.to_h.map { |k, v| [k, v] }.to_h\n",
            "x.to_h.map { |k, v| [k, k.to_s] }.to_h\n",
            "{a: 1}.each_with_object({}) { |(k, v), h| h[k] = h.size }\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }
}
