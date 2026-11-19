//! `Gem::Version` and `Gem::Requirement`, as far as RuboCop uses them
//! (gemspec `required_ruby_version`, `NewCops` versions, lockfile versions).

use super::regex::Lazy;
use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq)]
enum Seg {
    Num(u64),
    Str(String),
}

#[derive(Clone, Debug)]
pub struct GemVersion {
    /// The version string as `Gem::Version#to_s` prints it.
    pub string: String,
    segments: Vec<Seg>,
}

static VERSION_CORRECT: Lazy =
    Lazy::new(r"\A\s*([0-9]+(?>\.[0-9a-zA-Z]+)*(-[0-9A-Za-z-]+(\.[0-9A-Za-z-]+)*)?)?\s*\z");

impl GemVersion {
    /// `Gem::Version.correct?`.
    pub fn correct(s: &str) -> bool {
        VERSION_CORRECT.is_match(s)
    }

    /// `Gem::Version.new`; `None` for a malformed version.
    pub fn new(s: &str) -> Option<GemVersion> {
        if !Self::correct(s) {
            return None;
        }
        let stripped = s.trim();
        let string = if stripped.is_empty() {
            "0".to_string()
        } else {
            stripped.replace('-', ".pre.")
        };
        let mut segments = vec![];
        let mut cur = String::new();
        let flush = |cur: &mut String, segments: &mut Vec<Seg>| {
            if cur.is_empty() {
                return;
            }
            if cur.as_bytes()[0].is_ascii_digit() {
                segments.push(Seg::Num(cur.parse().unwrap_or(u64::MAX)));
            } else {
                segments.push(Seg::Str(cur.clone()));
            }
            cur.clear();
        };
        for c in string.chars() {
            let kind_digit = c.is_ascii_digit();
            if c.is_ascii_alphanumeric() {
                if let Some(last) = cur.chars().last()
                    && last.is_ascii_digit() != kind_digit
                {
                    flush(&mut cur, &mut segments);
                }
                cur.push(c);
            } else {
                flush(&mut cur, &mut segments);
            }
        }
        flush(&mut cur, &mut segments);
        Some(GemVersion {
            string: stripped.to_string(),
            segments,
        })
    }

    fn prerelease(&self) -> bool {
        self.string.chars().any(|c| c.is_ascii_alphabetic())
    }

    fn canonical_segments(&self) -> Vec<Seg> {
        // _split_segments: release part up to the first string segment.
        let idx = self
            .segments
            .iter()
            .position(|s| matches!(s, Seg::Str(_)))
            .unwrap_or(self.segments.len());
        let mut release: Vec<Seg> = self.segments[..idx].to_vec();
        let mut pre: Vec<Seg> = self.segments[idx..].to_vec();
        while matches!(release.last(), Some(Seg::Num(0))) {
            release.pop();
        }
        while matches!(pre.last(), Some(Seg::Num(0))) {
            pre.pop();
        }
        release.extend(pre);
        release
    }

    fn release(&self) -> GemVersion {
        if !self.prerelease() {
            return self.clone();
        }
        let segs: Vec<Seg> = self
            .segments
            .iter()
            .take_while(|s| matches!(s, Seg::Num(_)))
            .cloned()
            .collect();
        GemVersion {
            string: segs_to_s(&segs),
            segments: segs,
        }
    }

    fn bump(&self) -> GemVersion {
        let mut segs: Vec<Seg> = self.segments.clone();
        while segs.iter().any(|s| matches!(s, Seg::Str(_))) {
            segs.pop();
        }
        if segs.len() > 1 {
            segs.pop();
        }
        if let Some(Seg::Num(n)) = segs.last_mut() {
            *n += 1;
        }
        GemVersion {
            string: segs_to_s(&segs),
            segments: segs,
        }
    }

    /// `[major, minor]` segments as `Float("#{major}.#{minor}")`.
    pub fn major_minor_float(&self) -> Option<f64> {
        let part = |i: usize| match self.segments.get(i) {
            Some(Seg::Num(n)) => n.to_string(),
            Some(Seg::Str(s)) => s.clone(),
            None => String::new(),
        };
        format!("{}.{}", part(0), part(1)).parse().ok()
    }
}

fn segs_to_s(segs: &[Seg]) -> String {
    segs.iter()
        .map(|s| match s {
            Seg::Num(n) => n.to_string(),
            Seg::Str(s) => s.clone(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

impl PartialEq for GemVersion {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for GemVersion {}
impl PartialOrd for GemVersion {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for GemVersion {
    fn cmp(&self, other: &Self) -> Ordering {
        let l = self.canonical_segments();
        let r = other.canonical_segments();
        let limit = l.len().max(r.len());
        for i in 0..limit {
            let a = l.get(i).cloned().unwrap_or(Seg::Num(0));
            let b = r.get(i).cloned().unwrap_or(Seg::Num(0));
            if a == b {
                continue;
            }
            return match (a, b) {
                (Seg::Str(_), Seg::Num(_)) => Ordering::Less,
                (Seg::Num(_), Seg::Str(_)) => Ordering::Greater,
                (Seg::Num(x), Seg::Num(y)) => x.cmp(&y),
                (Seg::Str(x), Seg::Str(y)) => x.cmp(&y),
            };
        }
        Ordering::Equal
    }
}

#[derive(Clone, Debug)]
pub struct GemRequirement {
    reqs: Vec<(String, GemVersion)>,
}

static REQUIREMENT: Lazy = Lazy::new(
    r"\A\s*(=|!=|>|<|>=|<=|~>)?\s*([0-9]+(?>\.[0-9a-zA-Z]+)*(-[0-9A-Za-z-]+(\.[0-9A-Za-z-]+)*)?)\s*\z",
);

impl GemRequirement {
    /// `Gem::Requirement.new(*strings)`; the error is Ruby's
    /// `BadRequirementError` message.
    pub fn new(strings: &[String]) -> Result<GemRequirement, String> {
        let mut uniq: Vec<&String> = vec![];
        for s in strings {
            if !uniq.contains(&s) {
                uniq.push(s);
            }
        }
        let mut reqs = vec![];
        for s in uniq {
            let caps = REQUIREMENT.get().captures(s).ok_or_else(|| {
                format!("Illformed requirement [{}]", super::value::inspect_str(s))
            })?;
            let op = caps.at(1).unwrap_or("=").to_string();
            let v = GemVersion::new(caps.at(2).unwrap_or("0")).unwrap();
            reqs.push((op, v));
        }
        if reqs.is_empty() {
            reqs.push((">=".into(), GemVersion::new("0").unwrap()));
        }
        Ok(GemRequirement { reqs })
    }

    pub fn satisfied_by(&self, v: &GemVersion) -> bool {
        self.reqs.iter().all(|(op, r)| match op.as_str() {
            "=" => v == r,
            "!=" => v != r,
            ">" => v > r,
            "<" => v < r,
            ">=" => v >= r,
            "<=" => v <= r,
            "~>" => v >= r && v.release() < r.bump(),
            _ => false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(s: &str) -> GemVersion {
        GemVersion::new(s).unwrap()
    }

    #[test]
    fn versions() {
        assert!(v("1.19") < v("1.20"));
        assert!(v("1.2.0") == v("1.2"));
        assert!(v("8.2.0.alpha") < v("8.2.0"));
        assert_eq!(v("8.2.0.alpha").string, "8.2.0.alpha");
        assert_eq!(v("8.2.0.alpha").major_minor_float(), Some(8.2));
        let r = GemRequirement::new(&[">= 2.7".into()]).unwrap();
        assert!(!r.satisfied_by(&v("2.6.99")));
        assert!(r.satisfied_by(&v("2.7.99")));
        let r = GemRequirement::new(&["~> 3.1".into()]).unwrap();
        assert!(r.satisfied_by(&v("3.3.99")));
        assert!(!r.satisfied_by(&v("4.0.99")));
        assert!(GemRequirement::new(&["junk".into()]).is_err());
    }
}
