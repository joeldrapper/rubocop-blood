//! What `Cop::Base` does to an offense after the cop reports it, for the
//! offenses Rust produces (native cops, `Lint/RedundantCopDisableDirective`)
//! and, for messages, the bridge's too: `find_severity` (the `Severity`
//! override), `use_corrector`/`new_offense` (`AutoCorrect`), and
//! `MessageAnnotator#annotate`.

use crate::cli::Options;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::rstring::{RStr, RubyError};

/// The run options `MessageAnnotator` reads.
#[derive(Clone, Debug, Default)]
pub struct AnnotateOptions {
    pub debug: bool,
    /// `-D`/`--[no-]display-cop-names`.
    pub display_cop_names: Option<bool>,
    /// The last `-f` value as given (`options[:format]`).
    pub format: Option<String>,
    pub extra_details: bool,
    pub display_style_guide: bool,
}

impl AnnotateOptions {
    pub fn from_options(o: &Options) -> AnnotateOptions {
        AnnotateOptions {
            debug: o.debug,
            display_cop_names: o.display_cop_names,
            format: o.format.clone(),
            extra_details: o.extra_details,
            display_style_guide: o.display_style_guide,
        }
    }
}

/// `MessageAnnotator` for one (config, cop) pair.
pub struct Annotator<'a> {
    pub config: &'a Config,
    pub cop_name: &'a str,
    pub cop_config: &'a CopConfig,
    pub opts: &'a AnnotateOptions,
}

impl Annotator<'_> {
    fn all_cops(&self, key: &str) -> Option<&Value> {
        self.config.all_cops(key)
    }

    fn display_cop_names(&self) -> bool {
        if self.opts.debug {
            return true;
        }
        match self.opts.display_cop_names {
            Some(false) => return false,
            Some(true) => return true,
            None => {}
        }
        if self.opts.format.as_deref() == Some("json") {
            return false;
        }
        self.all_cops("DisplayCopNames").is_some_and(Value::truthy)
    }

    fn extra_details(&self) -> bool {
        self.opts.extra_details || self.all_cops("ExtraDetails").is_some_and(Value::truthy)
    }

    fn details(&self) -> Option<String> {
        match self.cop_config.get("Details") {
            None | Some(Value::Nil) => None,
            Some(v) => {
                let s = v.to_s();
                (!s.is_empty()).then_some(s)
            }
        }
    }

    fn style_guide_base_url(&self) -> Option<String> {
        let dept = match self.cop_name.rfind('/') {
            Some(i) => &self.cop_name[..i],
            None => "",
        };
        let from_dept = match self.config.get(dept) {
            Some(Value::Hash(h)) => crate::config::value::hget(h, "StyleGuideBaseURL")
                .filter(|v| v.truthy())
                .map(Value::to_s),
            _ => None,
        };
        from_dept.or_else(|| {
            self.all_cops("StyleGuideBaseURL")
                .filter(|v| v.truthy())
                .map(Value::to_s)
        })
    }

    fn style_guide_url(&self) -> Option<String> {
        let url = match self.cop_config.get("StyleGuide") {
            None | Some(Value::Nil) => return None,
            Some(v) => v.to_s(),
        };
        if url.is_empty() {
            return None;
        }
        match self.style_guide_base_url() {
            Some(base) if !base.is_empty() => Some(uri_join(&base, &url)),
            _ => Some(url),
        }
    }

    fn reference_urls(&self) -> Vec<String> {
        let mut out = vec![];
        for key in ["References", "Reference"] {
            match self.cop_config.get(key) {
                None | Some(Value::Nil) => {}
                Some(Value::Array(a)) => out.extend(a.iter().map(Value::to_s)),
                Some(v) => out.push(v.to_s()),
            }
        }
        out.retain(|u| !u.is_empty());
        out
    }

    fn urls(&self) -> Vec<String> {
        let mut out: Vec<String> = self.style_guide_url().into_iter().collect();
        out.extend(self.reference_urls());
        out
    }

    /// `MessageAnnotator#annotate` of an offense's message, which may be
    /// a Ruby string that is not plain text (see `src/rstring.rs`).
    pub fn annotate_offense(&self, o: &mut Offense) {
        if o.message_state.is_none() {
            o.message = self.annotate(&o.message);
            return;
        }
        if let Ok(m) = self.annotate_rstr(o.message_rstr()) {
            o.set_message_rstr(m);
        }
        // Otherwise upstream's `add_offense` raises
        // `Encoding::CompatibilityError` (a binary message with non-ASCII
        // bytes, and non-ASCII `Details` or URLs); not reproduced, the
        // message stays unannotated.
    }

    /// `MessageAnnotator#annotate` on a Ruby string.
    fn annotate_rstr(&self, message: RStr) -> Result<RStr, RubyError> {
        let mut m = message;
        if self.display_cop_names() {
            // "#{cop_name}: #{message}"
            m = RStr::interp(&[&RStr::utf8(self.cop_name), &RStr::utf8(": "), &m])?;
        }
        if self.extra_details()
            && let Some(d) = self.details()
        {
            // message += " #{details}"
            m = m.plus(&RStr::utf8(format!(" {d}")))?;
        }
        if self.display_style_guide() {
            let urls = self.urls();
            if !urls.is_empty() {
                // "#{message} (#{links})"
                m = RStr::interp(&[
                    &m,
                    &RStr::utf8(" ("),
                    &RStr::utf8(urls.join(", ")),
                    &RStr::utf8(")"),
                ])?;
            }
        }
        Ok(m)
    }

    fn display_style_guide(&self) -> bool {
        self.opts.display_style_guide
            || self
                .all_cops("DisplayStyleGuide")
                .is_some_and(Value::truthy)
    }

    /// `MessageAnnotator#annotate`.
    pub fn annotate(&self, message: &str) -> String {
        let mut m = if self.display_cop_names() {
            format!("{}: {message}", self.cop_name)
        } else {
            message.to_string()
        };
        if self.extra_details()
            && let Some(d) = self.details()
        {
            m.push(' ');
            m.push_str(&d);
        }
        if self.display_style_guide() {
            let urls = self.urls();
            if !urls.is_empty() {
                m = format!("{m} ({})", urls.join(", "));
            }
        }
        m
    }
}

/// `Cop::Base#custom_severity`: `Ok(None)` without a `Severity` key, `Err`
/// with upstream's warning text for an invalid one.
pub fn custom_severity(cop_config: &CopConfig) -> Result<Option<Severity>, String> {
    match cop_config.get("Severity") {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(v) => {
            let s = v.to_s();
            match Severity::parse(&s) {
                Some(sev) => Ok(Some(sev)),
                None => Err(format!(
                    "Warning: Invalid severity '{s}'. Valid severities are info, refactor, convention, warning, error, fatal."
                )),
            }
        }
    }
}

/// `AutoCorrect` as `Cop::Base` reads it: `(correctable, keep edits)` for an
/// offense whose cop offered a correction. Without `-a`, an offense is
/// correctable when `AutoCorrect` is `always`/`true` (the default), or
/// `contextual` outside editor mode; `false`/`disabled` also drops the edits.
pub fn autocorrect_policy(cop_config: &CopConfig, editor_mode: bool) -> (bool, bool) {
    let v = cop_config
        .get("AutoCorrect")
        .cloned()
        .unwrap_or(Value::str("always"));
    let always = v == Value::Bool(true) || v == Value::str("always");
    let contextual = v == Value::str("contextual");
    let disabled = v == Value::Bool(false) || v == Value::str("disabled");
    (always || (contextual && !editor_mode), !disabled)
}

/// Applies `Severity`, `AutoCorrect` and `Safe`/`SafeAutoCorrect` to an
/// offense Rust produced.
/// `warn` receives an invalid-severity warning (upstream prints it once per
/// offense).
pub fn apply_overrides(
    o: &mut Offense,
    cop_config: &CopConfig,
    editor_mode: bool,
    warn: &mut dyn FnMut(String),
) {
    match custom_severity(cop_config) {
        Ok(Some(s)) => o.severity = s,
        Ok(None) => {}
        Err(w) => warn(w),
    }
    // `Offense#correction_safe` is `safe_autocorrect?`:
    // `cop_config.fetch('Safe', true) && cop_config.fetch('SafeAutoCorrect', true)`.
    let flag = |k: &str| cop_config.get(k).is_none_or(Value::truthy);
    o.correction_safe = flag("Safe") && flag("SafeAutoCorrect");
    if o.correctable {
        let (correctable, keep_edits) = autocorrect_policy(cop_config, editor_mode);
        o.correctable = correctable;
        if !keep_edits {
            o.edits.clear();
        }
    }
}

/// Ruby's `URI.join(base, url).to_s` for the URLs style guides use
/// (RFC 3986 reference resolution).
pub fn uri_join(base: &str, reference: &str) -> String {
    let has_scheme = |s: &str| {
        s.find(':').is_some_and(|i| {
            i > 0
                && s[..i]
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c))
                && s.starts_with(|c: char| c.is_ascii_alphabetic())
        })
    };
    if has_scheme(reference) {
        return reference.to_string();
    }
    let (scheme, rest) = match base.find(':') {
        Some(i) if has_scheme(base) => (&base[..i], &base[i + 1..]),
        _ => ("", base),
    };
    let (authority, path_q) = match rest.strip_prefix("//") {
        Some(r) => {
            let end = r.find(['/', '?', '#']).unwrap_or(r.len());
            (Some(&r[..end]), &r[end..])
        }
        None => (None, rest),
    };
    let path_q = path_q.split('#').next().unwrap_or("");
    let (bpath, bquery) = match path_q.find('?') {
        Some(i) => (&path_q[..i], Some(&path_q[i..])),
        None => (path_q, None),
    };
    let prefix = {
        let mut p = String::new();
        if !scheme.is_empty() {
            p.push_str(scheme);
            p.push(':');
        }
        if let Some(a) = authority {
            p.push_str("//");
            p.push_str(a);
        }
        p
    };
    if let Some(r) = reference.strip_prefix("//") {
        return format!(
            "{}{}//{r}",
            scheme,
            if scheme.is_empty() { "" } else { ":" }
        );
    }
    if reference.is_empty() {
        return format!("{prefix}{bpath}{}", bquery.unwrap_or(""));
    }
    if reference.starts_with('#') {
        return format!("{prefix}{bpath}{}{reference}", bquery.unwrap_or(""));
    }
    if reference.starts_with('?') {
        return format!("{prefix}{bpath}{reference}");
    }
    let (rpath, rtail) = match reference.find(['?', '#']) {
        Some(i) => (&reference[..i], &reference[i..]),
        None => (reference, ""),
    };
    let merged = if rpath.starts_with('/') {
        rpath.to_string()
    } else if authority.is_some() && bpath.is_empty() {
        format!("/{rpath}")
    } else {
        match bpath.rfind('/') {
            Some(i) => format!("{}{rpath}", &bpath[..=i]),
            None => rpath.to_string(),
        }
    };
    format!("{prefix}{}{rtail}", remove_dot_segments(&merged))
}

fn remove_dot_segments(path: &str) -> String {
    let mut out: Vec<&str> = vec![];
    let segs: Vec<&str> = path.split('/').collect();
    for (i, seg) in segs.iter().enumerate() {
        let last = i + 1 == segs.len();
        match *seg {
            "." => {
                if last {
                    out.push("");
                }
            }
            ".." => {
                if out.len() > 1 {
                    out.pop();
                }
                if last {
                    out.push("");
                }
            }
            s => out.push(s),
        }
    }
    out.join("/")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joins_style_guide_urls() {
        assert_eq!(
            uri_join("https://rubystyle.guide", "#consistent-string-literals"),
            "https://rubystyle.guide#consistent-string-literals"
        );
        assert_eq!(
            uri_join("https://rails.rubystyle.guide/", "#time"),
            "https://rails.rubystyle.guide/#time"
        );
        assert_eq!(
            uri_join("https://example.com/a/b", "c/d"),
            "https://example.com/a/c/d"
        );
        assert_eq!(
            uri_join("https://example.com/a/b", "/x"),
            "https://example.com/x"
        );
        assert_eq!(
            uri_join("https://example.com/a/", "../y#z"),
            "https://example.com/y#z"
        );
        assert_eq!(uri_join("https://a.b", "https://c.d/e"), "https://c.d/e");
    }
}
