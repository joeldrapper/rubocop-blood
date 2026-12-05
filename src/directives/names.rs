//! Cop name handling: `Cop::Badge.parse`, `Registry#qualified_cop_name`
//! (as directives call it: `correct_namespace: false`, warnings on) and
//! `NameSimilarity.find_similar_name` (Ruby's `DidYouMean::SpellChecker`).

use super::registry::CopRegistry;

/// A parsed cop identifier (`Cop::Badge`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Badge {
    pub department: Option<String>,
    pub cop_name: Option<String>,
}

impl Badge {
    /// `Badge.parse`: splits on `/` (dropping trailing empty parts, as
    /// `String#split` does) and camel-cases each part.
    pub fn parse(identifier: &str) -> Badge {
        let mut parts: Vec<String> = identifier.split('/').map(camel_case).collect();
        while parts.last().is_some_and(String::is_empty) {
            parts.pop();
        }
        let cop_name = parts.pop();
        let department = if parts.is_empty() {
            None
        } else {
            Some(parts.join("/"))
        };
        Badge {
            department,
            cop_name,
        }
    }

    pub fn qualified(&self) -> bool {
        self.department.is_some()
    }

    pub fn to_s(&self) -> String {
        let cop = self.cop_name.as_deref().unwrap_or("");
        match &self.department {
            Some(d) => format!("{d}/{cop}"),
            None => cop.to_string(),
        }
    }

    /// `Badge#match_name?`: the list names the cop or its department.
    pub fn match_name(&self, given: &[String]) -> bool {
        let s = self.to_s();
        given
            .iter()
            .any(|g| *g == s || Some(g.as_str()) == self.department.as_deref())
    }

    fn with_department(&self, dept: &str) -> String {
        format!("{dept}/{}", self.cop_name.as_deref().unwrap_or(""))
    }
}

/// `Badge.camel_case`.
fn camel_case(part: &str) -> String {
    if part == "rspec" {
        return "RSpec".to_string();
    }
    let b = part.as_bytes();
    let mut out = String::with_capacity(part.len());
    let mut i = 0;
    while i < b.len() {
        let at_start = i == 0 || b[i - 1] == b'\n';
        if at_start && b[i].is_ascii_lowercase() {
            out.push(b[i].to_ascii_uppercase() as char);
            i += 1;
        } else if b[i] == b'_' && b.get(i + 1).is_some_and(u8::is_ascii_lowercase) {
            out.push(b[i + 1].to_ascii_uppercase() as char);
            i += 2;
        } else {
            let ch = part[i..].chars().next().unwrap_or('\u{fffd}');
            out.push(ch);
            i += ch.len_utf8().max(1);
        }
    }
    out
}

/// The error `Registry#qualified_cop_name` raises for a bare name that
/// several departments have. Upstream it aborts the run (exit 2) with
/// `Error: <message>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AmbiguousCopName {
    pub message: String,
}

/// `Cop::Registry.qualified_cop_name(name, path, correct_namespace: false)`.
/// Warnings (printed upstream as `<smart path>: Warning: <text>`) are pushed
/// to `warnings`.
pub fn qualified_cop_name(
    reg: &dyn CopRegistry,
    name: &str,
    path: &str,
    warnings: &mut Vec<String>,
) -> Result<String, AmbiguousCopName> {
    let badge = Badge::parse(name);
    if !badge.qualified() && unqualified_cop_name(reg, name) {
        let mut msg = format!("no department given for {name}.");
        if path.ends_with(".rb") {
            msg.push_str(" Run `rubocop -a --only Migration/DepartmentName` to fix.");
        }
        warnings.push(msg);
    }
    if reg.cop_exists(&badge.to_s()) || badge.qualified() {
        return Ok(name.to_string());
    }
    let potential: Vec<String> = reg
        .departments()
        .into_iter()
        .map(|d| badge.with_department(d))
        .filter(|n| reg.cop_exists(n))
        .collect();
    match potential.len() {
        0 => Ok(name.to_string()),
        1 => Ok(potential.into_iter().next().unwrap_or_default()),
        _ => Err(AmbiguousCopName {
            message: format!(
                "Ambiguous cop name `{}` used in {path} needs department qualifier. Did you mean {}?",
                badge.to_s(),
                potential.join(" or ")
            ),
        }),
    }
}

/// `Registry#unqualified_cop_names.include?(name)`.
fn unqualified_cop_name(reg: &dyn CopRegistry, name: &str) -> bool {
    name == "RedundantCopDisableDirective"
        || reg
            .cop_names()
            .iter()
            .any(|n| n.rsplit('/').next() == Some(name))
}

/// `RedundantCopDisableDirective`'s suggestion for an unknown cop: a
/// registered cop with the same base name, else the closest name by
/// `DidYouMean::SpellChecker`.
pub fn similar_cop_name(reg: &dyn CopRegistry, cop: &str) -> Option<String> {
    let names = reg.cop_names();
    let basename = format!("/{}", cop.rsplit('/').next().unwrap_or(cop));
    if let Some(same) = names.iter().find(|n| n.ends_with(&basename)) {
        return Some(same.to_string());
    }
    find_similar_name(cop, &names)
}

/// `NameSimilarity.find_similar_name`.
///
/// Upstream sorts candidates with Ruby's unstable `sort_by!`, reproduced by
/// [`ruby_sort_by_float`], so candidates with exactly equal Jaro-Winkler
/// distances come out in Ruby's order (`Style/Fo` suggests `Style/For`, not
/// `Style/Not`).
pub fn find_similar_name(target: &str, names: &[&str]) -> Option<String> {
    let dictionary: Vec<&str> = names.iter().copied().filter(|n| *n != target).collect();
    spell_correct(target, &dictionary).into_iter().next()
}

/// `NameSimilarity.find_similar_names`: every correction, best first.
pub fn find_similar_names(target: &str, names: &[&str]) -> Vec<String> {
    let dictionary: Vec<&str> = names.iter().copied().filter(|n| *n != target).collect();
    spell_correct(target, &dictionary)
}

fn normalize(s: &str) -> Vec<char> {
    s.to_lowercase().chars().filter(|&c| c != '@').collect()
}

/// `DidYouMean::SpellChecker#correct`.
fn spell_correct(input: &str, dictionary: &[&str]) -> Vec<String> {
    let normalized_input = normalize(input);
    let threshold = if normalized_input.len() > 3 {
        0.834
    } else {
        0.77
    };
    let mut words: Vec<&str> = dictionary
        .iter()
        .copied()
        .filter(|w| jaro_winkler(&normalize(w), &normalized_input) >= threshold)
        .filter(|w| *w != input)
        .collect();
    let mut keyed: Vec<(f64, &str)> = words
        .iter()
        .map(|w| {
            (
                jaro_winkler(&w.chars().collect::<Vec<_>>(), &normalized_input),
                *w,
            )
        })
        .collect();
    ruby_sort_by_float(&mut keyed);
    keyed.reverse();
    words = keyed.into_iter().map(|(_, w)| w).collect();

    let lev_threshold = (normalized_input.len() as f64 * 0.25).ceil() as usize;
    let corrections: Vec<String> = words
        .iter()
        .filter(|c| levenshtein(&normalize(c), &normalized_input) <= lev_threshold)
        .map(|s| s.to_string())
        .collect();
    if !corrections.is_empty() {
        return corrections;
    }
    words
        .iter()
        .find(|w| {
            let w = normalize(w);
            let length = normalized_input.len().min(w.len());
            levenshtein(&w, &normalized_input) < length
        })
        .map(|s| vec![s.to_string()])
        .unwrap_or_default()
}

/// Ruby 3.3's `sort_by`/`sort_by!` when every key is a Float (or Fixnum):
/// `rb_uniform_intro_sort_2` in `enum.c`, an unstable introsort. Equal keys
/// end up exactly where Ruby puts them. Keys must not be NaN.
pub fn ruby_sort_by_float<T: Copy>(v: &mut [(f64, T)]) {
    // `RARRAY_LEN(ary) > 2`: the buffer holds key/value pairs.
    let n = v.len();
    if n < 2 {
        return;
    }
    if v.windows(2).all(|w| w[0].0 <= w[1].0) {
        return;
    }
    // `CHAR_BIT * sizeof(n) - nlz_intptr(n) - 1`: floor(log2(n)).
    let d = (usize::BITS - n.leading_zeros() - 1) as usize;
    uniform_quicksort_intro(v, 0, n, d << 1);
}

/// `rb_uniform_quicksort_intro_2` on `v[begin..end]`.
fn uniform_quicksort_intro<T: Copy>(v: &mut [(f64, T)], begin: usize, end: usize, d: usize) {
    if end - begin <= 16 {
        uniform_insertionsort(v, begin, end);
        return;
    }
    if d == 0 {
        uniform_heapsort(v, begin, end);
        return;
    }
    let (a, b, c) = (v[begin].0, v[begin + ((end - begin) >> 1)].0, v[end - 1].0);
    // `med3_val`.
    let x = if a < b {
        if b < c {
            b
        } else if c < a {
            a
        } else {
            c
        }
    } else if c < b {
        b
    } else if a < c {
        a
    } else {
        c
    };
    let mut i = begin as isize;
    let mut j = end as isize - 1;
    loop {
        while v[i as usize].0 < x {
            i += 1;
        }
        while x < v[j as usize].0 {
            j -= 1;
        }
        if i <= j {
            v.swap(i as usize, j as usize);
            i += 1;
            j -= 1;
        }
        if i > j {
            break;
        }
    }
    let j = (j + 1) as usize;
    let i = i as usize;
    if end - j > 1 {
        uniform_quicksort_intro(v, j, end, d - 1);
    }
    if i - begin > 1 {
        uniform_quicksort_intro(v, begin, i, d - 1);
    }
}

/// `rb_uniform_insertionsort_2`.
fn uniform_insertionsort<T: Copy>(v: &mut [(f64, T)], begin: usize, end: usize) {
    if end - begin < 2 {
        return;
    }
    for index in begin + 1..end {
        let tmp = v[index];
        let mut j = index;
        if tmp.0 < v[begin].0 {
            while begin < j {
                v[j] = v[j - 1];
                j -= 1;
            }
        } else {
            while tmp.0 < v[j - 1].0 {
                v[j] = v[j - 1];
                j -= 1;
            }
        }
        v[j] = tmp;
    }
}

/// `rb_uniform_heap_down_2`: `len` is the last index.
fn uniform_heap_down<T: Copy>(v: &mut [(f64, T)], begin: usize, mut offset: usize, len: usize) {
    let tmp = v[begin + offset];
    loop {
        let mut c = (offset << 1) + 1;
        if c > len {
            break;
        }
        if c < len && v[begin + c].0 < v[begin + c + 1].0 {
            c += 1;
        }
        if tmp.0 >= v[begin + c].0 {
            break;
        }
        v[begin + offset] = v[begin + c];
        offset = c;
    }
    v[begin + offset] = tmp;
}

/// `rb_uniform_heapsort_2`.
fn uniform_heapsort<T: Copy>(v: &mut [(f64, T)], begin: usize, end: usize) {
    let n = end - begin;
    if n < 2 {
        return;
    }
    let mut offset = n >> 1;
    while offset > 0 {
        offset -= 1;
        uniform_heap_down(v, begin, offset, n - 1);
    }
    let mut offset = n - 1;
    while offset > 0 {
        v.swap(begin, begin + offset);
        offset -= 1;
        uniform_heap_down(v, begin, 0, offset);
    }
}

/// `DidYouMean::Jaro.distance`.
fn jaro(a: &[char], b: &[char]) -> f64 {
    let (s1, s2) = if a.len() > b.len() { (b, a) } else { (a, b) };
    let (len1, len2) = (s1.len(), s2.len());
    let mut m = 0.0f64;
    let mut t = 0.0f64;
    let range = (len2 / 2).saturating_sub(1);
    let mut flags1 = vec![false; len1];
    let mut flags2 = vec![false; len2 + range + 1];
    for i in 0..len1 {
        let last = i + range;
        let mut j = i.saturating_sub(range);
        while j <= last {
            if !flags2[j] && s2.get(j) == Some(&s1[i]) {
                flags2[j] = true;
                flags1[i] = true;
                m += 1.0;
                break;
            }
            j += 1;
        }
    }
    let mut k = 0usize;
    for i in 0..len1 {
        if flags1[i] {
            let mut j = k;
            let mut index = k;
            while j < len2 {
                index = j;
                if flags2[j] {
                    k = j + 1;
                    break;
                }
                j += 1;
            }
            // Ruby: `k = while ... end` is nil (then 0 in the next `j = k`) when
            // the loop ends without `break`; a set flag always follows, so the
            // loop always breaks.
            if s1[i] != *s2.get(index).unwrap_or(&'\0') {
                t += 1.0;
            }
        }
    }
    t = (t / 2.0).floor();
    if m == 0.0 {
        0.0
    } else {
        (m / len1 as f64 + m / len2 as f64 + (m - t) / m) / 3.0
    }
}

/// `DidYouMean::JaroWinkler.distance`.
fn jaro_winkler(a: &[char], b: &[char]) -> f64 {
    let d = jaro(a, b);
    if d > 0.7 {
        let mut prefix = 0;
        for (i, c) in a.iter().enumerate() {
            if b.get(i) == Some(c) && i < 4 {
                prefix += 1;
            } else {
                break;
            }
        }
        d + (prefix as f64 * 0.1 * (1.0 - d))
    } else {
        d
    }
}

/// `DidYouMean::Levenshtein.distance`.
fn levenshtein(a: &[char], b: &[char]) -> usize {
    let (n, m) = (a.len(), b.len());
    if n == 0 {
        return m;
    }
    if m == 0 {
        return n;
    }
    let mut d: Vec<usize> = (0..=m).collect();
    let mut x = 0;
    for (i0, c1) in a.iter().enumerate() {
        let mut i = i0 + 1;
        for j in 0..m {
            let cost = usize::from(*c1 != b[j]);
            let (ins, del, sub) = (d[j + 1] + 1, i + 1, d[j] + cost);
            x = if ins < del && ins < sub {
                ins
            } else if del < sub {
                del
            } else {
                sub
            };
            d[j] = i;
            i = x;
        }
        d[m] = x;
    }
    x
}

#[cfg(test)]
mod tests {
    use super::super::registry::CopIndex;
    use super::*;

    #[test]
    fn badge_parse() {
        assert_eq!(Badge::parse("line_length").to_s(), "LineLength");
        assert_eq!(Badge::parse("rspec/foo").to_s(), "RSpec/Foo");
        assert_eq!(
            Badge::parse("Layout/LineLength").to_s(),
            "Layout/LineLength"
        );
        assert!(!Badge::parse("LineLength").qualified());
    }

    #[test]
    fn qualification() {
        let reg = CopIndex::rubocop_1_92_3();
        let mut w = vec![];
        assert_eq!(
            qualified_cop_name(&reg, "LineLength", "a.rb", &mut w).unwrap(),
            "Layout/LineLength"
        );
        assert_eq!(
            w,
            [
                "no department given for LineLength. Run `rubocop -a --only Migration/DepartmentName` to fix."
            ]
        );
        w.clear();
        assert_eq!(
            qualified_cop_name(&reg, "line_length", "a.rb", &mut w).unwrap(),
            "Layout/LineLength"
        );
        assert!(w.is_empty());
        assert_eq!(
            qualified_cop_name(&reg, "Lint/LineLength", "a.rb", &mut w).unwrap(),
            "Lint/LineLength"
        );
        assert_eq!(
            qualified_cop_name(&reg, "layout/line_length", "a.rb", &mut w).unwrap(),
            "layout/line_length"
        );
        let err = qualified_cop_name(&reg, "MultipleComparison", "/x/a.rb", &mut w).unwrap_err();
        assert_eq!(
            err.message,
            "Ambiguous cop name `MultipleComparison` used in /x/a.rb needs department qualifier. \
             Did you mean Lint/MultipleComparison or Style/MultipleComparison?"
        );
    }

    #[test]
    fn similar_names() {
        let reg = CopIndex::rubocop_1_92_3();
        assert_eq!(
            similar_cop_name(&reg, "Lint/LineLength").as_deref(),
            Some("Layout/LineLength")
        );
        assert_eq!(
            similar_cop_name(&reg, "Style/StringLiteral").as_deref(),
            Some("Style/StringLiterals")
        );
        assert_eq!(similar_cop_name(&reg, "Foo/Bar"), None);
        // `Style/For` and `Style/Not` tie; Ruby's `sort_by!` puts `For` first.
        assert_eq!(
            similar_cop_name(&reg, "Style/Fo").as_deref(),
            Some("Style/For")
        );
    }

    /// Ruby 3.3: `(0..20).sort_by { |i| (i % 3).to_f }` and for
    /// 40 elements mod 7 (insertion sort and quicksort paths).
    #[test]
    fn ruby_sort_by_matches_ruby() {
        let run = |n: usize, m: usize| {
            let mut v: Vec<(f64, usize)> = (0..n).map(|i| ((i % m) as f64, i)).collect();
            ruby_sort_by_float(&mut v);
            v.into_iter().map(|(_, i)| i).collect::<Vec<_>>()
        };
        assert_eq!(
            run(21, 3),
            [
                0, 18, 3, 15, 6, 12, 9, 19, 16, 13, 10, 7, 4, 1, 11, 8, 14, 5, 17, 2, 20
            ]
        );
        assert_eq!(
            run(40, 7),
            [
                28, 21, 14, 35, 7, 0, 22, 1, 29, 15, 36, 8, 2, 9, 16, 30, 37, 23, 10, 3, 17, 31,
                24, 38, 32, 39, 25, 18, 11, 4, 26, 19, 33, 12, 5, 27, 20, 13, 34, 6
            ]
        );
    }
}
