//! `DidYouMean::SpellChecker` (Ruby 3.3), which OptionParser uses for the
//! "Did you mean?" line after "invalid option".

fn normalize(s: &str) -> Vec<char> {
    s.to_lowercase().chars().filter(|&c| c != '@').collect()
}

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
            if !flags2[j] && j < len2 && s1[i] == s2[j] {
                flags2[j] = true;
                flags1[i] = true;
                m += 1.0;
                break;
            }
            j += 1;
        }
    }
    let mut k = 0;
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
            if s1[i] != s2[index] {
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

fn jaro_winkler(s1: &[char], s2: &[char]) -> f64 {
    let d = jaro(s1, s2);
    if d > 0.7 {
        let mut bonus = 0.0;
        for (i, c) in s1.iter().enumerate() {
            if s2.get(i) == Some(c) && i < 4 {
                bonus += 1.0;
            } else {
                break;
            }
        }
        d + bonus * 0.1 * (1.0 - d)
    } else {
        d
    }
}

fn levenshtein(s1: &[char], s2: &[char]) -> usize {
    let (n, m) = (s1.len(), s2.len());
    if n == 0 {
        return m;
    }
    if m == 0 {
        return n;
    }
    let mut d: Vec<usize> = (0..=m).collect();
    let mut x = 0;
    for (i1, c1) in s1.iter().enumerate() {
        let mut i = i1 + 1;
        for j in 0..m {
            let cost = usize::from(*c1 != s2[j]);
            x = (d[j + 1] + 1).min(i + 1).min(d[j] + cost);
            d[j] = i;
            i = x;
        }
        d[m] = x;
    }
    x
}

/// `DidYouMean::SpellChecker.new(dictionary:).correct(input)`.
pub fn correct<'a>(dictionary: &[&'a str], input: &str) -> Vec<&'a str> {
    let ninput = normalize(input);
    let threshold = if ninput.len() > 3 { 0.834 } else { 0.77 };
    let mut words: Vec<&str> = dictionary
        .iter()
        .copied()
        .filter(|w| jaro_winkler(&normalize(w), &ninput) >= threshold)
        .filter(|w| *w != input)
        .collect();
    // Upstream quirk: sorts by the distance of the *unnormalized* word.
    // Ruby's sort_by is not stable; ties keep dictionary order here.
    words.sort_by(|a, b| {
        let da = jaro_winkler(&a.chars().collect::<Vec<_>>(), &ninput);
        let db = jaro_winkler(&b.chars().collect::<Vec<_>>(), &ninput);
        da.partial_cmp(&db).unwrap_or(std::cmp::Ordering::Equal)
    });
    words.reverse();
    let lthreshold = (ninput.len() as f64 * 0.25).ceil() as usize;
    let mut corrections: Vec<&str> = words
        .iter()
        .copied()
        .filter(|c| levenshtein(&normalize(c), &ninput) <= lthreshold)
        .collect();
    if corrections.is_empty() {
        corrections = words
            .iter()
            .copied()
            .filter(|w| {
                let w = normalize(w);
                levenshtein(&w, &ninput) < ninput.len().min(w.len())
            })
            .take(1)
            .collect();
    }
    corrections
}

/// `DidYouMean::Formatter.message_for(corrections)`.
pub fn message_for(corrections: &[&str]) -> String {
    if corrections.is_empty() {
        String::new()
    } else {
        format!("\nDid you mean?  {}", corrections.join("\n               "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suggests_close_words() {
        let dict = ["only", "except", "lint", "only-guide-cops"];
        assert_eq!(correct(&dict, "onyl"), vec!["only"]);
        assert_eq!(correct(&dict, "zzzz"), Vec::<&str>::new());
        assert_eq!(
            message_for(&["a", "b"]),
            "\nDid you mean?  a\n               b"
        );
    }

    #[test]
    fn distances() {
        let c = |s: &str| s.chars().collect::<Vec<_>>();
        assert_eq!(levenshtein(&c("kitten"), &c("sitting")), 3);
        assert!((jaro(&c("martha"), &c("marhta")) - 0.944444).abs() < 1e-5);
    }
}
