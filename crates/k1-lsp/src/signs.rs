//! Typing a sign by its name: `\dvd` offers `∣`, and `\` alone offers them all.
use crate::protocol::range;
use heather_syntax_v2::Span;
use serde_json::{Value, json};

/// Each sign with its names. Most are the names that Lean's editors use.
const SIGNS: &[(&str, &[&str])] = &[
    ("λ", &["fun", "lambda"]),
    ("→", &["to", "r"]),
    ("←", &["l", "from"]),
    ("↔", &["iff"]),
    ("∀", &["all", "forall"]),
    ("∃", &["ex", "exists"]),
    ("∧", &["and"]),
    ("∨", &["or"]),
    ("¬", &["not"]),
    ("≠", &["ne"]),
    ("≈", &["approx", "~~"]),
    ("#", &["apart", "#"]),
    ("∣", &["dvd", "divides", "|"]),
    ("∈", &["in", "mem"]),
    ("∉", &["notin", "nin"]),
    ("∪", &["cup", "union"]),
    ("∩", &["cap", "inter"]),
    ("∖", &["setminus", "\\"]),
    ("⊆", &["subseteq", "sub"]),
    ("×", &["times", "x"]),
    ("⟨", &["<", "langle"]),
    ("⟩", &[">", "rangle"]),
    ("ℕ", &["nat", "N"]),
    ("ℤ", &["int", "Z"]),
    ("ℚ", &["rat", "Q"]),
    ("ℝ", &["real", "R"]),
    ("∑", &["sum"]),
    ("∏", &["prod"]),
    ("∘", &["comp", "circ"]),
    ("⁻¹", &["inv", "-1"]),
    ("ᵀ", &["transpose", "^T"]),
    ("⋄", &["op", "diamond"]),
    ("∙", &["bullet"]),
    ("⊔", &["join", "lub"]),
    ("⊓", &["meet", "glb"]),
    ("⊕", &["xor", "oplus"]),
    ("⊢", &["vdash", "|-"]),
    ("↑", &["up", "u"]),
    ("⟦", &["[["]),
    ("⟧", &["]]"]),
];

/// The signs for the `\name` that ends at the cursor, or `None` when there is
/// none. The editor picks among them by what else is typed.
pub fn complete(source: &str, cursor: usize) -> Option<Vec<Value>> {
    let before = &source[..cursor];
    let start = before.rfind('\\')?;
    let typed = &before[start + 1..];
    if typed.len() > 8 || typed.chars().any(char::is_whitespace) || in_text(before, start) { return None }
    let span = Span { start: start as u32, end: cursor as u32 };
    Some(SIGNS.iter().flat_map(|(sign, names)| names.iter().map(move |name| (sign, name)))
        .filter(|(_, name)| name.starts_with(typed))
        .map(|(sign, name)| json!({
            "label": format!("\\{name}"),
            "detail": sign,
            // A piece of text.
            "kind": 1,
            "filterText": format!("\\{name}"),
            "textEdit": { "range": range(source, span), "newText": sign },
        }))
        .collect())
}

/// Whether this backslash is part of a string, as in `"\n"`.
fn in_text(before: &str, at: usize) -> bool {
    let line = before[..at].rfind('\n').map_or(0, |i| i + 1);
    before[line..at].matches('"').count() % 2 == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offered(source: &str) -> Option<Vec<String>> {
        complete(source, source.len()).map(|items| items.iter().map(|i| i["textEdit"]["newText"].as_str().unwrap().to_owned()).collect())
    }

    #[test]
    fn a_name_offers_its_sign() {
        assert_eq!(offered("theorem t: 7 \\dvd").unwrap(), ["∣"]);
        assert_eq!(offered("theorem t: 7 \\|").unwrap(), ["∣", "⊢"]);
        assert_eq!(offered("\\").unwrap().len(), SIGNS.iter().map(|(_, names)| names.len()).sum::<usize>());
        let item = &complete("∀ \\dvd", "∀ \\dvd".len()).unwrap()[0];
        assert_eq!(item["textEdit"]["range"], json!({ "start": { "line": 0, "character": 2 }, "end": { "line": 0, "character": 6 } }));
    }

    #[test]
    fn a_backslash_elsewhere_offers_nothing() {
        for source in ["x + y", "let s := \"\\n", "\\dvd x", "\\some_long_name"] { assert_eq!(offered(source), None, "{source}") }
    }

    #[test]
    fn a_name_belongs_to_one_sign() {
        let mut names: Vec<_> = SIGNS.iter().flat_map(|s| s.1).collect();
        let all = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), all);
    }
}
