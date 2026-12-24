//! `h.symm` and `h.trans(g)`.
mod programs;
use programs::check;

#[test]
fn a_proof_is_turned_and_joined_with_a_dot() {
    let (ok, text) = check("links", &[include_str!("links.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    ("theorem t(a, b: ℕ, h: a = b): b = a { h.symm() }", "a theorem without arguments has no `()`. Write `h.symm`"),
    ("theorem t(a, b: ℕ, h: a < b): b < a { h.symm }", "`a < b` can't be turned round: there is no instance of `Symmetric` for it"),
    ("theorem t(a, b, c: ℕ, h: a = b, g: c = a): a = c { h.trans(g) }", "the first step ends with `b`, and the next one begins with `c`"),
    ("theorem t(a, b, c: ℕ, h: a = b, g: b = c): a = c { h.trans }", "`trans` takes a proof of the next step, as in `h.trans(g)`"),
    ("theorem t(a, b, c: ℕ, h: a = b): a = c { h.trans(a) }", "`trans` takes a proof of the next step, and this proves Nat"),
    ("theorem t(P, Q: Sort, f: P → Q): P → Q { f.trans(f) }", "`P -> Q` has no `trans`"),
];

#[test]
fn what_cannot_be_linked_is_told() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::word;\nimport std::core::relation::laws;\n{text}\n")).collect();
    for ((source, reason), (ok, text)) in REFUSED.iter().zip(check("refused_links", &sources)) {
        assert!(!ok, "accepted: {source}");
        assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}");
    }
}
