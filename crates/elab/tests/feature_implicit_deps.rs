//! Implicit module dependencies for language features
//! (`issues/feature-implicit-module-dependencies.md`).
//!
//! Mutual `decreases` groups lower their shared motive to nested `pair::Pair`
//! and lexicographic `decreases` measures lower their order and proofs to
//! `logic::Or` / `logic::And` / `logic::Not` / `logic::Inl` / `logic::Inr`.
//! Because generated terms use canonical module-qualified names:
//! - a module reaches them through `common`'s or any import's closure without
//!   hand-importing `pair` or `logic`,
//! - a client's own `Pair` / `And` / `Or` / `Not` declarations cannot shadow
//!   or break the generated lowering,
//! - when `pair` is absent everywhere, mutual `decreases` still reports the
//!   clear error naming `import pair;`, and
//! - `Lint::UnusedImport` flags a now-redundant `import pair;` when `common`
//!   already reaches `pair` (without false positives when the client itself
//!   uses bare `Pair`).

use std::sync::OnceLock;

use heather_elab::{Elaborator, Lint, SemanticImage, Warning};

use crate::support;

const NAT_ONLY_PREFIX: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
];

const NAT_PAIR_PREFIX: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
];

const INDUCT_DRAIN: &str = r#"
theorem drained(n: Nat): drain(n) = 0 {
    drain::induct(λ (m: Nat) => drain(m) = 0,
        λ eq => eq,
        λ k eq ih => trans(eq, ih),
        n)
}
"#;

// Build the actual prefix on demand. Preloading bool would hide missing
// helpers when drain's optional branch equations are generated.
fn check_drain(function: &str, proof: &str) -> (Elaborator, Vec<u8>) {
    use heather_elab::LintProfile::Default;
    let src = format!("import logic; import bool; import nat;\n{function}\n{proof}");
    let mut modules: Vec<_> = NAT_ONLY_PREFIX.iter().map(|&(name, body)| (name, body, Default)).collect();
    modules.push(("probe", &src, Default));
    let mut e = Elaborator::with_prelude().unwrap();
    let out = e.elab_modules_on_demand(&modules, &[modules.len() - 1], None, true).unwrap();
    for pair in out.records.windows(2) {
        assert_eq!(pair[0].base_psi_len + pair[0].extension.len(), pair[1].base_psi_len,
            "unrecorded bindings between {} and {}", pair[0].item_name, pair[1].item_name);
    }
    let function = out.records.iter().find(|r| r.module == "probe" && r.item_name == "drain").unwrap();
    (e, function.static_fingerprint.clone())
}

#[test]
fn suspended_induction_commits_its_equations_with_the_proof() {
    let src = "fn drain(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => drain(k) } }";
    // The first attempt creates drain::induct, then suspends on late.
    // Replay needs a record for every binding the retry refers to.
    let proof = INDUCT_DRAIN.replace("λ eq => eq,", "λ eq => trans(eq, late()),")
        + "\ntheorem late(): 0 = 0 { refl }";
    let (proved, _) = check_drain(src, &proof);
    assert!(proved.has_global("probe::drained"));
}

#[test]
fn structural_induction_demands_bool_helpers_when_the_proof_is_requested() {
    let src = "fn drain(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => drain(k) } }";
    let (alone, _) = check_drain(src, "");
    assert!(!alone.has_global("bool::Bool::picked_true"));
    let (proved, _) = check_drain(src, INDUCT_DRAIN);
    assert!(proved.has_global("probe::drained"));
}

#[test]
fn measured_induction_demands_bool_equation_helpers_before_lowering() {
    let src = r#"
fn drain(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => drain(k) }
    on ?dec1 := { k.lt_succ_self() };
}
"#;
    let (alone, before) = check_drain(src, "");
    assert!(!alone.has_global("bool::Bool::picked_true"));
    let (proved, after) = check_drain(src, INDUCT_DRAIN);
    assert!(proved.has_global("probe::drained"));
    assert_ne!(before, after, "adding the proof must invalidate a capture without the principle");
}

static NAT_ONLY_BASE: OnceLock<SemanticImage> = OnceLock::new();
static NAT_PAIR_BASE: OnceLock<SemanticImage> = OnceLock::new();

fn nat_only_elab() -> Elaborator {
    NAT_ONLY_BASE
        .get_or_init(|| support::semantic_test_base(NAT_ONLY_PREFIX).semantic_image())
        .elaborator()
}

fn nat_pair_elab_with_common(common_src: &str) -> Elaborator {
    let mut e = NAT_PAIR_BASE
        .get_or_init(|| support::semantic_test_base(NAT_PAIR_PREFIX).semantic_image())
        .elaborator();
    e.elab_module_source("common", common_src)
        .unwrap_or_else(|err| panic!("common failed: {err}"));
    let _ = e.take_warnings();
    e
}

fn unused_import_warnings(e: &mut Elaborator) -> Vec<Warning> {
    e.take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::UnusedImport)
        .collect()
}

fn apply_fixes(src: &str, warnings: &[Warning]) -> String {
    let mut edits: Vec<(usize, usize, &str)> = warnings
        .iter()
        .filter_map(|w| {
            w.fix
                .as_ref()
                .map(|f| (f.span.start, f.span.end, f.replacement.as_str()))
        })
        .collect();
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out = src.to_string();
    for (start, end, repl) in edits.into_iter().rev() {
        out.replace_range(start..end, repl);
    }
    out
}

const THREE_MEMBER_MUTUAL_GROUP: &str = r#"
fn tier0(n: Nat) -> Nat decreases n {
    tier1(n)
}
fn tier1(n: Nat) -> Nat decreases n {
    tier2(n)
}
fn tier2(n: Nat) -> Nat decreases n {
    match n {
        Zero => 1,
        Succ(k) => tier0(k) decreasing step,
    }
    on decreasing step := k.lt_succ_self();
}
theorem tier0_eval(): tier0(3) = 1 { refl }
theorem tier1_eval(): tier1(2) = 1 { refl }
theorem tier2_eval(): tier2(0) = 1 { refl }
"#;

#[test]
fn mutual_decreases_works_when_pair_is_qualified_only_via_common() {
    // `common` imports `pair` without exporting `Pair`, so `pair` is strictly
    // qualified-only (`pair::Pair` resolves; bare `Pair` does not).
    let mut e = nat_pair_elab_with_common("import pair;\n");

    let src = format!("import nat;\n{THREE_MEMBER_MUTUAL_GROUP}");
    e.elab_module_source("client", &src)
        .unwrap_or_else(|err| panic!("mutual decreases should succeed via qualified-only common: {err}"));
    assert!(
        unused_import_warnings(&mut e).is_empty(),
        "expected zero unused-import warnings"
    );

    // Negative control: bare `Pair` really is NOT in scope in `client`.
    let mut e_neg = nat_pair_elab_with_common("import pair;\n");
    let err = e_neg
        .elab_module_source("client_bare", "fn nope(p: Pair<Nat, Nat>) -> Nat { 0 }\n")
        .expect_err("bare Pair should not be in scope when common only imports pair");
    assert!(
        err.to_string().contains("Pair"),
        "expected error naming Pair, got: {err}"
    );
}

#[test]
fn mutual_decreases_ignores_client_shadowing_inductive_pair() {
    // Even if `client` declares its own unrelated `inductive Pair` shadowing
    // bare `Pair`, mutual `decreases` still uses `pair::Pair` and `.fst`/`.snd`
    // projections cleanly.
    let mut e = nat_pair_elab_with_common("import pair;\n");
    let src = format!(
        r#"import nat;

inductive Pair {{ MyPair(tag: Nat) }}

fn unwrap_local_pair(p: Pair) -> Nat {{
    match p {{ MyPair(n) => n }}
}}

{THREE_MEMBER_MUTUAL_GROUP}

theorem uses_both(): unwrap_local_pair(MyPair(tier0(2))) = 1 {{ refl }}
"#
    );
    e.elab_module_source("shadow_client", &src)
        .unwrap_or_else(|err| panic!("mutual decreases should ignore local Pair shadowing: {err}"));
}

#[test]
fn mutual_decreases_without_pair_anywhere_still_errors_clearly() {
    // Without `pair` in any import or `common` closure, mutual `decreases`
    // must still fail with the clear message naming `import pair;`.
    let mut e = nat_only_elab();
    let src = format!("import nat;\n{THREE_MEMBER_MUTUAL_GROUP}");
    let err = e
        .elab_module_source("no_pair_client", &src)
        .expect_err("mutual decreases without pair anywhere must fail");
    let msg = err.to_string();
    assert!(
        msg.contains("import pair;"),
        "expected diagnostic naming `import pair;`, got: {msg}"
    );
}

#[test]
fn unused_import_flags_redundant_import_pair_under_common() {
    for (label, common_src) in [
        ("qualified-only common", "import pair;\n"),
        ("exporting common", "export pair::{Pair};\n"),
    ] {
        let mut e = nat_pair_elab_with_common(common_src);
        let src = format!("import nat;\nimport pair;\n{THREE_MEMBER_MUTUAL_GROUP}");
        let exp = e
            .explain_module_imports("client", &src)
            .unwrap_or_else(|err| panic!("[{label}] elaboration failed: {err}"));
        let ws = unused_import_warnings(&mut e);

        assert_eq!(
            ws.len(),
            1,
            "[{label}] expected exactly 1 unused-import warning for `pair`, got {ws:?}"
        );
        assert!(
            ws[0].msg.contains("unused import `pair`"),
            "[{label}] unexpected warning: {}",
            ws[0].msg
        );

        let pair_entry = exp
            .imports
            .iter()
            .find(|i| i.module == "pair")
            .expect("pair entry");
        assert!(
            !pair_entry.required && pair_entry.reasons.is_empty(),
            "[{label}] redundant `import pair;` must not be required: {pair_entry:?}"
        );

        let nat_entry = exp
            .imports
            .iter()
            .find(|i| i.module == "nat")
            .expect("nat entry");
        assert!(
            nat_entry.required,
            "[{label}] `import nat;` is used bare via `.lt_succ_self()`: {nat_entry:?}"
        );

        // Applying the mechanical fix removes `import pair;` and re-checks cleanly.
        let fixed = apply_fixes(&src, &ws);
        assert!(!fixed.contains("import pair;"), "[{label}] fixed:\n{fixed}");
        let mut e2 = nat_pair_elab_with_common(common_src);
        e2.elab_module_source("client", &fixed)
            .unwrap_or_else(|err| panic!("[{label}] fixed source failed: {err}"));
        assert!(
            unused_import_warnings(&mut e2).is_empty(),
            "[{label}] fixed source should have 0 unused-import warnings"
        );
    }
}

#[test]
fn unused_import_keeps_import_pair_when_client_writes_bare_pair() {
    // Negative control: when `common` only reaches `pair` qualified-only and
    // the client itself writes bare `Pair`, `import pair;` IS required and
    // must NOT be flagged.
    let mut e = nat_pair_elab_with_common("import pair;\n");
    let src = format!(
        r#"import nat;
import pair;

fn mk_pair(n: Nat) -> Pair<Nat, Nat> {{ Pair(n, n) }}

{THREE_MEMBER_MUTUAL_GROUP}
"#
    );
    let exp = e
        .explain_module_imports("bare_pair_client", &src)
        .expect("should elaborate");
    let ws = unused_import_warnings(&mut e);
    assert!(ws.is_empty(), "bare Pair use must keep `import pair;`: {ws:?}");
    let pair_entry = exp.imports.iter().find(|i| i.module == "pair").unwrap();
    assert!(pair_entry.required, "pair should be required: {pair_entry:?}");
}

#[test]
fn lexicographic_decreases_works_when_logic_is_qualified_only_and_shadowed() {
    // `nat` imports `logic`, so `logic` is reachable qualified-only through
    // `nat`'s closure without `import logic;`. Even when the client shadows
    // bare `And`, `Or`, `Not`, `Inl`, `Inr`, lexicographic `decreases (m, n)`
    // elaborates cleanly via `logic::*`.
    let mut e = nat_only_elab();
    let src = r#"import nat;

inductive And { LocalAnd }
inductive Or { Inl, Inr }
fn Not(n: Nat) -> Nat { n }

fn countdown(m: Nat, n: Nat) -> Nat decreases (m, n) {
    match m {
        Zero => 0,
        Succ(m1) => match n {
            Zero => countdown(m1, 1) decreasing outer,
            Succ(n1) => countdown(Succ(m1), n1) decreasing inner,
        },
    }
    on decreasing outer := logic::Inl(m1.lt_succ_self());
    on decreasing inner := logic::Inr(logic::And(Succ(m1).le_refl(), n1.lt_succ_self()));
}

theorem countdown_eval(): countdown(2, 1) = 0 { refl }
"#;
    e.elab_module_source("lex_shadow_client", src)
        .unwrap_or_else(|err| panic!("lexicographic decreases should use qualified logic::*: {err}"));
}
