//! Round 4 of `docs/metaprogramming/host-elaboration-interface-design.md` (§19): `generate
//! g(args);` runs a `Tac<List<Decl>>` at a module's top level and publishes
//! the declarations it builds. The library's probes
//! (`lib/_tests/std/tactic/derive_tests.hthr`) pin what Heather can state:
//! the generated lemmas at their statements and the refusals of malformed
//! output. These are what it cannot: generated declarations crossing a module
//! boundary, the parser's refusals, and forged references.

use std::sync::OnceLock;

use heather_elab::{ElabError, Elaborator, SemanticImage};

use crate::support;

const MODULES: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../lib/std/data/list.hthr")),
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
    ("derive", include_str!("../../../lib/std/tactic/derive.hthr")),
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn elaborator() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

fn message(error: ElabError) -> String {
    match error {
        ElabError::Elab { msg, .. } => msg,
        other => other.to_string(),
    }
}

const PRELUDE: &str = "import logic;\nimport bool;\nimport nat;\nimport list;\nimport char;\nimport string;\nimport tactic;\nimport derive;\n";

/// A generated lemma is an ordinary declaration of its module: another
/// module imports it like any other, at its statement.
#[test]
fn generated_declarations_cross_modules() {
    let mut e = elaborator();
    let tm = format!("{PRELUDE}inductive Tm {{ Var(n: Nat), App(f: Tm, a: Tm) }}\ngenerate congruences(Tm);\n");
    e.elab_module_source("terms", &tm).unwrap_or_else(|err| panic!("{}", err.render(&tm)));
    let client = "import logic;
         import nat;
         import terms;
         theorem app(f, g, a, b: Tm, hf: f = g, ha: a = b): Tm::App(f, a) = Tm::App(g, b) { Tm::cong_App(hf, ha) }
         theorem var(n: Nat): Tm::Var(n + 0) = Tm::Var(n) { Tm::cong_Var(refl) }";
    e.elab_source(client).unwrap_or_else(|err| panic!("{}", err.render(client)));
}

/// A generator runs at the module's empty context; a section's or an
/// `assuming` block's head would be a context it has no way to see, so the
/// parser refuses both rather than run it outside them.
#[test]
fn generate_stays_at_top_level() {
    let in_section = format!("{PRELUDE}inductive Tm {{ Var(n: Nat) }}\nsection(n: Nat) {{ generate congruences(Tm); }}\n");
    let why = message(elaborator().elab_source(&in_section).expect_err("a generate in a section"));
    assert!(why.contains("a `generate` cannot be in a section yet"), "{why}");
    let assuming = format!("{PRELUDE}inductive Tm {{ Var(n: Nat) }}\nassuming n: Nat {{ generate congruences(Tm); }}\n");
    let why = message(elaborator().elab_source(&assuming).expect_err("a generate under assuming"));
    assert!(why.contains("a `generate` cannot yet inherit an `assuming` telescope"), "{why}");
}

/// Without the protocol there is nothing to run.
#[test]
fn generate_needs_the_protocol() {
    let src = "fn g(n: Nat) → Nat { n }\ngenerate g(3);\n";
    let why = message(elaborator().elab_source(src).expect_err("no protocol"));
    assert!(why.contains("add `import tactic;`"), "{why}");
}

/// Parameters, statements and bodies refer to locals the run introduced;
/// a reference to one it never issued is refused, not trusted.
#[test]
fn forged_parameters_are_refused() {
    let src = format!(
        "{PRELUDE}inductive Tm {{ Var(n: Nat) }}
         fn forged(t: Expr) → Tac<List<Decl>> {{
             Pure([Decl(AsFunction, \"f\", [Param(LocalRef(7), False)], t, Local(LocalRef(7)))])
         }}
         generate forged(Tm);"
    );
    let why = message(elaborator().elab_source(&src).expect_err("a forged parameter"));
    assert!(why.contains("`generate forged(…)`") && why.contains("`f`"), "{why}");
}

/// A declaration's name must be one a source declaration could have.
#[test]
fn names_are_checked() {
    let src = format!(
        "{PRELUDE}inductive Tm {{ Var(n: Nat) }}
         fn badly_named(t: Expr) → Tac<List<Decl>> {{ Pure([Decl(AsFunction, \"no good\", [], t, t)]) }}
         generate badly_named(Tm);"
    );
    let why = message(elaborator().elab_source(&src).expect_err("a bad name"));
    assert!(why.contains("`no good` is not a declaration's name"), "{why}");
}

/// Regression for `sint.hthr` / `rat.hthr`: a `record` whose field uses an
/// imported type-valued `fn` (like `BitVec(n)`) probes `lookup_inductive`,
/// which returns `NotFound` for a `Global`. Speculative kind-restricted misses
/// must not prematurely fire later `generate` items that depend on the record.
#[test]
fn record_referencing_type_fn_does_not_prematurely_fire_generate() {
    let mut elab = elaborator();
    elab.elab_module_source(
        "tyfn",
        "import nat;\nfn Holder(n: Nat) → Type { Nat }\n",
    )
    .expect("tyfn");
    let consumer = format!(
        "{PRELUDE}import tyfn;
         record Wrap(n: Nat) {{ val: Holder(n) }}
         fn Wrap::Pred({{n: Nat}}, a: Wrap(n), b: Wrap(n)) → Type {{ a.val = b.val }}
         fn noop(p: Expr) → Tac<List<Decl>> {{ Pure([]) }}
         generate noop(Wrap::Pred);"
    );
    elab.elab_module_source("consumer", &consumer)
        .unwrap_or_else(|err| panic!("consumer failed: {err}"));
}

/// Regression for `issues/demand-premature-generate-on-owned-poly.md`:
/// speculative fallbacks that hit `name_miss` and recover — such as
/// `elab_condition` probing `decide_bit<b>()` on a local `Bool` variable `b`
/// in `if b { … } else { … }`, or `type_subject` probing `elab_infer` on
/// builtin `Nat` in `Nat.dval` — must not prematurely fire later `generate`
/// items in the same module.
#[test]
fn speculative_if_bool_and_type_subject_do_not_prematurely_fire_generate() {
    let mut elab = elaborator();
    let src = format!(
        r#"{PRELUDE}
class MyDflt<A> {{ dval: A }}
instance MyDflt<Nat> {{ dval := 0 }}

fn mk_prog(name: String) → Tac<List<Decl>> {{
    if name == "conc_f" {{
        pure([source_decl(name ++ "::program", "fn " ++ name ++ "::program() → Nat {{ 0 }}\n")])
    }} else {{
        pure([])
    }}
}}

theorem bool_if_in_stmt(a: Nat, b: Bool): (if b {{ 0 }} else {{ a }}) = (if b {{ 0 }} else {{ a }}) {{
    refl
}}

fn use_nat_dflt() → Nat {{ Nat.dval }}

mk_prog fn poly_tpl<T: MyDflt>(x: T) → T {{ x }}

mk_prog fn conc_f(x: Nat) → Nat {{ poly_tpl(use_nat_dflt() + x) }}

fn noop_gen(_x: Nat) → Tac<List<Decl>> {{ pure([]) }}

generate noop_gen(conc_f::program());
"#
    );
    elab.elab_module_source("spec_gen", &src)
        .unwrap_or_else(|err| panic!("speculative name_miss fired generate prematurely: {err}"));
}

/// Forward references to both (1) a prefixed companion `conc::program` whose
/// owner is not yet in `self.names` (`NameRes::NoSuchQualifier`), and (2) a
/// declaration synthesized by a later `generate` in the same module, must
/// resolve on demand.
#[test]
fn forward_reference_to_prefixed_companion_and_later_generate() {
    let mut elab = elaborator();
    let src = format!(
        r#"{PRELUDE}
fn mk_prog(name: String) → Tac<List<Decl>> {{
    pure([source_decl(name ++ "::program", "fn " ++ name ++ "::program() → Nat {{ 7 }}\n")])
}}

theorem use_prog_before_decl(): conc::program() = 7 {{ refl }}

mk_prog fn conc(x: Nat) → Nat {{ x }}

inductive Box {{ Mk(n: Nat) }}

theorem use_gen_before_generate(n: Nat): Box::Mk(n + 0) = Box::Mk(n) {{
    Box::cong_Mk(refl)
}}

generate congruences(Box);
"#
    );
    elab.elab_module_source("fwd_gen", &src)
        .unwrap_or_else(|err| panic!("forward prefixed/generated lookup failed: {err}"));
}
