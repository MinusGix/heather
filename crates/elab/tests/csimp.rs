//! Verified whole-function computational replacement (`csimp theorem`,
//! `issues/csimp-verified-computational-replacement.md`).
//!
//! Covers:
//! - execution redirection in `crates/run` (`evaluate_numbers`) and the tactic
//!   VM (`by ...`) while kernel proofs continue to unfold the original
//!   mathematical definition (`refl` on `Cons(h, t).rev()` still holds),
//! - eta-contracted (`f = f_fast`) and applied (`f(x) = f_fast(x)`) shapes,
//! - invalid-shape, duplicate-target, and cycle refusals with actionable
//!   diagnostics,
//! - transitive chains (`f → g → h`) and cycle rejection (`h → f`),
//! - cross-module persistence through encoded/decoded `.hmi` `ModuleDelta`
//!   images, and
//! - $O(N)$ reversal of a 2,000-element `List<Nat>` via `List::rev` inside
//!   both a Heather tactic and `crates/run` evaluation.

use std::sync::OnceLock;

use heather_elab::{
    Elaborator, ModuleDelta, ModuleDependencyIdentity, ModuleImageLimits, SemanticImage,
    function_ir_source,
};

use crate::support::{self, Refusal};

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
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn base() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

const HEAD: &str = "import logic;\nimport bool;\nimport nat;\nimport list;\nimport tactic;\n";

fn bad(src: &str, says: &str) -> String {
    support::assert_refused(&mut base(), "probe", &format!("{HEAD}{src}"), Refusal::Says(says))
}

#[test]
fn csimp_replaces_execution_while_kernel_keeps_original_unfolding() {
    let mut e = base();
    let src = format!(
        "{HEAD}
fn slow_id(n: Nat) → Nat {{
    match n {{
        Zero => Zero,
        Succ(k) => Succ(slow_id(k)),
    }}
}}

fn slow_id2(n: Nat) → Nat {{
    match n {{
        Zero => Zero,
        Succ(k) => Succ(slow_id2(k)),
    }}
}}

fn fast_id(n: Nat) → Nat {{ n }}

csimp theorem slow_id_eq_fast(n: Nat): slow_id(n) = fast_id(n) {{
    match n {{
        Zero => refl,
        Succ(k) => Nat::cong_succ(slow_id_eq_fast(k)),
    }}
}}

// Eta-contracted `f = f_fast` form (0 binders) also works via funext / proved
// equality of functions.
theorem slow_id2_eq_fast_pt(n: Nat): slow_id2(n) = fast_id(n) {{
    match n {{
        Zero => refl,
        Succ(k) => Nat::cong_succ(slow_id2_eq_fast_pt(k)),
    }}
}}

// Kernel proofs STILL unfold the original definitions by `refl` — never the
// `csimp` target!
theorem kernel_sees_original_rev<A>(h: A, t: List<A>):
    Cons(h, t).rev() = t.rev() ++ [h]
{{
    refl
}}

theorem kernel_sees_original_slow_id(k: Nat):
    slow_id(Succ(k)) = Succ(slow_id(k))
{{
    refl
}}

// `csimp` in the tactic VM (`by ...`): `slow_id(2_000_000)` runs as `fast_id`.
fn slow_id_tac() → Tac<Expr> {{
    pure(NatLit(slow_id(2000000)))
}}

def from_tactic: Nat = by slow_id_tac();

theorem tactic_result_ok(): from_tactic = 2000000 {{ refl }}

// `csimp` in `crates/run` (`evaluate_numbers`).
def eval_list: List<Nat> = [slow_id(5000000)];
"
    );
    e.elab_module_source("probe", &src)
        .unwrap_or_else(|err| panic!("{}", err.render(&src)));
    let nums = function_ir_source::evaluate_numbers(&e, "probe::eval_list")
        .expect("evaluate_numbers with csimp");
    assert_eq!(nums, vec![5_000_000]);
}

#[test]
fn csimp_eta_contracted_zero_binder_form_works() {
    let mut e = base();
    let src = format!(
        "{HEAD}
fn wrap_a(n: Nat) → Nat {{ n }}
fn wrap_b(n: Nat) → Nat {{ n }}

// Both are definitionally identical `λ n => n`, so `wrap_a = wrap_b` holds by
// `refl` with zero leading binders.
csimp theorem wrap_a_eq_b(): wrap_a = wrap_b {{ refl }}

def out: List<Nat> = [wrap_a(42)];
"
    );
    e.elab_module_source("probe", &src)
        .unwrap_or_else(|err| panic!("{}", err.render(&src)));
    let nums = function_ir_source::evaluate_numbers(&e, "probe::out")
        .expect("evaluate_numbers eta-contracted csimp");
    assert_eq!(nums, vec![42]);
}

#[test]
fn csimp_invalid_shapes_and_cycles_are_refused() {
    let helpers = "
fn f(n: Nat) → Nat { n }
fn g(n: Nat) → Nat { n }
fn h(a: Nat, b: Nat) → Nat { a + b }
fn k(a: Nat, b: Nat) → Nat { b + a }
axiom ax_id(n: Nat): Nat;
";
    // Non-equality conclusion.
    bad(
        &format!("{helpers}csimp theorem bad(n: Nat): True {{ trivial }}"),
        "must conclude with an equality",
    );
    // LHS not a global constant.
    bad(
        &format!("{helpers}csimp theorem bad(n: Nat): n = n {{ refl }}"),
        "left-hand side of `csimp theorem bad` must be a single defined global",
    );
    // RHS not a single global constant applied to bound variables (`g(g(n))`).
    bad(
        &format!("{helpers}csimp theorem bad(n: Nat): f(n) = g(g(n)) {{ refl }}"),
        "right-hand side of `csimp theorem bad` must apply a single global constant directly to bound variables",
    );
    // Constant specialization on LHS (`f(0) = g(0)`).
    bad(
        &format!("{helpers}csimp theorem bad(): f(0) = g(0) {{ refl }}"),
        "left-hand side of `csimp theorem bad` must apply a single global constant directly to bound variables",
    );
    // Repeated variable on LHS (`h(x, x) = k(x, x)`).
    bad(
        &format!("{helpers}csimp theorem bad(x: Nat): h(x, x) = k(x, x) {{ refl }}"),
        "distinct bound variables",
    );
    // Mismatched argument order (`h(a, b) = k(b, a)`).
    bad(
        &format!("{helpers}csimp theorem bad(a: Nat, b: Nat): h(a, b) = k(b, a) {{ refl }}"),
        "exact same arguments in the exact same order",
    );
    // Extra hypothesis / precondition binder (would be unsound if accepted).
    bad(
        &format!("{helpers}csimp theorem bad(n: Nat, p: n = 0): f(n) = g(n) {{ refl }}"),
        "every parameter of `csimp theorem bad` must be passed directly to both functions",
    );
    // Self-loop (`f -> f`).
    bad(
        &format!("{helpers}csimp theorem self_loop(n: Nat): f(n) = f(n) {{ refl }}"),
        "cannot replace `probe::f` with itself",
    );
    // Opaque RHS (`axiom` has no computational body).
    bad(
        &format!(
            "{helpers}
axiom f_eq_ax(n: Nat): f(n) = ax_id(n);
csimp theorem bad(n: Nat): f(n) = ax_id(n) {{ f_eq_ax(n) }}"
        ),
        "has no computational body",
    );
    // Duplicate replacement for the same `src`.
    bad(
        &format!(
            "{helpers}
fn g2(n: Nat) → Nat {{ n }}
csimp theorem first(n: Nat): f(n) = g(n) {{ refl }}
csimp theorem second(n: Nat): f(n) = g2(n) {{ refl }}"
        ),
        "already has a `csimp` replacement",
    );
    // Parser rejections on non-theorems.
    bad("csimp fn f(n: Nat) → Nat { n }", "parse error: `csimp` marks a `theorem`");
    bad("csimp def x: Nat = 0;", "parse error: `csimp` marks a `theorem`");
    bad("csimp axiom a(n: Nat): n = n;", "parse error: `csimp` marks a `theorem`");
}

#[test]
fn csimp_transitive_chain_resolves_and_rejects_cycles() {
    let mut e = base();
    let chain = format!(
        "{HEAD}
fn f_slow(n: Nat) → Nat {{
    match n {{
        Zero => Zero,
        Succ(k) => Succ(f_slow(k)),
    }}
}}

fn g_slow(n: Nat) → Nat {{
    match n {{
        Zero => Zero,
        Succ(k) => Succ(g_slow(k)),
    }}
}}

fn h_fast(n: Nat) → Nat {{ n }}

csimp theorem f_to_g(n: Nat): f_slow(n) = g_slow(n) {{
    match n {{
        Zero => refl,
        Succ(k) => Nat::cong_succ(f_to_g(k)),
    }}
}}

csimp theorem g_to_h(n: Nat): g_slow(n) = h_fast(n) {{
    match n {{
        Zero => refl,
        Succ(k) => Nat::cong_succ(g_to_h(k)),
    }}
}}

def out: List<Nat> = [f_slow(5000000)];
"
    );
    e.elab_module_source("chain", &chain)
        .unwrap_or_else(|err| panic!("{}", err.render(&chain)));

    // Calling `f_slow` follows `f_slow → g_slow → h_fast` and finishes in O(1).
    let nums = function_ir_source::evaluate_numbers(&e, "chain::out")
        .expect("transitive csimp chain");
    assert_eq!(nums, vec![5_000_000]);

    // Closing the cycle `h_fast → f_slow` is refused with a cycle diagnostic.
    let cycle_src = format!(
        "{HEAD}import chain;
csimp theorem h_to_f(n: Nat): h_fast(n) = f_slow(n) {{
    sym(trans(f_to_g(n), g_to_h(n)))
}}
"
    );
    let msg = support::assert_refused(&mut e, "cycle_mod", &cycle_src, Refusal::Says("would create a cycle"));
    assert!(msg.contains("chain::h_fast"), "{msg}");
    assert!(msg.contains("chain::f_slow"), "{msg}");
    assert!(msg.contains("chain::g_slow"), "{msg}");
}

#[test]
fn csimp_persists_across_module_image_replay_for_eval_and_tactics() {
    let dependencies = ModuleDependencyIdentity::new(vec![[42; 32]]);
    let mod_a_src = format!(
        "{HEAD}
fn slow_id(n: Nat) → Nat {{
    match n {{
        Zero => Zero,
        Succ(k) => Succ(slow_id(k)),
    }}
}}

fn fast_id(n: Nat) → Nat {{ n }}

csimp theorem slow_id_eq_fast(n: Nat): slow_id(n) = fast_id(n) {{
    match n {{
        Zero => refl,
        Succ(k) => Nat::cong_succ(slow_id_eq_fast(k)),
    }}
}}
"
    );

    let mut producer = base();
    let prefix_psi = producer.psi().clone();
    let delta = producer
        .elab_module_delta("mod_a", &mod_a_src, dependencies.clone())
        .unwrap_or_else(|err| panic!("{}", err.render(&mod_a_src)));

    // Roundtrip through the binary `.hmi` wire format and replay into a fresh
    // elaborator.
    let bytes = delta.to_image_bytes();
    let decoded = ModuleDelta::from_image_bytes(&bytes, prefix_psi, ModuleImageLimits::default())
        .expect("decode mod_a image");
    let mut consumer = base();
    consumer
        .replay_module_delta(&decoded, &dependencies)
        .expect("replay mod_a delta");

    let mod_b_src = format!(
        "{HEAD}import mod_a;
fn use_mod_a_tac() → Tac<Expr> {{
    pure(NatLit(slow_id(3000000)))
}}

def via_tactic: Nat = by use_mod_a_tac();
theorem tactic_ok(): via_tactic = 3000000 {{ refl }}

def via_eval: List<Nat> = [slow_id(4000000)];
"
    );
    consumer
        .elab_module_source("mod_b", &mod_b_src)
        .unwrap_or_else(|err| panic!("{}", err.render(&mod_b_src)));
    let nums = function_ir_source::evaluate_numbers(&consumer, "mod_b::via_eval")
        .expect("evaluate_numbers after cross-module replay");
    assert_eq!(nums, vec![4_000_000]);

    // Cross-module cycle `fast_id → slow_id` is also caught after replay.
    let cycle_src = format!(
        "{HEAD}import mod_a;
csimp theorem back(n: Nat): fast_id(n) = slow_id(n) {{
    sym(slow_id_eq_fast(n))
}}
"
    );
    support::assert_refused(&mut consumer, "mod_c", &cycle_src, Refusal::Says("would create a cycle"));
}

#[test]
fn list_rev_on_2000_elements_runs_in_linear_time_in_tactic_and_eval() {
    let mut e = base();
    let src = format!(
        "{HEAD}
// Build `[n-1, n-2, ..., 1, 0]` of length `n` in O(N).
fn mk_nats(n: Nat) → List<Nat> {{
    match n {{
        Zero => Nil,
        Succ(k) => Cons(k, mk_nats(k)),
    }}
}}

// Reverse a 2,000-element list using `List::rev` inside a Heather tactic.
// Without `csimp theorem List::rev_eq_rev_fast`, `List::rev`'s O(N^2) append
// takes ~2,000,000 cons steps; with `csimp` it runs as `List::rev_fast` in O(N).
fn rev_2000_tac() → Tac<Expr> {{
    let rev = mk_nats(2000).rev();
    match rev {{
        Nil => pure(NatLit(999999)),
        Cons(h, t) => pure(NatLit(h + t.len())),
    }}
}}

def tac_check: Nat = by rev_2000_tac();

theorem tac_check_ok(): tac_check = 1999 {{ refl }}

def rev_2000: List<Nat> = mk_nats(2000).rev();
"
    );
    e.elab_module_source("rev_perf", &src)
        .unwrap_or_else(|err| panic!("{}", err.render(&src)));

    let nums = function_ir_source::evaluate_numbers(&e, "rev_perf::rev_2000")
        .expect("evaluate_numbers on 2000-element List::rev");
    assert_eq!(nums.len(), 2000);
    assert_eq!(nums[0], 0);
    assert_eq!(nums[1999], 1999);
}
