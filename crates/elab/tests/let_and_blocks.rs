//! `let` annotations and block expressions (`docs/language/let-and-blocks-design.md`).
//!
//! Two decisions share this suite because they share their clients: §3 makes
//! `let x: T = e;` writable at every `T` by reading the annotation with the
//! comparison rung suppressed, and §4 makes `{ stmt* expr }` an expression in
//! prefix position. Neither adds a kernel form — a `let` is an *alias*, not a
//! binder (`statements.rs`) — so the suite's job is that the terms are
//! the ones the same program without the block already emits.
//!
//! Per `docs/testing-generated-terms.md`, §4 is an elaboration change that
//! emits terms and gets all four axes: a literal scrutinee that must
//! **compute**, a neutral one where nothing reduces, an **open** element type
//! (a declaration's type parameter), a *checking* position under a dependent
//! motive, and negative controls. §3 is grammar and gets its shape assertions
//! in `crates/syntax/src/parser.rs`'s own suite; what is here is what only the
//! elaborator can see.

use heather_elab::{ElabError, Elaborator};
use heather_kernel::conv::conv_term;
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{GlobalBinding, GlobalCtx, LocalCtx, Term, Type};

const ADD: &str =
    "fn add(a: Nat, b: Nat) -> Nat { match b { Zero => a, Succ(k) => Succ(add(a, k)) } }\n";

fn elab(src: &str) -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
    e
}

/// The type and body of the *last* committed binding.
fn last_body(e: &Elaborator) -> (Term, Type, Level) {
    match e.psi().bindings.last().expect("a binding") {
        GlobalBinding::Tm { ty, level, body: Some(b), .. } => {
            ((**b).clone(), (**ty).clone(), level.clone())
        }
        other => panic!("expected a bodied Tm binding, found {other:?}"),
    }
}

/// The Ψ a binding's body is scoped over: every binding *before* it. A body
/// mentions only older globals, and with de Bruijn global indices the newest
/// binding is index 0 — so reading the last binding's body against the full
/// Ψ shifts every global by one (its own `add` resolves to itself). The
/// stored-annotation application rule never consulted Ψ for a head's type and
/// let that pass; the typed rule reads the head's declared type and does not.
fn owning_psi(e: &Elaborator) -> GlobalCtx {
    let len = e.psi().bindings.len();
    e.psi().prefix(len.checked_sub(1).expect("a binding"))
}

fn ok(src: &str) {
    let mut e = Elaborator::with_prelude().expect("prelude");
    if let Err(err) = e.elab_source(src) {
        panic!("expected success, got: {}", err.render(src));
    }
}

fn bad(src: &str) -> String {
    let mut e = Elaborator::with_prelude().expect("prelude");
    match e.elab_source(src) {
        Ok(()) => panic!("expected a rejection, but it elaborated:\n{src}"),
        Err(ElabError::Elab { msg, .. }) => msg,
        Err(ElabError::Parse(p)) => p.msg,
        Err(other) => format!("{other}"),
    }
}

// -- §3: the annotation position -------------------------------------------

/// §8 item 1: every `T` that used to fall through `ty_atom` into `expr()`'s
/// comparison rung. The gap was never about equations
/// (`docs/language/let-and-blocks-design.md` §1.1(1)) — a bare declared type name and
/// a function type were just as unwritable.
#[test]
fn an_annotated_let_takes_any_type() {
    ok("fn f() -> Nat { let n: Nat = 3; n }");
    ok("record P { a: Nat }
        fn f(p: P) -> Nat { let q: P = p; q.a }");
    ok("inductive Opt<A> { None, Some(A) }
        fn f(o: Opt<Nat>) -> Nat { let x: Opt<Nat> = o; 0 }");
    ok("fn f() -> Nat { let g: Nat -> Nat = fun x => x; g(3) }");
    ok("fn f() -> Nat { let x: (Nat) = 3; x }");
    ok("fn f(n: Nat, xs: [Nat; Succ(n)]) -> Nat { let i: Fin(Succ(n)) = FZ; xs[i] }");
}

/// §8 item 2: the annotations that already worked are byte-identical, because
/// each is an early return from `ty_atom` and never sees the flag.
#[test]
fn the_annotations_that_worked_still_work() {
    ok("fn f() -> Nat { let t: Type<0> = Nat; 0 }");
    ok("fn f() -> Nat { let r: [Nat; 3] = [1, 2, 3]; 0 }");
    ok("inductive Opt<A> { None, Some(A) }
        fn f(o: Opt<Nat>) -> Nat { let x: Opt<Nat> = o; 0 }");
}

/// §8 item 3: an equality annotation is *parenthesised* now, and so is a
/// `<=` one — the shape `docs/language/comparison-operators.md:100` only ever had as
/// prose.
#[test]
fn a_comparison_annotation_is_parenthesised() {
    ok("theorem t(n: Nat): n = n { let p: (n = n) = refl; p }");
    ok("record Le(a: Nat, b: Nat) { w: Nat }
        theorem t(n: Nat, m: Nat, pf: Le(n, m)): Le(n, m) { let h: (n <= m) = pf; h }");
}

/// §8 item 4(a): the negative control, and the hint that makes the migration
/// survivable. `let p: a = b = pf;` now parses as annotation `a` — a *term* —
/// and the elaborator says so and names the spelling that works.
#[test]
fn an_unparenthesised_equality_annotation_is_diagnosed() {
    let m = bad("theorem t(a: Nat, b: Nat, pf: a = b): a = b { let p: a = b = pf; p }");
    assert!(m.contains("is a term, not a type"), "{m}");
    assert!(m.contains("parenthesise it"), "{m}");
}

/// §8 item 4(b): `no_eq` is scoped to the *annotation*, so a `let`'s value may
/// still be an equation. This is the `surface-universe` counterexample that
/// killed the last-`=`-scan option, and it is a control on the scoping.
#[test]
fn a_let_value_may_still_be_an_equation() {
    ok("fn f(a: Nat, b: Nat) -> Nat { let x: Type<0> = a = b; 0 }");
}

#[test]
fn a_type_valued_alias_can_be_used_as_a_type() {
    ok("theorem t<A>(x: A): x = x {
        let result = x = x;
        let proof: result = refl;
        match 0 as λ n => result { Zero => proof, Succ(k) => proof }
    }");
    ok("record Box<A> { value: A }
    fn f<A>(x: A) -> Box<A> {
        let A: Type = Nat;
        let p: Box<A> = Box(x);
        p
    }");
    ok("record Payload { n: Nat }
    record Wrap { payload: Payload }
    fn f(x: Payload) -> Wrap {
        let Payload: Type = Nat;
        Wrap(x)
    }");
    ok("fn f() -> Nat {
        let T: Type = Nat;
        let id: (T: Type) -> T -> T = λ (T: Type) (x: T) => x;
        id(Nat, 3)
    }");
    let msg = bad("fn f() -> Nat { let T = 0; let n: T = 0; n }");
    assert!(msg.contains("not a type"), "{msg}");
    let msg = bad("fn f() -> Nat { let T: Type = Nat; let n: T<Nat> = 0; n }");
    assert!(msg.contains("takes no type arguments"), "{msg}");
}

/// §8 item 4(c): the parenthesis escape hatch `no_eq`'s doc comment promised.
/// Until this round `a = (b = c)` was a parse error, which made the `CHAIN`
/// diagnostic's own advice false (`docs/language/let-and-blocks-design.md` §1.1(3)).
#[test]
fn a_parenthesis_is_a_real_escape_hatch() {
    ok("fn f(b: Nat, c: Nat) -> Type<1> { let x: Type<1> = (b = c) = (b = c); x }");
}

// -- §4: the block expression ----------------------------------------------

/// §8 item 5, axis 1 (literal) and axis 3's other half (computing): the
/// motivating shape from `issues/match-arm-blocks.md`, at a **literal**
/// scrutinee, asserted to *compute* rather than merely to type. A `theorem`
/// whose proof is `refl` is the assertion — the two sides must converge.
#[test]
fn a_block_in_an_arm_at_a_literal_scrutinee_computes() {
    ok(&format!(
        "{ADD}
         fn f(n: Nat) -> Nat {{
             match n {{
                 Zero => 0,
                 Succ(k) => {{ let y = add(k, k); add(y, 1) }},
             }}
         }}
         theorem f_computes(): f(3) = 5 {{ refl }}"
    ));
}

/// §8 item 6, axis 1 (neutral): the same block at a scrutinee that never
/// reduces, inside an enclosing `match` arm. Nothing computes here, so the
/// alias has to survive as a term and the emitted `elim_Nat` has to type.
#[test]
fn a_block_in_an_arm_at_a_neutral_scrutinee_types() {
    ok(&format!(
        "{ADD}
         fn f(n: Nat, m: Nat) -> Nat {{
             match n {{
                 Zero => match m {{ Zero => 0, Succ(p) => {{ let y = add(p, p); y }} }},
                 Succ(k) => {{ let y = add(k, m); add(y, k) }},
             }}
         }}"
    ));
}

/// §8 item 7, axis 3: a block in an arm under an **explicit dependent
/// motive**, in a *checking* position — a `theorem`, where the block's value
/// must convert with the goal rather than be reduced away. The block carries
/// an **annotated** `let`, so §3 and §4 are exercised together, and the
/// annotation is at the arm's own equation.
#[test]
fn a_block_checks_under_a_dependent_motive() {
    ok(&format!(
        "{ADD}
         theorem add_zero(n: Nat): add(n, 0) = n {{ refl }}
         theorem t(n: Nat): add(n, 0) = n {{
             match n as \u{3bb} z => add(z, 0) = z {{
                 Zero => {{ let p: (add(0, 0) = 0) = refl; p }},
                 Succ(k) => {{ let p: (add(Succ(k), 0) = Succ(k)) = refl; p }},
             }}
         }}"
    ));
}

/// §8 item 8, axis 2: an **open** element type. The block's `let` binds at
/// `[A; n]` for a declaration type parameter `A` and an ambient length, so
/// nothing about the binding is closed and a de Bruijn shift error in the
/// alias cannot be the identity.
#[test]
fn a_block_binds_at_an_open_type() {
    ok("fn head_or<A>(z: A, n: Nat, xs: [A; Succ(n)]) -> A {
            { let ys: [A; Succ(n)] = xs; ys[FZ] }
        }");
    ok("fn pick<A>(n: Nat, k: Nat, xs: [[A; Succ(n)]; 2]) -> [A; Succ(n)] {
            match k {
                Zero => { let row: [A; Succ(n)] = xs[FZ]; row },
                Succ(p) => { let row: [A; Succ(n)] = xs[FS(FZ)]; row },
            }
        }");
}

/// §8 item 9: the form is **general**, not arm-local — which is the whole
/// argument for it over an arm-local block. A call argument, a `let` value, a
/// lambda body, a vector element, and a `match` scrutinee.
#[test]
fn a_block_is_an_expression_everywhere() {
    ok(&format!(
        "{ADD}
         fn arg(n: Nat) -> Nat {{ add({{ let y = n; y }}, 1) }}
         fn value(n: Nat) -> Nat {{ let m = {{ let y = n; add(y, y) }}; m }}
         fn lam(n: Nat) -> Nat {{ (\u{3bb} (x: Nat) => {{ let y = x; add(y, 1) }})(n) }}
         fn elem(n: Nat) -> [Nat; 2] {{ [{{ let y = n; y }}, 0] }}
         fn scrut(n: Nat) -> Nat {{ match {{ let y = n; y }} {{ Zero => 0, Succ(k) => k }} }}
         theorem arg_computes(): arg(2) = 3 {{ refl }}"
    ));
}

/// §8 item 10, the equivalence control: the same program with and without the
/// block elaborates to **convertible** terms at `Layer::Prog`, plus the
/// vacuity guard `in_language_fold.rs:103-141` established. Without the guard
/// a block that had silently elaborated to the *same* term would make the
/// conversion trivially true and the test would prove nothing — here the guard
/// asserts the opposite: a `let` is an alias, so hoisting it out of the arm
/// must give the **same** term, and that identity is itself the claim.
#[test]
fn a_block_is_the_program_without_it() {
    let with_block = format!(
        "{ADD}fn probe(n: Nat) -> Nat {{ {{ let y = add(n, n); add(y, 1) }} }}"
    );
    let without = format!(
        "{ADD}fn probe(n: Nat) -> Nat {{ let y = add(n, n); add(y, 1) }}"
    );
    let with_block = elab(&with_block);
    let (a, aty, alvl) = last_body(&with_block);
    let (b, ..) = last_body(&elab(&without));
    // A `let` is an alias, not a binder, so the *identical* term is the
    // expected outcome and inequality would mean the block minted something.
    assert!(a == b, "a block emitted a different term than the hoisted `let`");
    let empty = LocalCtx::nil();
    conv_term(&owning_psi(&with_block), &empty, Layer::Prog,
              &a, &b, &aty, &alvl, 1_000_000)
        .expect("the two spellings must be convertible");
}

/// §8 item 11, the negative controls. Each has its own message, because each
/// is a different decision (§4.3, §4.5, §4.4, §7.2).
#[test]
fn the_block_rejections_carry_their_messages() {
    // (a) `on` inside a block expression: a nested goal scope, which the
    // declaration-scoped goal machinery cannot serve.
    let m = bad("theorem t(n: Nat): n = n { { ?g on ?g := refl; } }");
    assert!(m.contains("cannot discharge goals"), "{m}");
    assert!(m.contains("nested-goal-discharge"), "{m}");
    // (b) a `let` *after* the result: `block_body`'s all-`let`s-first shape.
    let m = bad("fn f(n: Nat) -> Nat { { n let y = n; } }");
    assert!(!m.is_empty(), "{m}");
    // (c) `let code x` inside a block expression in a non-meta declaration:
    // the existing meta-layer message, now reachable from a second site.
    let m = bad("fn f(n: Nat) -> Nat { { let code x = n; n } }");
    assert!(m.contains("meta-layer syntax"), "{m}");
    // (d) a block as a `code { … }` payload's top level (§7.2).
    let m = bad("meta fn q(g: Ctx) -> Code(g |- Nat) { code { { let y = 1; y } } }");
    assert!(m.contains("one expression, not a block"), "{m}");
    assert!(m.contains("let-inside-quotation"), "{m}");
    // (e) an empty block is no longer resultless: since
    // issues/auto-refl-empty-block.md its result is one speculative `refl`,
    // and at a goal `refl` cannot shape — a *value* — the speculation fails
    // and the goal is listed. So this stays a rejection, with a different
    // message: the open goal rather than a parse error.
    let m = bad("fn f(n: Nat) -> Nat { { } }");
    assert!(m.contains("unsolved goals"), "{m}");
    // …and a block with statements and no result still is resultless: `{}` is
    // the whole trigger.
    let m = bad("fn f(n: Nat) -> Nat { { let y = n; } }");
    assert!(m.contains("expected an expression"), "{m}");
}

/// §8 item 12, `count_holes`: a hole inside an arm-level block, discharged by
/// the *declaration's* trailing `on` — the capture §4.3 says is not lost by
/// refusing a block-level `on`. Plus a second hole in a **nested** block, so a
/// shallow walk (one that visited a block's result but not its statements, or
/// did not recurse) is caught too. Without the `count_holes` arm this is
/// `internal: more goals than the pre-count reserved`.
#[test]
fn a_hole_inside_a_block_is_counted() {
    ok(&format!(
        "{ADD}
         theorem add_zero(n: Nat): add(n, 0) = n {{ refl }}
         theorem t(n: Nat): add(n, 0) = n {{
             match n as \u{3bb} z => add(z, 0) = z {{
                 Zero => {{ let p: (add(0, 0) = 0) = ?zero; p }},
                 Succ(k) => {{ let q = {{ let r: (add(Succ(k), 0) = Succ(k)) = ?succ; r }}; q }},
             }}
             on ?zero := refl;
             on ?succ := refl;
         }}"
    ));
}

/// §8 item 13, `scan_splices`: the walk arm is written to `err`, so what is
/// pinned is the **rejection** — a `$x` inside a block inside a payload is
/// declined rather than silently not hoisted. Reached through a block nested
/// deeper than the payload's top level, which the parser rejects on its own.
#[test]
fn a_block_inside_a_quote_payload_is_declined() {
    let m = bad(
        "meta fn q(g: Ctx, c: Code(g |- Nat)) -> Code(g |- Nat) {
             let code x = c;
             code { add({ let y = 1; y }, $x) }
         }",
    );
    assert!(m.contains("not in this slice"), "{m}");
    assert!(m.contains("let-inside-quotation"), "{m}");
}

// -- §5: the binder traps ---------------------------------------------------

/// §8 item 15, **rule 2**: `refl` is nullary, so only the elaborator can buy
/// its name back, and it does with the guard `Fin`/`absurd`/`inj` already use.
/// This was one of the two *silent* traps (§5.1): `let refl = n; refl`
/// elaborated the **use** as `ExprKind::Refl` and died at "`refl` needs an `=`
/// expected type", a message about a form the user never wrote.
#[test]
fn a_bound_refl_is_the_binding() {
    ok("fn f(n: Nat) -> Nat { let refl = n; refl }");
    // A parameter and a declaration shadow it too — `shadowed` sees all four
    // kinds of binding.
    ok("fn f(refl: Nat) -> Nat { refl }");
    ok("fn refl(n: Nat) -> Nat { n }
        fn g(n: Nat) -> Nat { refl(n) }");
    // …and an *unshadowed* `refl` is still the form, in a checking position.
    ok("theorem t(n: Nat): n = n { refl }");
    // Both at once: the binding wins where it exists, and the form is
    // unreachable there — which is the documented cost, not a bug.
    let m = bad("theorem t(n: Nat): n = n { let refl = n; refl }");
    assert!(!m.is_empty(), "a shadowed `refl` cannot also be the form");
}

/// §8 item 14 at the elaborator: rule 1's `j` in the shape that reported the
/// bug — a `Fin` predecessor binder used as an ordinary argument.
#[test]
fn a_bound_j_is_an_ordinary_name() {
    ok("fn f(i: Fin(2)) -> Nat { match i { FZ => 0, FS(j) => 1 } }");
    // The reported shape: a *use* of the binder as an argument, which is
    // where the old message named an eliminator the user never wrote.
    ok("fn f(n: Nat, xs: [Nat; Succ(n)], i: Fin(Succ(Succ(n)))) -> Nat {
            match i { FZ => 0, FS(j) => xs[j] }
        }");
}

// -- §6: every written value reaches the kernel ------------------------------

/// A record whose one field the elaborator never decides: the `refl` in
/// `P(2, refl)` is checked by the kernel's gate alone, so whether the gate
/// sees it is exactly what a mistake in `P(2, refl)` exposes.
const P: &str = "record P { a: Nat, h: a = 3 }\n";

/// The reported shape (spotted on PR #102): a `let` is an alias, its value
/// reaches the kernel only where a use splices it, so an *unused* value was
/// never checked at all and `let p = P(2, refl); 0` elaborated. Every form a
/// written value takes — plain, `_`, record destructuring, annotated, behind
/// another alias, in an arm, under a λ, before a `have`, in a block in
/// argument position — is refused, each with its well-typed control.
#[test]
fn an_unused_let_value_still_faces_the_kernel() {
    for (wrong, right) in [
        ("fn f() -> Nat { let p = P(2, refl); 0 }", "fn f() -> Nat { let p = P(3, refl); 0 }"),
        ("fn f() -> Nat { let _ = P(2, refl); 0 }", "fn f() -> Nat { let _ = P(3, refl); 0 }"),
        ("fn f() -> Nat { let { a, h } = P(2, refl); 0 }", "fn f() -> Nat { let { a, h } = P(3, refl); 0 }"),
        ("fn f() -> Nat { let p: P = P(2, refl); 0 }", "fn f() -> Nat { let p: P = P(3, refl); 0 }"),
        ("fn f() -> Nat { let p = P(2, refl); let q = p; 0 }", "fn f() -> Nat { let p = P(3, refl); let q = p; 0 }"),
        (
            "fn f(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => { let p = P(2, refl); k } } }",
            "fn f(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => { let p = P(3, refl); k } } }",
        ),
        ("fn f() -> Nat -> Nat { λ y => { let p = P(2, refl); y } }", "fn f() -> Nat -> Nat { λ y => { let p = P(3, refl); y } }"),
        ("fn f() -> Nat { let g = λ (y: Nat) => P(2, refl); 0 }", "fn f() -> Nat { let g = λ (y: Nat) => P(3, refl); 0 }"),
        (
            "theorem f(): 0 = 0 { let p = P(2, refl); have q: Nat = 1; refl }",
            "theorem f(): 0 = 0 { let p = P(3, refl); have q: Nat = 1; refl }",
        ),
        (
            "fn takes(n: Nat) -> Nat { n }\nfn f() -> Nat { takes({ let p = P(2, refl); 0 }) }",
            "fn takes(n: Nat) -> Nat { n }\nfn f() -> Nat { takes({ let p = P(3, refl); 0 }) }",
        ),
    ] {
        let m = bad(&format!("{P}{wrong}"));
        assert!(m.contains("NotConvertible") && m.contains("`2` and `3`"), "{wrong}: {m}");
        ok(&format!("{P}{right}"));
    }
}

/// The value-parameter shape PR #102 found it with, a neutral scrutinee, and
/// an open element type: the refusal is the kernel's at each.
#[test]
fn an_unused_let_value_is_checked_at_every_axis() {
    let m = bad("fn dbl(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(Succ(dbl(k))) } }
        inductive Two(m: Nat) { A(n: Nat, h: dbl(n) = m), C }
        fn f() -> Nat { let x: Two(5) = A(2, refl); 0 }");
    assert!(m.contains("NotConvertible"), "{m}");
    let m = bad(&format!("{P}fn f(n: Nat) -> Nat {{ let p = P(n, refl); n }}"));
    assert!(m.contains("NotConvertible"), "{m}");
    let boxed = "record Same<A> { v: A, w: A, h: v = w }\n";
    let m = bad(&format!("{boxed}fn f<A>(a: A, b: A) -> A {{ let x = Same(a, b, refl); a }}"));
    assert!(m.contains("NotConvertible"), "{m}");
    ok(&format!("{boxed}fn f<A>(a: A) -> A {{ let x = Same(a, a, refl); a }}"));
}

/// How the value reaches the kernel: an unused value is discarded around the
/// block as `(λ _: T. λ b: B. b)(v)(body)`, which changes no meaning — the function
/// still computes, at a literal and at a neutral argument — while a used
/// `let` keeps the term it always had, the value inlined at the use and no
/// redex added.
#[test]
fn a_discarded_value_changes_no_term_a_use_reaches() {
    ok(&format!("{P}fn f() -> Nat {{ let p = P(3, refl); 0 }}
        theorem t(): f() = 0 {{ refl }}
        fn g(n: Nat) -> Nat {{ let p = P(3, refl); n }}
        theorem u(n: Nat): g(n) = n {{ refl }}"));
    let (used, ..) = last_body(&elab("fn f() -> Nat { let x = 1; let y = x; y }"));
    let (plain, ..) = last_body(&elab("fn f() -> Nat { 1 }"));
    assert!(used == plain, "a used `let` must not add a redex");
    let (unused, ..) = last_body(&elab("fn f() -> Nat { let x = 1; 0 }"));
    let (zero, ..) = last_body(&elab("fn f() -> Nat { 0 }"));
    assert!(
        matches!(&unused, Term::App { fun, arg, .. }
            if **arg == zero
                && matches!(&**fun, Term::App { fun, arg, .. }
                    if **arg == plain && matches!(**fun, Term::Lam { .. }))),
        "an unused value is discarded around the body, which stays unshifted"
    );
}

/// A `meta fn`'s `let`s are aliases too, and its gate is at the meta layer.
#[test]
fn an_unused_meta_let_value_still_faces_the_kernel() {
    let m = bad(&format!("{P}meta fn q(g: Ctx) -> Code(g |- Nat) {{ let p = P(2, refl); code {{ 0 }} }}"));
    assert!(m.contains("NotConvertible"), "{m}");
    ok(&format!("{P}meta fn q(g: Ctx) -> Code(g |- Nat) {{ let p = P(3, refl); code {{ 0 }} }}"));
}

/// A gate that admits everything, so a test's counters see elaboration
/// alone. Test-only: the claim below is about the term the elaborator
/// builds; the kernel's own walk of it is the next test's.
struct AdmitAll;

impl heather_elab::gate::KernelGate for AdmitAll {
    fn admits(&self, _psi: &GlobalCtx, _item: &heather_elab::gate::GateItem<'_>) -> bool {
        true
    }
    fn accepted(
        &self,
        _psi: &GlobalCtx,
        _item: &heather_elab::gate::GateItem<'_>,
        _unsealed: &[usize],
        _glued: &[usize],
    ) {}
}

/// A chain of `k` lets, each using the previous twice, is a shared value of
/// `k` links (`issues/proof-let-substitution-cost.md`'s `fan`), and it stays
/// one under binders (`issues/subst-shared-node-memo.md`). Two shapes: the
/// whole chain used once under a `λ` (one shift of a shared value, which the
/// kernel's per-call memo keeps shared), and a binder between every link
/// (a shift per use, which each alias's per-depth cache makes one shift per
/// depth, so a later link holds one copy of the last and not two). Both are counted on the exact `local_subst_nodes` counter, for
/// the elaboration and for shifting the finished body once more; a tree
/// would be 2^k on either, and `subst_memo_hits` says the memo saw the
/// sharing at all.
#[test]
fn a_shared_let_chain_stays_shared_under_binders() {
    use heather_kernel::stats as kstats;
    fn under(k: usize) -> String {
        let mut body = String::from("    let s0 = mix(a, a);\n");
        for i in 1..=k {
            body.push_str(&format!("    let s{i} = mix(s{j}, s{j});\n", j = i - 1));
        }
        format!(
            "fn mix(x, y: Nat) -> Nat {{ x }}\n\
             fn chain(a: Nat) -> Nat → Nat {{\n{body}    λ (y: Nat) => mix(s{k}, y)\n}}\n"
        )
    }
    fn interleaved(k: usize) -> String {
        let mut body = String::from("    let s0 = mix(a, a);\n");
        for i in 1..=k {
            body.push_str(&format!("    λ (y{i}: Nat) => {{\n    let s{i} = mix(s{j}, s{j});\n", j = i - 1));
        }
        body.push_str(&format!("    s{k}\n"));
        body.push_str(&"    }\n".repeat(k));
        let ty = vec!["Nat"; k + 1].join(" → ");
        format!("fn mix(x, y: Nat) -> Nat {{ x }}\nfn chain(a: Nat) -> {ty} {{\n{body}}}\n")
    }
    /// (elaboration's local node visits, one more shift's, its memo hits).
    fn visits(src: &str) -> (u64, u64, u64) {
        let mut e = Elaborator::with_prelude().expect("prelude");
        e.set_gate(std::sync::Arc::new(AdmitAll));
        let before = kstats::snapshot();
        e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
        let elab = kstats::snapshot().since(&before).local_subst_nodes;
        let (body, ..) = last_body(&e);
        let Term::Lam { body: open, .. } = body else { panic!("`chain` is not a λ") };
        let before = kstats::snapshot();
        let _ = open.shift_local(1);
        let shift = kstats::snapshot().since(&before);
        (elab, shift.local_subst_nodes, shift.subst_memo_hits)
    }
    // Doubling k: a linear count doubles, a quadratic one quadruples, and a
    // tree's is 256 times larger. `interleaved`'s elaboration is quadratic:
    // each link shifts the previous link's value, whose size is its depth,
    // and a shift of a shift is a fresh copy (`issues/open-payload-shift-copies.md`).
    for (shape, src, grows) in [("under", under as fn(usize) -> String, 3), ("interleaved", interleaved, 5)] {
        let (e8, s8, hits) = visits(&src(8));
        let (e16, s16, _) = visits(&src(16));
        assert!(hits > 0, "{shape}: the shift met no shared node twice");
        assert!(e16 < grows * e8, "{shape}: elaboration's shifts grew {e8} → {e16} for k = 8 → 16");
        assert!(s16 < 3 * s8, "{shape}: shifting the body grew {s8} → {s16} for k = 8 → 16");
    }
}

/// The gate's half (`issues/kernel-typing-memo-on-node-identity.md`): the
/// kernel judges a shared let value once per scope, not once per path, so
/// the chains above check in gate queries linear in `k` where they were
/// 2^k. Four shapes: the plain chain (`fan`), the chain under one `λ`, a
/// binder between every link, and the transparent shape whose proof `let`
/// needs the chain's value (`refl : sₖ = mix(sₖ₋₁, sₖ₋₁)`). And the
/// issue's `dep`, a proof `let` at every link, none used, which ran out of
/// fuel at k = 16 and was then quadratic in the gate and worse in
/// elaboration: each unused proof was discarded around the rest of the
/// block under a binder of its own, so the body was shifted once per proof
/// and the chain reached the gate at `k` depths
/// (`issues/discarded-let-values-nest-binders.md`). Every discarded value
/// now stays at the block's depth (`docs/language/let-and-blocks-design.md` §11), so
/// `dep` is linear in gate queries and in elaboration's substitution work.
#[test]
fn a_shared_let_chain_is_checked_once_per_link() {
    use heather_kernel::stats as kstats;
    const MIX: &str = "fn mix(x, y: Nat) -> Nat { x }\n";
    fn links(k: usize) -> String {
        let mut body = String::from("    let s0 = mix(a, a);\n");
        for i in 1..=k {
            body.push_str(&format!("    let s{i} = mix(s{j}, s{j});\n", j = i - 1));
        }
        body
    }
    fn fan(k: usize) -> String {
        format!("{MIX}fn chain(a: Nat) -> Nat {{\n{}    s{k}\n}}\n", links(k))
    }
    fn under(k: usize) -> String {
        format!("{MIX}fn chain(a: Nat) -> Nat → Nat {{\n{}    λ (y: Nat) => mix(s{k}, y)\n}}\n", links(k))
    }
    fn interleaved(k: usize) -> String {
        let mut body = String::from("    let s0 = mix(a, a);\n");
        for i in 1..=k {
            body.push_str(&format!("    λ (y{i}: Nat) => {{\n    let s{i} = mix(s{j}, s{j});\n", j = i - 1));
        }
        body.push_str(&format!("    s{k}\n"));
        body.push_str(&"    }\n".repeat(k));
        let ty = vec!["Nat"; k + 1].join(" → ");
        format!("{MIX}fn chain(a: Nat) -> {ty} {{\n{body}}}\n")
    }
    fn transparent(k: usize) -> String {
        format!(
            "{MIX}fn chain(a: Nat) -> Nat {{\n{}    let p: (s{k} = mix(s{j}, s{j})) = refl;\n    s{k}\n}}\n",
            links(k),
            j = k - 1
        )
    }
    fn dep(k: usize) -> String {
        let mut body = String::from("    let s0 = mix(a, a);\n");
        for i in 1..=k {
            body.push_str(&format!(
                "    let s{i} = mix(s{j}, s{j});\n    let p{i}: (s{i} = mix(s{j}, s{j})) = refl;\n",
                j = i - 1
            ));
        }
        format!("{MIX}fn chain(a: Nat) -> Nat {{\n{body}    s{k}\n}}\n")
    }
    /// The gate's conversion queries and memo hits for the whole source.
    fn gate(src: &str) -> (u64, u64) {
        let mut e = Elaborator::with_prelude().expect("prelude");
        let before = kstats::snapshot();
        e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
        let d = kstats::snapshot().since(&before);
        (d.conv_shortcut_hits + d.conv_memo_hits + d.conv_misses, d.typing_memo_hits)
    }
    // Doubling k: a linear count doubles; a tree's is 65,536 times larger.
    for (shape, src) in [
        ("fan", fan as fn(usize) -> String),
        ("under", under),
        ("interleaved", interleaved),
        ("transparent", transparent),
        ("dep", dep),
    ] {
        let (q16, hits) = gate(&src(16));
        let (q32, _) = gate(&src(32));
        assert!(hits >= 16, "{shape}: {hits} memo hits for 16 links");
        assert!(q32 < 3 * q16, "{shape}: gate queries grew {q16} → {q32} for k = 16 → 32");
    }
    /// Elaboration's local substitution node visits, under a gate that
    /// admits everything.
    fn elaboration(src: &str) -> u64 {
        let mut e = Elaborator::with_prelude().expect("prelude");
        e.set_gate(std::sync::Arc::new(AdmitAll));
        let before = kstats::snapshot();
        e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
        kstats::snapshot().since(&before).local_subst_nodes
    }
    let (e16, e32) = (elaboration(&dep(16)), elaboration(&dep(32)));
    assert!(e32 < 3 * e16, "dep: elaboration's shifts grew {e16} → {e32} for k = 16 → 32");
}

/// The comparison's half (`issues/kernel-equality-walks-dags-as-trees.md`):
/// a let chain stated equal to itself and closed by `refl`. The two sides
/// are elaborated separately, so the elaborator's `refl` test and the
/// gate's conversion shortcut each compare two equal DAGs that share no
/// node, and `==` on terms used to walk them as trees (2^k node pairs).
/// It compares each pair of shared nodes once (`syntax_eq.rs`), so the
/// pairs compared for the whole source are linear in `k`.
#[test]
fn two_equal_let_chains_compare_once_per_link() {
    use heather_kernel::stats as kstats;
    fn stmt(k: usize) -> String {
        let mut chain = String::from("{ ");
        for i in 1..=k {
            chain.push_str(&format!("let v{i} = g(g(v{j}, v{j}), 0); ", j = i - 1));
        }
        chain.push_str(&format!("v{k} }}"));
        format!("theorem st(g: Nat → Nat → Nat, v0: Nat):\n    {chain}\n    = {chain}\n{{ refl }}\n")
    }
    fn compared(src: &str) -> (u64, u64) {
        let mut e = Elaborator::with_prelude().expect("prelude");
        let before = kstats::snapshot();
        e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
        let d = kstats::snapshot().since(&before);
        (d.syntax_eq_nodes, d.syntax_eq_memo_hits)
    }
    // Doubling k: a linear count doubles; a tree's is 65,536 times larger.
    let (n16, hits) = compared(&stmt(16));
    let (n32, _) = compared(&stmt(32));
    assert!(hits >= 16, "{hits} memo hits for 16 links");
    assert!(n32 < 3 * n16, "node pairs compared grew {n16} → {n32} for k = 16 → 32");
}
