use heather_elab_v2_arena::Module;
use heather_syntax_v2 as s;

fn accept(src: &str) -> Module {
    let ast = s::parse_file(src);
    let mut module = Module::default();
    module.extend(&ast).unwrap_or_else(|e| panic!("expected success, got: {e}"));
    module
}

fn refuse(src: &str, expected: &str) {
    let ast = s::parse_file(src);
    let mut module = Module::default();
    let err = module.extend(&ast).expect_err("expected elaboration failure").to_string();
    assert!(err.contains(expected), "expected error containing {expected:?}, got:\n{err}");
}

#[test]
fn cast_self_loop_and_diamond_terminate_and_nat_to_nat_reports_accurate_error() {
    // Self-loop on BitVec (`widen as ↑`) plus parallel diamond casts into unreachable `Target`.
    let src = "
        inductive BitVec: Nat -> Sort { mk(n: Nat): BitVec(n) }
        inductive A { a }
        inductive B { b }
        inductive C { c }
        inductive D { d }
        inductive Target { t }
        fn widen as ↑({ m, n: Nat }, x: BitVec(m)) -> BitVec(n) { BitVec::mk(n) }
        fn ab1 as ↑(x: A) -> B { B::b }
        fn ab2 as ↑(x: A) -> B { B::b }
        fn bc1 as ↑(x: B) -> C { C::c }
        fn bc2 as ↑(x: B) -> C { C::c }
        fn cd1 as ↑(x: C) -> D { D::d }
        fn cd2 as ↑(x: C) -> D { D::d }
        fn da1 as ↑(x: D) -> A { A::a }
        fn to_bv as ↑(x: A) -> BitVec(8) { BitVec::mk(8) }
        fn from_bv as ↑(x: BitVec(8)) -> A { A::a }
        fn ok(x: BitVec(8)) -> BitVec(16) { ↑x }
        fn bad(x: A) -> Target { ↑x }
    ";
    refuse(src, "`↑` knows no way from `A` to `Target`");

    // 1-step self-loop `BitVec(8) -> BitVec(16)` still succeeds.
    accept("
        inductive BitVec: Nat -> Sort { mk(n: Nat): BitVec(n) }
        fn widen as ↑({ m, n: Nat }, x: BitVec(m)) -> BitVec(n) { BitVec::mk(n) }
        fn ok(x: BitVec(8)) -> BitVec(16) { ↑x }
    ");

    // Explicit `(↑n: Nat)` and `fn f(n: Nat) -> Nat { ↑n }` must report same-type error,
    // not "nothing says which type `↑n` should have".
    refuse("fn f(n: Nat) -> Nat { ↑n }", "this has the type `Nat` already, so there is nothing for `↑` to do");
    refuse("fn f(n: Nat) -> Nat { (↑n: Nat) }", "this has the type `Nat` already, so there is nothing for `↑` to do");
}

#[test]
fn halves_ignores_non_pair_user_struct_with_fst_and_snd() {
    // A custom eta struct whose field names happen to be `fst` and `snd`
    // must NOT be collapsed as `std::core::pair::Pair` by `lend::halves`
    // (neither in `pack_named` nor in `&mut` lending returns).
    accept("
        inductive Bool { false, true }
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        struct Boxed { fst: Nat, snd: Nat }
        fn via_branch(b: Bool, c: Boxed) -> Nat {
            var a := 0;
            var d := 0;
            if b { a = c.fst; d = c.snd; } else { a = 1; d = 2; };
            a
        }
        fn via_lend(x: &mut Nat, c: Boxed) -> Nat {
            x = c.fst;
            c.snd
        }
        fn pair_still_works(x: &mut Nat, p: Pair<Nat, Nat>) -> Nat {
            x = p.fst;
            p.snd
        }
        theorem branch_ok(c: Boxed): via_branch(true, c) == c.fst { Refl() }
    ");
}

#[test]
fn scope_refuses_data_values_with_literal_args_in_theorems_and_axioms() {
    let prelude = "
        inductive Bool { false, true }
        inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
        inductive BitVec: Nat -> Sort {
            BNil: BitVec(0),
            BCons(n: Nat, b: Bool, rest: BitVec(n)): BitVec(Succ(n)),
        }
        fn u8 -> Sort { BitVec(8) }
        struct Restricted<A>(p: A -> Sort) {
            value: A,
            ok: p(value),
        }
        axiom has_len<A>(n: Nat, xs: List<A>): Sort;
        fn Array(A: Sort, n: Nat) -> Sort { Restricted<List<A>>(has_len(n)) }
        axiom P(n: Nat): Sort;
        axiom Q(n: Nat): Sort;
        axiom R: Sort;
        axiom always_q(n: Nat): Q(n);
        axiom take_u8(x: u8): Nat;
        axiom take_arr(xs: Array(Nat, 3)): Nat;
        axiom take_p(h: P(8)): Nat;
    ";

    // Data types with literal arguments (`u8` = `BitVec(8)`, `Array(Nat, 3)`) must NOT
    // be silently synthesized from scope in theorem statements, theorem proofs, or axioms.
    refuse(
        &format!("{prelude} theorem t(a, b: u8): Q(take_u8(_)) {{ always_q(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{prelude} theorem t(a: u8): Q(take_u8(_)) {{ always_q(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{prelude} theorem t_proof(a, b: u8, g: u8 -> R): R {{ g(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{prelude} theorem t_arr(a, b: Array(Nat, 3), g: Array(Nat, 3) -> R): R {{ g(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{prelude} axiom bad(a: u8): Q(take_u8(_));"),
        "unsolved hole",
    );
    refuse(
        &format!("{prelude} axiom bad2(a, b: u8): Q(take_u8(_));"),
        "unsolved hole",
    );

    // Positive controls: genuine proposition `P(8)` IS found from scope in theorem statements,
    // theorem proofs, and axioms; `Exists` is allowed in theorem proofs but refused in statements/fns.
    accept(&format!("{prelude}
        theorem ok(h: P(8)): Q(take_p(_)) {{ always_q(_) }}
        theorem ok_proof(h: P(8), g: P(8) -> R): R {{ g(_) }}
        axiom ok_ax(h: P(8)): Q(take_p(_));
    "));
    let exists_prelude = "
        inductive Exists<A>(p: A -> Sort) { mk(x: A, h: p(x)): Exists<A>(p) }
        axiom Q(x, y: Nat): Sort;
        axiom R: Sort;
        axiom always_q(x, y: Nat): Q(x, y);
        axiom use_ex(x: Nat, h: Exists<Nat>(Q(x))): Nat;
    ";
    accept(&format!("{exists_prelude}
        theorem ex_in_proof(x: Nat, h: Exists<Nat>(Q(x)), g: Exists<Nat>(Q(x)) -> R): R {{ g(_) }}
    "));
    refuse(
        &format!("{exists_prelude} theorem ex_in_stmt(x: Nat, h: Exists<Nat>(Q(x))): Q(x, use_ex(x, _)) {{ always_q(x, _) }}"),
        "contains an answer",
    );
    refuse(
        &format!("{exists_prelude} fn ex_bad(x: Nat, h: Exists<Nat>(Q(x))) -> Nat {{ use_ex(x, _) }}"),
        "contains an answer",
    );

    // Multi-field structs reusing a polymorphic family (first Unit, second Nat) must pop `families`
    // and still recognize data in the second field; non-indexed multi-ctor `Option<0 == 0>` holds data;
    // and an axiom returning `u8` must not treat its arguments as theorem-proof position.
    let extra_prelude = format!("{prelude}
        struct Wrapper<A> {{ val: A }}
        struct PairWrap(h: 0 == 0) {{ a: Wrapper<Unit>, b: Wrapper<Nat> }}
        inductive Option<A> {{ None: Option<A>, Some(x: A): Option<A> }}
        inductive Exists<A>(p: A -> Sort) {{ mk(x: A, h: p(x)): Exists<A>(p) }}
        axiom use_ex_u8(x: Nat, h: Exists<Nat>(Q)): u8;
    ");
    refuse(
        &format!("{extra_prelude} theorem t_wrap(w1, w2: PairWrap(Refl()), g: PairWrap(Refl()) -> R): R {{ g(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{extra_prelude} theorem t_opt(o1, o2: Option<0 == 0>, g: Option<0 == 0> -> R): R {{ g(_) }}"),
        "unsolved hole",
    );
    refuse(
        &format!("{extra_prelude} theorem t_ax_u8(x: Nat, h: Exists<Nat>(Q)): Q(take_u8(use_ex_u8(x, _))) {{ always_q(_) }}"),
        "contains an answer",
    );
}

#[test]
fn warnings_do_not_leak_from_failed_declarations() {
    let mut module = Module::default();
    let bad = s::parse_file("
        axiom P: Nat -> Sort;
        fn broken(x: Nat) -> Nat {
            let y := x;
            missing_ident
        }
    ");
    assert!(module.extend(&bad).is_err());
    assert!(module.take_warnings().is_empty(), "failed declaration must not leak warnings");
}

#[test]
fn triv_unit_eta_requires_unit_type() {
    // Positive controls: stuck variable or function application of type `Unit` equates with `()`.
    accept("
        axiom P(u: Unit): Sort;
        theorem var_unit(v: Unit, h: P(())): P(v) { h }
        theorem app_unit(f: Nat -> Unit, h: P(())): P(f(0)) { h }
    ");

    // Negative control: stuck `Nat` variable must NOT equate with `()`.
    refuse(
        "
        axiom P(x: Nat): Sort;
        theorem bad(x: Nat, h: P(x)): x == () { Refl() }
        ",
        "type mismatch",
    );
}
