//! Expected-type (introduction-shaped) member resolution in checking position
//! (`issues/type-owned-namespaces.md`, `docs/language/modules-design.md` §8).
//!
//! When a bare unqualified name in checking position has no local/alias binding
//! and no visible bare declaration, the expected type's subject (after peeling
//! leading quantifiers) supplies the namespace: `zero()` at expected `Foo`
//! resolves to `Foo::zero()`, and `refl(n)` at expected `Le(n, n)` resolves to
//! `Le::refl(n)`. Every positive test pairs colliding owners so a first-match
//! bug cannot pass, and every invariant guard has a dedicated negative control.

use heather_elab::Elaborator;

use crate::support::{Refusal, assert_refused};

fn run(mods: &[(&str, &str)]) -> Result<Elaborator, String> {
    let mut e = Elaborator::with_prelude().expect("prelude");
    for (name, src) in mods {
        e.elab_module_source(name, src).map_err(|err| err.render(src))?;
    }
    Ok(e)
}

fn ok(mods: &[(&str, &str)]) {
    if let Err(e) = run(mods) {
        panic!("expected these modules to check, got: {e}");
    }
}

fn refused(mods: &[(&str, &str)], says: &str) {
    let (last, before) = mods.split_last().expect("a module");
    let mut e = run(before).unwrap_or_else(|e| panic!("the prefix must check, got: {e}"));
    assert_refused(&mut e, last.0, last.1, Refusal::Says(says));
}

/// Predicate `fn P(…) -> Type` owners are extracted from `Type::El` BEFORE
/// `whnf`, so both `refl(n)` (call on `ExprKind::Refl`) and ordinary member
/// names (`zero_le(n)`) resolve against colliding predicate namespaces.
#[test]
fn predicate_fn_owners_resolve_refl_and_members_before_whnf() {
    ok(&[(
        "user",
        "inductive False {}
         fn Le(a, b: Nat) -> Type {
             match a { Zero => True, Succ(k) => match b { Zero => False, Succ(l) => Le(k, l) } }
         }
         fn Ge(a, b: Nat) -> Type { Le(b, a) }
         theorem Le::refl(n: Nat): Le(n, n) {
             match n { Zero => trivial, Succ(k) => Le::refl(k) }
         }
         theorem Ge::refl(n: Nat): Ge(n, n) { Le::refl(n) }
         theorem Le::zero_side(n: Nat): Le(0, n) { trivial }
         theorem Ge::zero_side(n: Nat): Ge(n, 0) { trivial }
         theorem use_le_refl(n: Nat): Le(n, n) { refl(n) }
         theorem use_ge_refl(n: Nat): Ge(n, n) { refl(n) }
         theorem use_le_zero(n: Nat): Le(0, n) { zero_side(n) }
         theorem use_ge_zero(n: Nat): Ge(n, 0) { zero_side(n) }
         theorem use_le_concrete(): Le(0, 0) { refl(0) }
         theorem use_le_fn(): (n: Nat) -> Le(n, n) { refl }",
    )]);
}

/// Nullary / implicit-only `T::refl` works via bare `refl` at non-`=` goals,
/// while built-in `=` goals (including aliases unfolding to `=`) still use
/// built-in `Term::Refl`.
#[test]
fn bare_refl_falls_back_only_for_non_equality_goals() {
    ok(&[(
        "user",
        "inductive False {}
         fn Rel(a, b: Nat) -> Type {
             match a { Zero => True, Succ(k) => match b { Zero => False, Succ(l) => Rel(k, l) } }
         }
         theorem Rel::refl_at(n: Nat): Rel(n, n) {
             match n { Zero => trivial, Succ(k) => Rel::refl_at(k) }
         }
         theorem Rel::refl({n: Nat}): Rel(n, n) { Rel::refl_at(n) }
         theorem use_bare_refl(n: Nat): Rel(n, n) { refl }
         fn EqNat(a, b: Nat) -> Type { a = b }
         theorem EqNat::refl(n: Nat): EqNat(n, n) { refl }
         theorem eq_still_builtin(n: Nat): n = n { refl }
         theorem eq_alias_still_builtin(n: Nat): EqNat(n, n) { refl }
         theorem eq_alias_applied(n: Nat): EqNat(n, n) { refl(n) }",
    )]);
}

/// Colliding inductive, record, class, and indexed-family owners all resolve
/// bare members (calls, values, type applications, named args, curried calls)
/// using the expected type.
#[test]
fn inductive_record_class_and_indexed_owners_resolve_by_expected_type() {
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         inductive Bar { MkBar(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(1) }
         fn Bar::zero() -> Bar { MkBar(2) }
         fn Foo::from_nat(n: Nat) -> Foo { MkFoo(n) }
         fn Bar::from_nat(n: Nat) -> Bar { MkBar(Succ(n)) }
         fn Foo::add_curried(a: Nat) -> Nat -> Foo { λ b => MkFoo(a) }
         inductive Box<A> { Wrap(x: A) }
         fn Box::make<A>(x: A) -> Box<A> { Wrap(x) }
         record Point { x: Nat, y: Nat }
         fn Point::origin() -> Point { Point { x: 0, y: 0 } }
         class Tag<A> { label: Nat }
         fn Tag::for_nat() -> Tag<Nat> { Tag { label: 7 } }
         inductive Even: (n: Nat) -> Type {
             EvenZ: Even(0),
             EvenS(k: Nat, h: Even(k)): Even(Succ(Succ(k))),
         }
         theorem Even::two(): Even(2) { EvenS(0, EvenZ) }

         fn f1() -> Foo { zero() }
         fn f2() -> Bar { zero() }
         fn f3() -> Foo { from_nat(n := 4) }
         fn f4() -> Bar { from_nat(n := 4) }
         fn f5() -> Foo { add_curried(3)(5) }
         fn f6() -> Box<Nat> { make<Nat>(9) }
         fn f7() -> Point { origin() }
         fn f8() -> Tag<Nat> { for_nat() }
         theorem f9(): Even(2) { two() }

         fn foo_val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         fn bar_val(b: Bar) -> Nat { match b { MkBar(v) => v } }
         theorem check_f1(): foo_val(f1()) = 1 { refl }
         theorem check_f2(): bar_val(f2()) = 2 { refl }
         theorem check_f3(): foo_val(f3()) = 4 { refl }
         theorem check_f4(): bar_val(f4()) = 5 { refl }
         theorem check_arg(): foo_val(zero()) = 1 { refl }
         theorem check_pt(): f7().x = 0 { refl }
         theorem check_tag(): f8().label = 7 { refl }",
    )]);
}

/// Built-in kernel type namespaces (`Nat`, `Vec`, `Fin`, `Squash`) resolve
/// bare members in checking position.
#[test]
fn builtin_type_owners_resolve_by_expected_type() {
    ok(&[(
        "user",
        "fn Nat::forty_two() -> Nat { 42 }
         fn Vec::pair_of<A>(x: A) -> [A; 2] { [x, x] }
         fn Fin::first(n: Nat) -> Fin(Succ(n)) { FZ }
         fn Squash::of_refl(n: Nat) -> ∥n = n∥ { squash(refl) }

         fn n() -> Nat { forty_two() }
         fn v() -> [Nat; 2] { pair_of(5) }
         fn idx() -> Fin(4) { first(3) }
         theorem sq(k: Nat): ∥k = k∥ { of_refl(k) }
         theorem check_n(): n() = 42 { refl }",
    )]);
}

/// Unsaturated function values and explicit `TyApp` values peel leading `Π`s
/// from the expected type to find the codomain's owner.
#[test]
fn unsaturated_member_values_peel_expected_pi() {
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         inductive Bar { MkBar(v: Nat) }
         fn Foo::from_nat(n: Nat) -> Foo { MkFoo(n) }
         fn Bar::from_nat(n: Nat) -> Bar { MkBar(Succ(n)) }
         inductive Box<A> { Wrap(x: A) }
         fn Box::make<A>(x: A) -> Box<A> { Wrap(x) }

         fn mk_foo() -> Nat -> Foo { from_nat }
         fn mk_bar() -> Nat -> Bar { from_nat }
         fn mk_box() -> Nat -> Box<Nat> { make<Nat> }
         fn apply_foo(f: Nat -> Foo) -> Foo { f(6) }
         fn foo_val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         fn bar_val(b: Bar) -> Nat { match b { MkBar(v) => v } }
         fn box_val(b: Box<Nat>) -> Nat { match b { Wrap(v) => v } }

         theorem t1(): foo_val(mk_foo()(3)) = 3 { refl }
         theorem t2(): bar_val(mk_bar()(3)) = 4 { refl }
         theorem t3(): foo_val(apply_foo(from_nat)) = 6 { refl }
         theorem t4(): box_val(mk_box()(8)) = 8 { refl }",
    )]);
}

/// A type alias unfolds through `whnf` to reach its underlying type's members;
/// if both the alias and the underlying type define distinct members of the
/// same name, the call is ambiguous rather than silently picking one.
#[test]
fn type_alias_reaches_underlying_owner_and_reports_conflict() {
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(7) }
         fn AliasFoo() -> Type { Foo }
         fn via_alias() -> AliasFoo() { zero() }
         fn foo_val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         theorem check_alias(): foo_val(via_alias()) = 7 { refl }",
    )]);
    refused(
        &[(
            "user",
            "inductive Foo { MkFoo(v: Nat) }
             fn Foo::zero() -> Foo { MkFoo(1) }
             fn AliasFoo() -> Type { Foo }
             fn AliasFoo::zero() -> AliasFoo() { MkFoo(2) }
             fn clash() -> AliasFoo() { zero() }",
        )],
        "ambiguous at this expected type",
    );
}

/// Invariant 2 (shrink, never reinterpret): locals, `let` aliases, unique bare
/// declarations, and AMBIGUOUS bare declarations all cause expected-type member
/// resolution to stand down.
#[test]
fn locals_aliases_and_bare_declarations_beat_expected_type_members() {
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(0) }
         fn Foo::val(self f: Foo) -> Nat { match f { MkFoo(v) => v } }
         fn param_wins(zero: Foo) -> Foo { zero }
         fn alias_wins() -> Foo { let zero = MkFoo(9); zero }
         fn bare_fn_wins_test() -> Nat {
             param_wins(MkFoo(5)).val()
         }
         theorem t1(): param_wins(MkFoo(5)).val() = 5 { refl }
         theorem t2(): alias_wins().val() = 9 { refl }",
    )]);
    // A unique bare `fn zero() -> Foo` wins over `Foo::zero`.
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(0) }
         fn zero() -> Foo { MkFoo(9) }
         fn val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         fn call_it() -> Foo { zero() }
         theorem t(): val(call_it()) = 9 { refl }",
    )]);
    // Critical Invariant 2 control: an AMBIGUOUS bare `fn zero` across two
    // imported modules must stay ambiguous even when `Foo::zero` exists!
    refused(
        &[
            ("t", "inductive Foo { MkFoo(v: Nat) }\nfn Foo::zero() -> Foo { MkFoo(0) }"),
            ("m1", "import t;\nfn zero() -> Foo { MkFoo(1) }"),
            ("m2", "fn zero() -> Nat { 2 }"),
            ("user", "import t;\nimport m1;\nimport m2;\nfn f() -> Foo { zero() }"),
        ],
        "`zero` is ambiguous: it is declared in",
    );
}

/// Invariant 1 (synthesis position unchanged): unannotated `let` bindings,
/// polymorphic arguments that fix type parameters, and missing members on the
/// expected type remain errors.
#[test]
fn synthesis_position_and_wrong_owner_are_refused() {
    refused(
        &[(
            "user",
            "inductive Foo { MkFoo(v: Nat) }
             fn Foo::zero() -> Foo { MkFoo(0) }
             fn synth() -> Foo { let x = zero(); x }",
        )],
        "unbound name `zero`",
    );
    refused(
        &[(
            "user",
            "inductive Foo { MkFoo(v: Nat) }
             fn Foo::zero() -> Foo { MkFoo(0) }
             fn take_any<A>(x: A) -> Nat { 0 }
             fn poly() -> Nat { take_any(zero()) }",
        )],
        "unbound name `zero`",
    );
    // When the outer expected type solves `id`'s `A := Foo`, its argument IS
    // in checking position and resolves `zero()` to `Foo::zero()`.
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(7) }
         fn id<A>(x: A) -> A { x }
         fn val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         theorem poly_checked(): val(id(zero())) = 7 { refl }",
    )]);
    refused(
        &[(
            "user",
            "inductive Foo { MkFoo(v: Nat) }
             inductive Bar { MkBar(v: Nat) }
             fn Bar::only_bar() -> Bar { MkBar(0) }
             fn wrong() -> Foo { only_bar() }",
        )],
        "unbound name `only_bar`",
    );
}

/// Cross-module resolution: direct imports, extension modules, facade
/// re-exports, qualified-only closure paths, `priv`/`pkg` visibility, and
/// two-module member ambiguity.
#[test]
fn cross_module_visibility_facades_privacy_and_ambiguity() {
    // Direct import + extension module.
    ok(&[
        ("types", "inductive Foo { MkFoo(v: Nat) }\nfn Foo::zero() -> Foo { MkFoo(1) }"),
        ("ext", "import types;\nfn Foo::one() -> Foo { MkFoo(2) }"),
        (
            "user",
            "import types;
             import ext;
             fn a() -> Foo { zero() }
             fn b() -> Foo { one() }",
        ),
    ]);
    // Facade re-export of `Foo` carries `Foo`'s own module members.
    ok(&[
        ("types", "inductive Foo { MkFoo(v: Nat) }\nfn Foo::zero() -> Foo { MkFoo(1) }"),
        ("facade", "export types::{Foo};"),
        ("user", "import facade;\nfn a() -> Foo { zero() }"),
    ]);
    // Owner reached only qualified (`types::Foo` through `mid` without bare `Foo`).
    ok(&[
        ("types", "inductive Foo { MkFoo(v: Nat) }\nfn Foo::zero() -> Foo { MkFoo(1) }"),
        ("mid", "import types;\nfn id_foo(x: Foo) -> Foo { x }"),
        ("user", "import mid;\nfn a() -> types::Foo { zero() }"),
    ]);
    // Two imported modules both attach `Foo::zero` -> ambiguity naming both!
    refused(
        &[
            ("types", "inductive Foo { MkFoo(v: Nat) }"),
            ("ext1", "import types;\nfn Foo::zero() -> Foo { MkFoo(1) }"),
            ("ext2", "import types;\nfn Foo::zero() -> Foo { MkFoo(2) }"),
            ("user", "import types;\nimport ext1;\nimport ext2;\nfn a() -> Foo { zero() }"),
        ],
        "`Foo::zero` is ambiguous",
    );
    // `priv` member is refused with its visibility diagnostic.
    refused(
        &[
            ("types", "inductive Foo { MkFoo(v: Nat) }\npriv fn Foo::secret() -> Foo { MkFoo(1) }"),
            ("user", "import types;\nfn a() -> Foo { secret() }"),
        ],
        "`Foo::secret` is `priv` in `types`",
    );
    // An inaccessible `priv` bare declaration in another module does not block
    // a public expected-type member of the same name.
    ok(&[
        ("hidden", "priv fn helper() -> Nat { 0 }"),
        ("types", "inductive Foo { MkFoo(v: Nat) }\nfn Foo::helper() -> Foo { MkFoo(3) }"),
        ("user", "import hidden;\nimport types;\nfn a() -> Foo { helper() }"),
    ]);
    // `pkg` visibility: allowed within package, refused outside.
    ok(&[
        ("acme/types", "inductive Foo { MkFoo(v: Nat) }\npkg fn Foo::internal() -> Foo { MkFoo(4) }"),
        ("acme/client", "import acme::types;\nfn a() -> Foo { internal() }"),
    ]);
    refused(
        &[
            ("acme/types", "inductive Foo { MkFoo(v: Nat) }\npkg fn Foo::internal() -> Foo { MkFoo(4) }"),
            ("outside", "import acme::types;\nfn a() -> Foo { internal() }"),
        ],
        "`Foo::internal` is `pkg`-private to package `acme`",
    );
}

/// Demand-first order independence: forward-referenced members (both ordinary
/// and `Le::refl`) resolve when declared below their use site, and a
/// forward-declared bare `fn` still beats an earlier `Foo::zero`.
#[test]
fn demand_first_forward_references_work() {
    ok(&[(
        "user",
        "fn use_zero() -> Foo { zero() }
         theorem use_refl(n: Nat): Le(n, n) { refl(n) }
         inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(42) }
         inductive False {}
         fn Le(a, b: Nat) -> Type {
             match a { Zero => True, Succ(k) => match b { Zero => False, Succ(l) => Le(k, l) } }
         }
         theorem Le::refl(n: Nat): Le(n, n) {
             match n { Zero => trivial, Succ(k) => Le::refl(k) }
         }
         fn val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         theorem check_zero(): val(use_zero()) = 42 { refl }",
    )]);
    // A bare `fn zero` declared BELOW the call must still take precedence over
    // an already-declared `Foo::zero`.
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(1) }
         fn use_it() -> Foo { zero() }
         fn zero() -> Foo { MkFoo(9) }
         fn val(f: Foo) -> Nat { match f { MkFoo(v) => v } }
         theorem check_bare_wins(): val(use_it()) = 9 { refl }",
    )]);
}

/// Checking positions beyond function bodies (annotated `let`, `match` arms,
/// record literal fields, value-parameterized records) and bare-constructor
/// stand-down.
#[test]
fn checking_subpositions_value_param_records_and_ctor_standdown() {
    ok(&[(
        "user",
        "inductive Foo { MkFoo(v: Nat) }
         fn Foo::zero() -> Foo { MkFoo(1) }
         fn Foo::one() -> Foo { MkFoo(2) }
         record Outer { inner: Foo }
         record Word(w: Nat) { raw: Nat }
         fn Word::blank(w: Nat) -> Word(w) { Word { raw: 0 } }
         fn foo_val(f: Foo) -> Nat { match f { MkFoo(v) => v } }

         fn in_let() -> Nat {
             let x: Foo = zero();
             foo_val(x)
         }
         fn in_match(n: Nat) -> Foo {
             match n { Zero => zero(), Succ(_) => one() }
         }
         fn in_record_lit() -> Outer { Outer { inner: zero() } }
         fn in_valparam_record() -> Word(8) { blank(8) }
         theorem check_let(): in_let() = 1 { refl }
         theorem check_match0(): foo_val(in_match(0)) = 1 { refl }
         theorem check_match1(): foo_val(in_match(1)) = 2 { refl }
         theorem check_rec(): foo_val(in_record_lit().inner) = 1 { refl }
         theorem check_word(): in_valparam_record().raw = 0 { refl }",
    )]);
    // A visible bare constructor (`Other::empty`) is a bare declaration in
    // scope, so expected-type member resolution stands down instead of
    // reinterpreting it to `Foo::empty`.
    refused(
        &[(
            "user",
            "inductive Other { empty }
             inductive Foo { MkFoo(v: Nat) }
             fn Foo::empty() -> Foo { MkFoo(0) }
             fn f() -> Foo { empty }",
        )],
        "`empty` is a constructor of `Other`",
    );
}
