//! Modules: imports, per-file namespaces, and the §4 name regime
//! (docs/language/modules-design.md, issues/modules.md).
//!
//! The claim under test is not "a second file can be read" — it is that the
//! name layer is **honest**: a name that resolves uniquely works unqualified,
//! a name declared in two visible modules is an error *at the use* naming
//! both origins, a file's own declaration beats an unlisted import, and
//! import order decides nothing. Every positive here has the negative that
//! distinguishes it from a first-match `open`, because a first-match system
//! passes every positive in this file.
//!
//! The loader (search paths, cycles, the DAG) is the CLI's; this file feeds
//! the modules to one elaborator directly, in the order a loader would.

use heather_elab::{ElabError, Elaborator};
use heather_syntax::parse_file;

/// Elaborate a list of modules in order, into one accumulator — the shape of
/// one `heather check` run.
fn run(mods: &[(&str, &str)]) -> Result<Elaborator, String> {
    let mut e = Elaborator::with_prelude().expect("prelude");
    for (name, src) in mods {
        if let Err(err) = e.elab_module_source(name, src) {
            return Err(match err {
                ElabError::Elab { msg, .. } => msg,
                other => format!("{other}"),
            });
        }
    }
    Ok(e)
}

fn ok(mods: &[(&str, &str)]) -> Elaborator {
    run(mods).unwrap_or_else(|e| panic!("expected these modules to check, got: {e}"))
}

fn bad(mods: &[(&str, &str)]) -> String {
    match run(mods) {
        Err(e) => e,
        Ok(_) => panic!("expected a refusal, but the modules checked"),
    }
}

// ---------------------------------------------------------------------------
// Phase 1: the syntax.

#[test]
fn import_forms_parse() {
    let f = parse_file("import nat;\nimport option::{Option, map};\nfn f() -> Nat { 0 }")
        .expect("parses");
    assert_eq!(f.items.len(), 3);
}

#[test]
fn an_import_after_a_declaration_is_a_parse_error() {
    let e = parse_file("fn f() -> Nat { 0 }\nimport nat;").expect_err("must not parse");
    assert!(e.msg.contains("before the first declaration"), "{}", e.msg);
}

#[test]
fn there_is_no_glob_import() {
    let e = parse_file("import nat::{*};").expect_err("must not parse");
    assert!(e.msg.contains("no glob import"), "{}", e.msg);
}

#[test]
fn a_qualified_name_cannot_be_a_binder() {
    // The name regime's other half: `m::n` is a *reference*, so nothing is
    // ever declared or bound under one.
    let e = parse_file("fn f(nat::x: Nat) -> Nat { 0 }").expect_err("must not parse");
    assert!(e.msg.contains("qualified name"), "{}", e.msg);
}

#[test]
fn qualified_names_parse_in_both_positions() {
    parse_file("fn f(o: option::Option<Nat>) -> Nat { nat::Nat::add(1, 2) }").expect("parses");
}

// ---------------------------------------------------------------------------
// Phase 2: the regime.

const A: &str = "fn f() -> Nat { 1 }
fn only_in_a() -> Nat { 7 }";
const B: &str = "fn f() -> Nat { 2 }";

#[test]
fn an_import_brings_names_in_unqualified() {
    ok(&[("a", A), ("user", "import a;\ntheorem t(): only_in_a() = 7 { refl }")]);
}

#[test]
fn without_the_import_the_name_is_not_there() {
    // The negative that makes the positive above mean something: visibility
    // is the import, not the accumulator.
    let e = bad(&[("a", A), ("user", "theorem t(): only_in_a() = 7 { refl }")]);
    assert!(e.contains("only_in_a"), "{e}");
}

#[test]
fn a_qualified_name_resolves_through_the_module() {
    ok(&[("a", A), ("user", "import a;\ntheorem t(): a::only_in_a() = 7 { refl }")]);
}

#[test]
fn a_module_is_reachable_by_path_without_an_import() {
    // §3.8: writing `a::only_in_a` puts `a` in `user`'s closure, as
    // `fs::read` would `fs`, with no `import a;`.
    ok(&[("a", A), ("user", "theorem t(): a::only_in_a() = 7 { refl }")]);
    // Qualified only: the path makes nothing of `a` bare.
    let e = bad(&[("a", A), ("user", "theorem t(): a::only_in_a() = 7 { refl }\ntheorem u(): only_in_a() = 7 { refl }")]);
    assert!(e.contains("only_in_a"), "{e}");
    // A path in a comment or a string names no module.
    let e = bad(&[("a", A), ("user", "// a::only_in_a\ntheorem u(): only_in_a() = 7 { refl }")]);
    assert!(e.contains("only_in_a"), "{e}");
}

#[test]
fn qualifying_by_a_name_that_is_no_module_is_an_error() {
    let e = bad(&[("a", A), ("user", "theorem t(): nowhere::only_in_a() = 7 { refl }")]);
    assert!(e.contains("neither an imported module nor a type"), "{e}");
}

#[test]
fn a_module_in_the_import_closure_is_visible_qualified() {
    // `user` imports `mid`, which imports `a`: `a` is in `user`'s closure,
    // so `a::only_in_a` names its declaration, as a designation or a tactic
    // reached through the closure spells it.
    ok(&[
        ("a", A),
        ("mid", "import a;\nfn via() -> Nat { only_in_a() }"),
        ("user", "import mid;\ntheorem t(): a::only_in_a() = 7 { refl }"),
    ]);
}

#[test]
fn a_types_members_follow_the_import_closure() {
    // `ext` declares a member on `a`'s `Box`; `mid` imports both, `user`
    // imports `a` (the type, bare) and `mid`. The member is reached as
    // `Box::twice` and as a method, though `user` never imports `ext`.
    let a = "record Box { value: Nat }";
    let ext = "import a; fn Box::twice(self b: Box) -> Nat { Succ(b.value) }";
    ok(&[
        ("a", a),
        ("ext", ext),
        ("mid", "import a; import ext;"),
        ("user", "import a; import mid;\n\
                  theorem t(): Box::twice(Box(2)) = 3 { refl }\n\
                  theorem m(): Box(3).twice() = 4 { refl }"),
    ]);
    // A module's own member of the same name is its own: a closure member
    // is the last reading, never a rival (`native_build`'s `List::joined`
    // beside `list_window`'s, whose self-call the library gate checks).
    ok(&[
        ("a", a),
        ("ext", ext),
        ("mid", "import a; import ext;"),
        ("user", "import a; import mid;\n\
                  fn Box::twice(self b: Box) -> Nat { 0 }\n\
                  theorem own(): Box(3).twice() = 0 { refl }"),
    ]);
    // The control: a member nothing in the closure declares is still unbound.
    let e = bad(&[("a", a), ("user", "import a; theorem t(): Box(2).twice() = 4 { refl }")]);
    assert!(e.contains("twice"), "{e}");
}

#[test]
fn export_import_reexports_every_name_of_the_module() {
    // `facade`'s `export import a;` makes all of `a` bare in its clients,
    // as `export a::{…}` would with every name listed.
    ok(&[
        ("a", A),
        ("facade", "export import a;"),
        ("user", "import facade;\ntheorem t(): only_in_a() = 7 { refl }\ntheorem u(): f() = 1 { refl }"),
    ]);
    // A plain import of the same module publishes nothing bare.
    let e = bad(&[
        ("a", A),
        ("facade", "import a;"),
        ("user", "import facade;\ntheorem t(): only_in_a() = 7 { refl }"),
    ]);
    assert!(e.contains("only_in_a"), "{e}");
}

#[test]
fn whole_module_exports_are_globs() {
    // §3.9: `a` and `b` both declare `f`. Two globs that clash leave `f`
    // out of the umbrella, and everything else in: `only_in_a` is bare,
    // and `a::f` still reaches `a`'s through the closure.
    let both = ("umbrella", "export import a;\nexport import b;");
    ok(&[("a", A), ("b", B), both, ("user", "import umbrella;\ntheorem t(): only_in_a() = 7 { refl }\ntheorem u(): a::f() = 1 { refl }")]);
    let e = bad(&[("a", A), ("b", B), both, ("user", "import umbrella;\ntheorem t(): f() = 1 { refl }")]);
    assert!(e.contains("`f`"), "{e}");
    // A name listed by hand wins over a glob, in either order.
    for umbrella in ["export a::{f};\nexport import b;", "export import b;\nexport a::{f};"] {
        ok(&[("a", A), ("b", B), ("umbrella", umbrella), ("user", "import umbrella;\ntheorem t(): f() = 1 { refl }")]);
    }
    // Two names listed by hand still clash at the facade (§3.4).
    let e = bad(&[("a", A), ("b", B), ("umbrella", "export a::{f};\nexport b::{f};")]);
    assert!(e.contains("listed by two imports"), "{e}");
}

#[test]
fn export_import_takes_no_list() {
    let e = parse_file("export import a::{f};").expect_err("must not parse");
    assert!(e.msg.contains("reexports all of"), "{}", e.msg);
}

#[test]
fn a_module_in_the_import_closure_is_not_visible_bare() {
    // The control: the closure is qualified-only. A bare name still needs
    // its module imported.
    let e = bad(&[
        ("a", A),
        ("mid", "import a;\nfn via() -> Nat { only_in_a() }"),
        ("user", "import mid;\ntheorem t(): only_in_a() = 7 { refl }"),
    ]);
    assert!(e.contains("only_in_a"), "{e}");
}

#[test]
fn a_name_declared_in_two_imports_is_ambiguous_at_use() {
    // Not shadowed by import order — an error naming BOTH origins. This is
    // the one test a first-match `open` system cannot pass.
    let e = bad(&[("a", A), ("b", B), ("user", "import a;\nimport b;\ntheorem t(): f() = 1 { refl }")]);
    assert!(e.contains("ambiguous"), "{e}");
    assert!(e.contains("`a`") && e.contains("`b`"), "both origins must be named: {e}");
}

#[test]
fn ambiguity_is_fixed_by_qualifying() {
    ok(&[
        ("a", A),
        ("b", B),
        ("user", "import a;\nimport b;\ntheorem t(): a::f() = 1 { refl }\ntheorem u(): b::f() = 2 { refl }"),
    ]);
}

#[test]
fn ambiguity_is_fixed_by_listing_it_in_the_import() {
    // A listed name is a standing disambiguation: it binds unqualified and
    // beats the collision, and it beats it in whichever order the imports are
    // written.
    ok(&[
        ("a", A),
        ("b", B),
        ("user", "import a::{f};\nimport b;\ntheorem t(): f() = 1 { refl }"),
    ]);
    ok(&[
        ("a", A),
        ("b", B),
        ("user", "import b;\nimport a::{f};\ntheorem t(): f() = 1 { refl }"),
    ]);
}

#[test]
fn two_imports_cannot_list_one_name() {
    let e = bad(&[
        ("a", A),
        ("b", B),
        ("user", "import a::{f};\nimport b::{f};\nfn g() -> Nat { f() }"),
    ]);
    assert!(e.contains("listed by two imports"), "{e}");
}

#[test]
fn listing_a_name_the_module_does_not_declare_is_an_error() {
    let e = bad(&[("a", A), ("user", "import a::{nope};")]);
    assert!(e.contains("declares no `nope`"), "{e}");
}

#[test]
fn a_local_declaration_beats_an_unlisted_import() {
    // The one precedence in the system: the file you are reading beats the
    // file you are not. `f` is `1` in `a` and `3` here, and `refl` decides
    // which one the body meant.
    ok(&[("a", A), ("user", "import a;\nfn f() -> Nat { 3 }\ntheorem t(): f() = 3 { refl }")]);
}

#[test]
fn a_local_declaration_does_not_beat_a_listed_import() {
    // …and the negative: asking for `a`'s `f` by name and then declaring one
    // is a contradiction, not a precedence.
    let e = bad(&[("a", A), ("user", "import a::{f};\nfn f() -> Nat { 3 }")]);
    assert!(e.contains("listed"), "{e}");
}

#[test]
fn the_local_declaration_is_still_reachable_from_the_other_side() {
    // Locals winning must not make the import unreachable: qualification is
    // the escape hatch, and it is what makes "locals win" a *naming* rule
    // rather than a hiding one.
    ok(&[("a", A), ("user", "import a;\nfn f() -> Nat { 3 }\ntheorem t(): a::f() = 1 { refl }")]);
}

#[test]
fn a_module_cannot_import_itself() {
    let e = bad(&[("a", "import a;")]);
    assert!(e.contains("cannot import itself"), "{e}");
}

#[test]
fn importing_a_module_that_is_not_in_the_run_is_an_error() {
    let e = bad(&[("user", "import nowhere;")]);
    assert!(e.contains("unknown module"), "{e}");
}

#[test]
fn the_prelude_is_imported_implicitly_and_locals_beat_it() {
    // `sym` is the prelude's. A module may declare its own without an error,
    // because the prelude is an ordinary unlisted import.
    ok(&[("user", "theorem t({a: Nat}, {b: Nat}, p: a = b): b = a { sym(p) }")]);
    ok(&[("user", "fn sym(n: Nat) -> Nat { n }\ntheorem t(): sym(3) = 3 { refl }")]);
}

// ---------------------------------------------------------------------------
// Constructors: qualified by TYPE, in both modes.

const OPT: &str = "inductive Option<A> { None, Some(v: A) }
fn unwrap_or<A>(o: Option<A>, d: A) -> A { match o { None => d, Some(v) => v } }";

#[test]
fn a_qualified_constructor_checks_and_synthesizes() {
    // Checking position: the expected type supplies the instantiation.
    // Synthesis position: `Option::Some(3)` is inferred from its field, and
    // the `let` has no annotation to lean on.
    ok(&[
        ("opt", OPT),
        (
            "user",
            "import opt;
             fn none_nat() -> Option<Nat> { Option::None }
             fn some_three() -> Nat { { let x = Option::Some(3); x.unwrap_or(0) } }
             theorem t(): some_three() = 3 { refl }
             theorem u(): none_nat().unwrap_or(9) = 9 { refl }",
        ),
    ]);
}

#[test]
fn a_qualified_constructor_of_the_wrong_type_is_an_error() {
    let e = bad(&[
        ("opt", OPT),
        ("user", "import opt;\nfn f() -> Option<Nat> { Option::Nope }"),
    ]);
    assert!(e.contains("Option::Nope") || e.contains("Nope"), "{e}");
}

// Collides with `OPT` at BOTH `None` and `Some` — the nullary one and the
// one that takes a field, so the unsaturated route has an ambiguous name to
// be tested with — and adds a `Nothing` that `Option` does not have.
const OPT2: &str = "inductive Maybe<A> { None, Some(v: A), Nothing }
fn or_else<A>(m: Maybe<A>, d: A) -> A { match m { None => d, Some(v) => v, Nothing => d } }";

#[test]
fn a_constructor_declared_in_two_modules_is_ambiguous_in_synthesis_position() {
    // Was `…_until_qualified`, and rewritten deliberately when
    // expected-type-directed resolution landed
    // (issues/ctor-resolution-by-expected-type.md): the *checking* half of
    // this is now the positive below, so what is left is the half the
    // regime's first invariant keeps — synthesis position has no type
    // evidence, so uniqueness or qualification is still the only answer.
    // Monomorphic on purpose: a nullary constructor of a *parameterized*
    // declaration cannot synthesize at all (nothing determines `A`), so
    // `Option::None` would be refused here for a reason that has nothing to
    // do with names, and the qualified half would not be testing what it says.
    const FLAG: &str = "inductive Flag { Off, On }
fn flag_num(f: Flag) -> Nat { match f { Off => 0, On => 1 } }";
    const SW: &str = "inductive Sw { Off, Up }";
    let user = |body: &str| format!("import flag;\nimport sw;\nfn f() -> Nat {{ {body} }}");

    let src = user("{ let x = Off; flag_num(x) }");
    let e = bad(&[("flag", FLAG), ("sw", SW), ("user", &src)]);
    assert!(e.contains("ambiguous"), "{e}");
    assert!(e.contains("`flag`") && e.contains("`sw`"), "{e}");

    // …and the type qualifies it, which is the v1 answer wherever there is no
    // expected type: by TYPE name, not by module.
    let src = user("{ let x = Flag::Off; flag_num(x) }");
    ok(&[("flag", FLAG), ("sw", SW), ("user", &src)]);
}

// ---------------------------------------------------------------------------
// Expected-type-directed constructor resolution
// (issues/ctor-resolution-by-expected-type.md, docs/language/modules-design.md §4's
// follow-up and §8's "one resolution judgment").
//
// The claim: in checking position the expected type names the declaration, so
// a bare constructor is that declaration's whatever else is in scope — the
// same judgment a `match` arm already makes through the scrutinee. Every
// positive here is written at BOTH colliding types in one file, because a
// test at one of them passes under "pick the first `None` you find", which is
// exactly the first-match regime §4 refuses.

#[test]
fn a_bare_constructor_is_settled_by_the_expected_type() {
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;
             import opt2;
             fn n1() -> Option<Nat> { None }
             fn n2() -> Maybe<Nat> { None }
             fn s1() -> Option<Nat> { Some(3) }
             fn s2() -> Maybe<Nat> { Some(3) }
             // Which CONSTRUCTOR, not merely which declaration: each type's
             // own eliminator distinguishes its `None` from its `Some`.
             theorem a(): n1().unwrap_or(9) = 9 { refl }
             theorem b(): or_else(n2(), 9) = 9 { refl }
             theorem c(): s1().unwrap_or(9) = 3 { refl }
             theorem d(): or_else(s2(), 9) = 3 { refl }",
        ),
    ]);
}

#[test]
fn an_unsaturated_bare_constructor_is_settled_through_the_expected_pi() {
    // The η-expansion of docs/language/constructor-function-values.md §2: the expected
    // type is a `Π`, so the declaration is in its *codomain* and a route that
    // read the head would find no declaration at all. `Some` is ambiguous
    // across the two modules, so the arrow is carrying a name the name layer
    // cannot settle — which is what makes this a test of the peel and not of
    // the ordinary reading.
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;
             import opt2;
             fn mk1() -> Nat -> Option<Nat> { Some }
             fn mk2() -> Nat -> Maybe<Nat> { Some }
             theorem a(): mk1()(3).unwrap_or(9) = 3 { refl }
             theorem b(): or_else(mk2()(3), 9) = 3 { refl }
             // …and under a written λ, where the expected type is the
             // declaration itself again: the two spellings must agree.
             fn c1() -> Nat -> Option<Nat> { λ (n: Nat) => None }
             theorem c(): c1()(0).unwrap_or(9) = 9 { refl }",
        ),
    ]);
}

#[test]
fn the_expected_type_shrinks_a_candidate_set_and_never_reinterprets_one() {
    // §8's second invariant, and the control that sizes the route: a visible
    // `fn None()` is as admissible at an expected `Option<Nat>` as the
    // constructor is, so the expected type is not evidence between them and
    // the name stays ambiguous. Without this the route would silently take a
    // program that means the *function* today and make it mean the
    // constructor the moment a second `None` is imported.
    let e = bad(&[
        ("opt", OPT),
        ("fake", "fn None() -> Nat { 7 }"),
        (
            "user",
            "import opt;\nimport fake;\nfn f() -> Option<Nat> { None }",
        ),
    ]);
    assert!(e.contains("ambiguous"), "{e}");
    assert!(e.contains("`opt`") && e.contains("`fake`"), "{e}");
}

#[test]
fn a_binder_still_beats_a_constructor_at_its_own_expected_type() {
    // The precedence the type evidence must not buy back. `None` is bound to
    // a `Some(3)`, so the two readings are distinguishable by computation:
    // the alias gives 3, the constructor would give 0.
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;
             import opt2;
             fn f() -> Option<Nat> { { let None = Option::Some(3); None } }
             theorem t(): f().unwrap_or(0) = 3 { refl }",
        ),
    ]);
}

#[test]
fn a_bare_constructor_the_expected_type_does_not_have_is_still_an_error() {
    // Two ways to be wrong, and neither becomes right by being checked: a
    // constructor of the *other* colliding declaration, and a qualification
    // that disagrees with the expected type (the arm rule, unchanged —
    // `arm_ctor_index` is shared).
    let e = bad(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;\nimport opt2;\nfn f() -> Option<Nat> { Nothing }",
        ),
    ]);
    assert!(e.contains("is a constructor of `Maybe`"), "{e}");
    let e = bad(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;\nimport opt2;\nfn f() -> Option<Nat> { Maybe::None }",
        ),
    ]);
    assert!(e.contains("is a constructor of `Maybe`"), "{e}");
}

// ---------------------------------------------------------------------------
// Cross-module inductives: the generated artifacts (μ_D and friends) are
// keyed on nominal tags, so an import must not disturb them.
//
// The axes of docs/testing-generated-terms.md, where they apply: the element
// type is **open** (`A`, not `Nat`), there is a *neutral* scrutinee as well as
// a literal one, and the neutral case is a **proof** — a computing test would
// never compare the lowering's annotations against a goal.

const LIST: &str = "inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
fn append<A>(xs: List<A>, ys: List<A>) -> List<A> {
    match xs { Nil => ys, Cons(h, t) => Cons(h, append(t, ys)) }
}";

#[test]
fn a_recursive_inductive_is_matched_and_proved_about_across_a_module_boundary() {
    ok(&[
        ("l", LIST),
        (
            "user",
            // Literal scrutinee: computes.
            "import l;
             fn one() -> List<Nat> { Cons(1, Nil) }
             theorem lit(): append(one(), Nil) = one() { refl }
             // Neutral scrutinee at an OPEN element type, in a proof: nothing
             // reduces, so the lowering's annotations carry it.
             theorem cong_cons<A>(h: A, {t1: List<A>}, {t2: List<A>}, p: t1 = t2):
                 Cons(h, t1) = Cons(h, t2)
             { j(p, λ y q => Cons(h, t1) = Cons(h, y), refl) }
             theorem append_nil<A>(xs: List<A>): append(xs, Nil) = xs {
                 match xs {
                     Nil => refl,
                     Cons(h, t) => cong_cons(h, append_nil(t)),
                 }
             }",
        ),
    ]);
}

#[test]
fn an_imported_inductive_is_still_a_nominal_type() {
    // The negative control for the round's assumption (issues/modules.md,
    // §10.6 of issues/indexed-families.md): qualification changes spelling,
    // never identity. Two *structurally identical* declarations in two
    // modules are two types — nominal tags are per declaration — so one does
    // not check at the other, and imports have not quietly made them one.
    let e = bad(&[
        ("s1", "record Box { v: Nat }"),
        ("s2", "record Crate { v: Nat }"),
        ("user", "import s1;\nimport s2;\nfn f() -> Box { Crate { v: 1 } }"),
    ]);
    assert!(!e.is_empty(), "{e}");

    // …and each is buildable at its own type, so the refusal above is about
    // identity and not about either declaration being unusable.
    ok(&[
        ("s1", "record Box { v: Nat }"),
        ("s2", "record Crate { v: Nat }"),
        (
            "user",
            "import s1;\nimport s2;
             fn f() -> Box { Box { v: 1 } }
             fn g() -> Crate { Crate { v: 1 } }",
        ),
    ]);
}

#[test]
fn stored_field_types_keep_their_declaration_module_scope() {
    // `a::Box` meant `base::Item` when it was declared. Importing an
    // unrelated second `Item` must not make the stored field type ambiguous
    // when `.value` is lowered in `user`.
    ok(&[
        ("base", "record Item { n: Nat }"),
        ("a", "import base;\nrecord Box { value: Item }"),
        ("b", "record Item { flag: Nat }"),
        (
            "user",
            "import a;\nimport base;\nimport b;\nfn read(w: a::Box) -> Nat { w.value.n }",
        ),
    ]);

    // The recursive form is the original motivating case. Match-arm
    // lowering reads `a`'s stored `tail: List<A>` while both `List`s are
    // visible in `user`; the self-reference must still mean `a::List`.
    ok(&[
        ("a", "inductive List<A> { Nil, Cons(head: A, tail: List<A>) }"),
        ("b", "inductive List<A> { Empty, Push(head: A, tail: List<A>) }"),
        (
            "user",
            "import a;\nimport b;\nfn step(n: Nat) -> Nat { Succ(n) }\n\
             fn len<A>(xs: a::List<A>) -> Nat {\n\
                 match xs { Nil => 0, Cons(h, t) => step(len(t)) }\n}",
        ),
    ]);
}

#[test]
fn stored_value_parameter_types_keep_their_declaration_module_scope() {
    ok(&[
        ("base", "record Item { n: Nat }"),
        ("a", "import base;\nrecord Holds(x: Item) { proof: x = x }"),
        ("b", "record Item { flag: Nat }"),
        (
            "user",
            "import a;\nimport base;\nimport b;\n\
             fn make() -> base::Item { base::Item { n: 0 } }\n\
             fn hold() -> a::Holds(make()) { a::Holds { proof: refl } }",
        ),
    ]);
}

#[test]
fn stored_forded_indices_keep_their_declaration_module_scope() {
    // Route 2b retains each constructor's result-index expression. Building
    // the family in `user` must resolve `bump` through `a`'s import, not
    // against the two `bump`s visible at the use site.
    ok(&[
        ("ops", "fn bump(n: Nat) -> Nat { Succ(n) }"),
        (
            "a",
            "import ops;\ninductive F : (n: Nat) -> Type {\n\
                 Z : F(0),\nS(n: Nat, t: F(n)) : F(bump(n)),\n}",
        ),
        ("b", "fn bump(n: Nat) -> Nat { n }"),
        (
            "user",
            "import a;\nimport ops;\nimport b;\nfn zero() -> a::F(0) { Z }",
        ),
    ]);
}

// ---------------------------------------------------------------------------
// The MetaPrograms slot index stays global: one template per slot across the
// whole program,
// and a second claim through an import is an error that names both modules.

const TEMPLATE: &str = "meta fn map_code(g: Ctx) for vec.map
    -> Code(g |- (A: Type<0>) -> (B: Type<0>) -> (f: A -> B) -> (k: Nat) -> (v: [A; k]) -> [B; k])
{
    code {
        fun (A: Type<0>) => fun (B: Type<0>) => fun (f: A -> B) => fun (k: Nat) =>
            match k as λ z => [A; z] -> [B; z] {
                Zero => fun (v: [A; 0]) => [],
                Succ(zk, ih) => fun (v: [A; Succ(zk)]) =>
                    cons(f(head(v)), ih(tail(v))),
            }
    }
}";

#[test]
fn a_template_declared_in_one_module_dispatches_in_another() {
    let e = ok(&[
        ("t", TEMPLATE),
        (
            "user",
            "import t;
             fn double(n: Nat) -> Nat { Succ(Succ(n)) }
             fn go(v: [Nat; 2]) -> [Nat; 2] { v.map(double) }",
        ),
    ]);
    let _ = e;
}

#[test]
fn two_modules_cannot_claim_one_slot() {
    let e = bad(&[("t", TEMPLATE), ("t2", TEMPLATE)]);
    assert!(e.contains("already elaborated by"), "{e}");
    assert!(e.contains("module `t`"), "the error must name the other module: {e}");
}

#[test]
fn a_match_arm_resolves_its_constructors_through_the_scrutinee() {
    // The free win of docs/language/modules-design.md §8: an arm never consults the
    // global constructor table, so two visible `None`s do not make an arm
    // ambiguous — the scrutinee's type already said which constructors exist.
    // The qualified spelling is accepted too, and only for the right type.
    ok(&[
        ("opt", OPT),
        ("opt2", "inductive Maybe<A> { None, Just(v: A) }"),
        (
            "user",
            "import opt;
             import opt2;
             fn get(o: Option<Nat>) -> Nat { match o { None => 0, Some(v) => v } }
             fn get2(o: Option<Nat>) -> Nat {
                 match o { Option::None => 0, Option::Some(v) => v }
             }
             theorem t(): get(Option::Some(4)) = 4 { refl }
             theorem u(): get2(Option::None) = 0 { refl }",
        ),
    ]);
}

#[test]
fn a_deep_pattern_resolves_a_constructor_through_its_column_type() {
    // The outer arm already identifies Option, and its field column identifies
    // Option again. A second visible `None`/`Some` must not make the inner
    // names into binders: that used to make the first `Some(None)` row match
    // every `Some`, silently shadowing `Some(Some(v))`.
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        ("chain", "inductive Chain { End, Next(rest: Chain) }"),
        ("stop", "inductive Stop { End }"),
        (
            "user",
            "import opt;
             import opt2;
             import chain;
             import stop;
             fn depth(o: Option<Option<Nat>>) -> Nat {
                 match o { None => 0, Some(None) => 1, Some(Some(v)) => v }
             }
             theorem empty(): depth(Some(None)) = 1 { refl }
             theorem nested(): depth(Some(Some(7))) = 7 { refl }

             // Type evidence only shrinks the candidate set. `None` at Nat
             // is still an ordinary binder despite both imported ctors.
             inductive Box { Box(value: Nat) }
             fn unbox(b: Box) -> Nat { match b { Box(None) => None } }
             theorem binder(): unbox(Box(8)) = 8 { refl }

             // A recursive child column carries the parent's own type.
             fn depth_chain(c: Chain) -> Nat {
                 match c { End => 0, Next(End) => 1, Next(Next(rest)) => 2 }
             }
             theorem recursive(): depth_chain(Next(Next(End))) = 2 { refl }",
        ),
    ]);
}

#[test]
fn an_arm_qualified_by_the_wrong_type_is_an_error() {
    let e = bad(&[
        ("opt", OPT),
        ("opt2", "inductive Maybe<A> { None, Just(v: A) }"),
        (
            "user",
            "import opt;\nimport opt2;
             fn get(o: Option<Nat>) -> Nat { match o { Maybe::None => 0, Some(v) => v } }",
        ),
    ]);
    assert!(e.contains("not a constructor of `Option`"), "{e}");
}

#[test]
fn an_argument_is_checking_position_exactly_when_its_parameter_type_is_concrete() {
    // The spelling a real file reaches for, and the boundary of the route,
    // pinned in both directions because the difference is not visible in the
    // source: a parameter at a **concrete** type checks its argument, so the
    // bare constructor is settled…
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;
             import opt2;
             fn mono(o: Option<Nat>) -> Nat { o.unwrap_or(9) }
             fn mono2(m: Maybe<Nat>) -> Nat { or_else(m, 8) }
             theorem a(): mono(None) = 9 { refl }
             theorem b(): mono2(None) = 8 { refl }",
        ),
    ]);
    // …and so is one whose type parameter a *later* argument pins: the bare
    // name waits for `9` (issues/nullary-ctor-argument-not-deferred.md) and is
    // then checked at `Option<Nat>`, the same route as `mono(None)`.
    ok(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;\nimport opt2;\ntheorem g(): unwrap_or(None, 9) = 9 { refl }",
        ),
    ]);
    // A type parameter nothing pins leaves no expected type to be evidence,
    // so invariant 1 applies unchanged: the argument is the only possible
    // *source* of the instantiation and cannot also be checked against it.
    let e = bad(&[
        ("opt", OPT),
        ("opt2", OPT2),
        (
            "user",
            "import opt;\nimport opt2;\nfn drop<A>(x: A) -> Nat { 0 }\nfn g() -> Nat { drop(None) }",
        ),
    ]);
    assert!(e.contains("ambiguous"), "{e}");
}

// Explicit reexports expose the same declaration, through a new visible path.
#[test]
fn selected_reexports_preserve_identity_and_do_not_publish_private_imports() {
    let origin = "record Box<A> { value: A } inductive Flag { On, Off } fn keep<A>(self b: Box<A>) -> A { b.value } fn hidden() -> Nat { 9 }";
    let facade = "import origin::{hidden}; export origin::{Box, Flag, keep};";
    ok(&[("origin", origin), ("facade", facade), ("client", r#"
        import facade; import origin;
        fn both<A>(b: origin::Box<A>) -> facade::Box<A> { b }
        theorem open<A>(x: A): facade::keep(Box(x)) = x { refl }
        theorem method<A>(x: A): Box(x).keep() = x { refl }
        fn flag() -> Flag { Flag::On }
        fn bare_flag() -> Flag { Off }
    "#)]);
    ok(&[("origin", origin), ("facade", facade), ("client", "import facade::{Box}; fn id<A>(b: Box<A>) -> A { b.keep() }")]);
    for body in ["hidden()", "facade::hidden()"] {
        let client = format!("import facade; fn bad() -> Nat {{ {body} }}");
        let error = bad(&[("origin", origin), ("facade", facade), ("client", &client)]);
        assert!(error.contains("hidden") || error.contains("origin"), "{error}");
    }
    // A facade's private import publishes no name, but its module is in the
    // client's closure, where a qualified name reaches it
    // (docs/language/modules-design.md §3.6).
    ok(&[("origin", origin), ("facade", facade), ("client", "import facade; fn reached() -> Nat { origin::hidden() }")]);
}

#[test]
fn reexport_diamonds_deduplicate_but_distinct_origins_remain_ambiguous() {
    let prefix = [("origin", "fn answer() -> Nat { 7 }"),
        ("left", "export origin::{answer};"), ("right", "export origin::{answer};"),
        ("facade", "export left::{answer}; export right::{answer};")];
    let mut mods = prefix.to_vec();
    mods.push(("client", "import facade::{answer}; import origin::{answer}; theorem same(): answer() = 7 { refl }"));
    ok(&mods);
    for imports in ["import facade; import other;", "import other; import facade;"] {
        let mut mods = prefix.to_vec();
        mods.push(("other", "fn answer() -> Nat { 8 }"));
        let client = format!("{imports} fn bad() -> Nat {{ answer() }}");
        mods.push(("client", &client));
        assert!(bad(&mods).contains("ambiguous"));
    }
    let error = bad(&[("a", A), ("b", B), ("facade", "export a::{f}; export b::{f};")]);
    assert!(error.contains("listed by two") || error.contains("conflicts"), "{error}");
    let error = bad(&[("a", A), ("facade", "export a::{f}; fn f() -> Nat { 3 }")]);
    assert!(error.contains("declared"), "{error}");
    assert!(bad(&[("a", A), ("facade", "export a::{missing};")]).contains("declares no"));
}

#[test]
fn reexports_retain_receiver_disambiguation_and_type_owned_members() {
    ok(&[("a", "record Box<A> { value: A } fn map<A,B>(self b: Box<A>, f: A -> B) -> Box<B> { Box(f(b.value)) } fn Box::get<A>(self b: Box<A>) -> A { b.value }"),
        ("b", "record Other<A> { value: A } fn map<A,B>(self b: Other<A>, f: A -> B) -> Other<B> { Other(f(b.value)) }"),
        ("facade", "export a::{Box, map, Box::get};"),
        ("client", "import facade; import b; theorem mapped(): Box(2).map(Succ).get() = 3 { refl } theorem qualified(): facade::Box::get(Box(2)) = 2 { refl }")]);
}

#[test]
fn export_syntax_requires_a_list_and_the_import_header() {
    let file = parse_file("export a::{Box, Box::get};").unwrap();
    let heather_syntax::Item::Import(item) = &file.items[0] else { panic!("export dependency") };
    assert!(item.reexport);
    for src in ["export a;", "export a::{};", "export a::{*};", "fn f() -> Nat { 0 } export a::{f};", "assuming n: Nat { export a::{f}; }"] {
        assert!(parse_file(src).is_err(), "{src}");
    }
    // The keyword stays contextual at declaration names.
    parse_file("fn export() -> Nat { 0 }").unwrap();
}

#[test]
fn reexport_images_preserve_aliases_and_proof_provenance_without_new_bindings() {
    use heather_elab::{ModuleDelta, ModuleDependencyIdentity, ModuleImageLimits};
    let mut e = ok(&[("origin", "axiom assumed(n: Nat): n = n; theorem proved(n: Nat): n = n { assumed(n) }")]);
    let prefix = e.semantic_image();
    let psi = e.psi().clone();
    let identity = ModuleDependencyIdentity::new(vec![[7;32]]);
    let delta = e.elab_module_delta("facade", "export origin::{proved};", identity.clone()).unwrap();
    assert_eq!(delta.binding_count(), 0);
    let bytes = delta.to_image_bytes();
    let decoded = ModuleDelta::from_image_bytes(&bytes, psi, ModuleImageLimits::default()).unwrap();
    let mut replay = prefix.elaborator();
    replay.replay_module_delta(&decoded, &identity).unwrap();
    replay.elab_module_source("client", "import facade; theorem use_it(n: Nat): n = n { proved(n) }").unwrap();
    let audit = replay.axiom_report("client::use_it").unwrap();
    assert_eq!(audit.axioms[0].path, ["client::use_it", "origin::proved", "origin::assumed"]);
    assert!(replay.elab_module_source("bad", "import facade; theorem falsehood(): 0 = 1 { proved(0) }").is_err());
}

#[test]
fn reflection_in_a_named_module_scope_preserves_visibility_and_import_choices() {
    let e = ok(&[
        ("a", "fn f(n: Nat) -> Nat { n }"),
        ("b", "fn f(n: Nat) -> Nat { Succ(n) }"),
        ("chosen", "import a; import b::{f};"),
        ("ambiguous", "import a; import b;"),
        ("unrelated", "fn f(n: Nat) -> Nat { 0 }"),
    ]);
    let body = |module: &str, name: &str| e.with_module_scope(module, |e| e.qualified_global(name)).unwrap();
    let a = body("a", "f").unwrap();
    let b = body("b", "f").unwrap();
    assert_ne!(a, b);
    assert_eq!(body("a", "a::f").unwrap(), a);
    assert_eq!(body("chosen", "f").unwrap(), b);
    assert!(body("a", "b::f").is_none(), "qualified names still require an import");
    assert!(body("ambiguous", "f").is_none(), "bare names remain ambiguous");
    assert!(e.with_module_scope("missing", |_| panic!("an unknown scope must not run the callback")).is_err());
    assert!(e.qualified_global("a::f").is_none(), "the caller's imports must not change");
}

#[test]
fn named_reflection_scopes_nest_and_restore_on_error_and_panic() {
    let e = ok(&[
        ("a", "fn f(n: Nat) -> Nat { n }"),
        ("b", "fn f(n: Nat) -> Nat { Succ(n) }"),
        ("unrelated", "fn f(n: Nat) -> Nat { 0 }"),
    ]);
    let body = |e: &heather_elab::Elaborator| e.qualified_global("f").unwrap();
    let original = body(&e);
    e.with_module_scope("a", |e| {
        let a = body(e);
        let b = e.with_module_scope("b", body).unwrap();
        assert_ne!(a, b);
        assert_eq!(body(e), a);
        assert!(e.with_module_scope("b", |e| e.qualified_global("missing")).unwrap().is_none());
        assert_eq!(body(e), a);
    }).unwrap();
    assert_eq!(body(&e), original);
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        e.with_module_scope("a", |_| panic!("scope restoration probe")).unwrap();
    }));
    assert!(panic.is_err());
    assert_eq!(body(&e), original);
}

#[test]
fn hierarchical_module_paths_full_leaf_and_alias_qualifiers() {
    let sub_a = "record Box { v: Nat }\nfn Box::bump(self b: Box) -> Nat { Succ(b.v) }\nfn val() -> Nat { 1 }";
    let sub_b = "fn val() -> Nat { 2 }\nfn only_b() -> Nat { 9 }";
    // Full path (`pkg::sub::val`), leaf short qualifier (`sub::val`, `sub::Box::bump`),
    // and bare unambiguous names all work on a direct import.
    ok(&[
        ("pkg/sub", sub_a),
        (
            "user",
            "import pkg::sub;\n\
             theorem t1(): pkg::sub::val() = 1 { refl }\n\
             theorem t2(): sub::val() = 1 { refl }\n\
             theorem t3(): pkg::sub::Box::bump(Box(3)) = 4 { refl }\n\
             theorem t4(): sub::Box::bump(Box(3)) = 4 { refl }\n\
             theorem t5(): val() = 1 { refl }",
        ),
    ]);
    // Deep nested module paths (`a::b::c`) and `as` aliases: explicit `as`
    // replaces the default leaf qualifier.
    ok(&[
        ("a/b/c", sub_a),
        (
            "user",
            "import a::b::c as my_c;\n\
             theorem t1(): a::b::c::val() = 1 { refl }\n\
             theorem t2(): my_c::val() = 1 { refl }\n\
             theorem t3(): my_c::Box::bump(Box(5)) = 6 { refl }",
        ),
    ]);
    // Once aliased with `as my_c`, the old leaf `c::val` is no longer bound.
    let e = bad(&[
        ("a/b/c", sub_a),
        ("user", "import a::b::c as my_c;\ntheorem t(): c::val() = 1 { refl }"),
    ]);
    assert!(e.contains("neither an imported module"), "{e}");

    // Leaf collision between two direct imports (`a::sound` and `b::sound`):
    // full paths work, short `sound::val` is ambiguous, and `as` disambiguates cleanly.
    ok(&[
        ("a/sound", sub_a),
        ("b/sound", sub_b),
        (
            "user",
            "import a::sound;\nimport b::sound;\n\
             theorem t1(): a::sound::val() = 1 { refl }\n\
             theorem t2(): b::sound::val() = 2 { refl }\n\
             theorem t3(): only_b() = 9 { refl }",
        ),
    ]);
    let e = bad(&[
        ("a/sound", sub_a),
        ("b/sound", sub_b),
        ("user", "import a::sound;\nimport b::sound;\ntheorem t(): sound::val() = 1 { refl }"),
    ]);
    assert!(e.contains("ambiguous") && e.contains("a::sound") && e.contains("b::sound"), "{e}");

    ok(&[
        ("a/sound", sub_a),
        ("b/sound", sub_b),
        (
            "user",
            "import a::sound as a_sound;\nimport b::sound;\n\
             theorem t1(): a_sound::val() = 1 { refl }\n\
             theorem t2(): sound::val() = 2 { refl }",
        ),
    ]);

    // Duplicate explicit `as` alias is refused at import time.
    let e = bad(&[
        ("a/sound", sub_a),
        ("b/sound", sub_b),
        ("user", "import a::sound as s;\nimport b::sound as s;\ntheorem t(): 0 = 0 { refl }"),
    ]);
    assert!(e.contains("qualifier alias `s`"), "{e}");
}

#[test]
fn hierarchical_module_closure_uses_full_path_without_leaking_leaf() {
    let leaf = "fn secret() -> Nat { 42 }";
    let mid = "import pkg::sub;\nfn via() -> Nat { sub::secret() }";
    // Transitively reached module is visible by full path (`pkg::sub::secret`)...
    ok(&[
        ("pkg/sub", leaf),
        ("mid", mid),
        ("user", "import mid;\ntheorem t(): pkg::sub::secret() = 42 { refl }"),
    ]);
    // ...but its bare leaf (`sub::secret`) does NOT leak transitively.
    let e = bad(&[
        ("pkg/sub", leaf),
        ("mid", mid),
        ("user", "import mid;\ntheorem t(): sub::secret() = 42 { refl }"),
    ]);
    assert!(e.contains("neither an imported module"), "{e}");
}

#[test]
fn hierarchical_module_reexports_and_written_paths() {
    let sub = "fn helper() -> Nat { 7 }\nrecord Tag { n: Nat }";
    let facade = "export import pkg::sub;";
    ok(&[
        ("pkg/sub", sub),
        ("pkg", facade),
        (
            "client",
            "import pkg;\n\
             theorem t1(): helper() = 7 { refl }\n\
             theorem t2(): pkg::helper() = 7 { refl }\n\
             theorem t3(): pkg::sub::helper() = 7 { refl }\n\
             theorem t4(): Tag(3).n = 3 { refl }",
        ),
    ]);
    // Written path without an `import` puts `pkg/sub` in `scope.paths` (qualified-only).
    ok(&[
        ("pkg/sub", sub),
        ("client", "theorem t(): pkg::sub::helper() = 7 { refl }"),
    ]);

    // Surface-facing spellings (`qualified_global`, `axiom_report`) spell `::`,
    // never the internal `/` separator.
    let e = ok(&[
        ("pkg/sub", "axiom base(n: Nat): n = n;\ntheorem wrapped(n: Nat): n = n { base(n) }"),
        ("client", "import pkg::sub;\ntheorem use_it(n: Nat): n = n { sub::wrapped(n) }"),
    ]);
    assert_eq!(e.qualified_global("sub::wrapped").as_deref(), Some("pkg::sub::wrapped"));
    let report = e.axiom_report("use_it").unwrap();
    assert_eq!(report.axioms[0].axiom, "pkg::sub::base");
    assert_eq!(report.axioms[0].path, ["client::use_it", "pkg::sub::wrapped", "pkg::sub::base"]);
}

/// Declaration-level (`priv`, `pkg`) and submodule-level (`pkg module;`)
/// visibility (`issues/package-internal-visibility.md`):
/// - `priv` is visible only in the declaring module;
/// - `pkg` is visible across `<pkg>` and `<pkg>/*`, hidden outside `<pkg>`;
/// - `pkg module;` forbids external imports and written paths while allowing
///   `<pkg>` to re-export chosen public items through its facade;
/// - neither `priv` nor `pkg` leaks into `export import`, closure members, or
///   causes ambiguity with an external module's own names;
/// - visibility survives `.hmi` delta replay and changes interface hashes.
#[test]
fn package_and_private_visibility_enforced_across_boundaries() {
    let internal = "\
        pkg module;\n\
        priv fn secret() -> Nat { 2 }\n\
        pkg fn shared_step(n: Nat) -> Nat { Succ(n) }\n\
        record Boxed { n: Nat }\n\
        fn Boxed::get(self b: Boxed) -> Nat { b.n }\n\
        pkg fn Boxed::bump(self b: Boxed) -> Nat { Succ(b.n) }\n\
        priv fn Boxed::hidden(self b: Boxed) -> Nat { b.n }\n\
        fn make(n: Nat) -> Boxed { Boxed(shared_step(n)) }\n\
        fn use_secret() -> Nat { secret() }\n\
        priv fn collide() -> Nat { 99 }\n\
        pkg fn pkg_collide() -> Nat { 88 }\n";

    let sibling = "\
        import pkg::internal::{shared_step};\n\
        theorem t_pkg(): shared_step(3) = 4 { refl }\n\
        theorem t_member(): make(1).bump() = 3 { refl }\n";

    let facade = "\
        export import pkg::internal;\n\
        theorem t_root(): shared_step(4) = 5 { refl }\n";

    // Inside the package: sibling and root see `pkg` items & `pkg` members,
    // and `export import pkg::internal;` re-exports ONLY public items.
    ok(&[
        ("pkg/internal", internal),
        ("pkg/sibling", sibling),
        ("pkg", facade),
        (
            "client",
            "import pkg;\n\
             fn collide() -> Nat { 1 }\n\
             fn pkg_collide() -> Nat { 2 }\n\
             theorem t_pub(): make(3).get() = 4 { refl }\n\
             theorem t_secret_unfolds(): use_secret() = 2 { refl }\n\
             theorem t_no_ambig(): collide() = 1 { refl }\n\
             theorem t_no_ambig2(): pkg_collide() = 2 { refl }\n",
        ),
    ]);

    // `priv` is inaccessible even from a sibling in the same package (bare, qualified, listed, member).
    for (label, bad_src, needle) in [
        ("priv bare in sibling", "import pkg::internal;\nfn f() -> Nat { secret() }", "`priv`"),
        ("priv qual in sibling", "import pkg::internal;\nfn f() -> Nat { internal::secret() }", "`priv`"),
        ("priv listed in sibling", "import pkg::internal::{secret};\nfn f() -> Nat { 0 }", "`priv`"),
        ("priv member in sibling", "import pkg::internal;\nfn f() -> Nat { make(1).hidden() }", "`priv`"),
        ("priv export in root", "export pkg::internal::{secret};\n", "cannot export `secret`"),
        ("pkg export in root", "export pkg::internal::{shared_step};\n", "cannot export `shared_step`"),
    ] {
        let err = run(&[("pkg/internal", internal), ("pkg/sibling", bad_src)])
            .err()
            .unwrap_or_else(|| panic!("{label}: expected failure"));
        assert!(
            err.contains(needle),
            "{label}: expected `{needle}` in `{err}`"
        );
    }

    // Outside the package: `pkg` items and `pkg` members are inaccessible,
    // and `pkg module;` cannot be imported or reached via written path.
    for (label, bad_src, needle) in [
        ("pkg module direct import", "import pkg::internal;\nfn f() -> Nat { 0 }", "`pkg`-private to package `pkg`"),
        ("pkg module written path", "fn f() -> Nat { pkg::internal::use_secret() }", "`pkg`-private to package `pkg`"),
        ("pkg module qualified via facade closure", "import pkg;\nfn f() -> Nat { pkg::internal::use_secret() }", "`pkg`-private to package `pkg`"),
        ("pkg member via facade", "import pkg;\nfn f() -> Nat { make(1).bump() }", "`pkg`-private to package `pkg`"),
        ("pkg fn not reexported by export import", "import pkg;\nfn f() -> Nat { shared_step(1) }", "unbound name `shared_step`"),
    ] {
        let err = run(&[("pkg/internal", internal), ("pkg", facade), ("client", bad_src)])
            .err()
            .unwrap_or_else(|| panic!("{label}: expected failure"));
        assert!(
            err.contains(needle),
            "{label}: expected `{needle}` in `{err}`"
        );
    }

    // Non-`pkg module;` submodule with `pkg fn`: external clients CAN import the
    // module for its public API, while `pkg fn` stays blocked (bare, qualified, listed).
    let open_sub = "pkg fn helper() -> Nat { 7 }\nfn public_api() -> Nat { helper() }\n";
    ok(&[
        ("pkg/open", open_sub),
        ("client", "import pkg::open;\ntheorem t(): public_api() = 7 { refl }\n"),
    ]);
    for (label, bad_src) in [
        ("pkg bare outside", "import pkg::open;\nfn f() -> Nat { helper() }"),
        ("pkg qual outside", "import pkg::open;\nfn f() -> Nat { open::helper() }"),
        ("pkg full qual outside", "import pkg::open;\nfn f() -> Nat { pkg::open::helper() }"),
        ("pkg listed outside", "import pkg::open::{helper};\nfn f() -> Nat { 0 }"),
    ] {
        let err = run(&[("pkg/open", open_sub), ("client", bad_src)])
            .err()
            .unwrap_or_else(|| panic!("{label}: expected failure"));
        assert!(
            err.contains("`pkg`-private to package `pkg`"),
            "{label}: `{err}`"
        );
    }

    // Visibility survives ModuleDelta image round-trip AND changes interface hash.
    let mut e1 = Elaborator::with_prelude().unwrap();
    let d_pub = e1.check_module_delta("pkg/m", "fn f() -> Nat { 1 }\n", Default::default()).unwrap();
    let mut e2 = Elaborator::with_prelude().unwrap();
    let d_priv = e2.check_module_delta("pkg/m", "priv fn f() -> Nat { 1 }\n", Default::default()).unwrap();
    let mut e3 = Elaborator::with_prelude().unwrap();
    let d_pkg_mod = e3.check_module_delta("pkg/m", "pkg module;\nfn f() -> Nat { 1 }\n", Default::default()).unwrap();
    assert_ne!(d_pub.to_interface_bytes(), d_priv.to_interface_bytes());
    assert_ne!(d_pub.to_interface_bytes(), d_pkg_mod.to_interface_bytes());

    let (bytes, _) = d_priv.to_image();
    let mut replayed = Elaborator::with_prelude().unwrap();
    let decoded = heather_elab::ModuleDelta::from_image_bytes(
        &bytes,
        replayed.psi().clone(),
        heather_elab::ModuleImageLimits::default(),
    )
    .unwrap();
    replayed.replay_module_delta(&decoded, &Default::default()).unwrap();
    let err_after_replay = replayed
        .check_module_source("client", "import pkg::m;\nfn g() -> Nat { f() }\n");
    let msgs: Vec<String> = err_after_replay.iter().map(|e| e.to_string()).collect();
    assert!(msgs.iter().any(|m| m.contains("`priv`")), "{msgs:?}");
}

#[test]
fn relative_self_and_super_imports_and_qualified_paths_resolve() {
    // Deep package hierarchy: `pkg` -> `pkg/a` -> `pkg/a/b`, plus sibling `pkg/a/sib`, `pkg/util`.
    ok(&[
        ("pkg/util", "fn u() -> Nat { 10 }\n"),
        ("pkg/a/sib", "fn s() -> Nat { 2 }\n"),
        ("pkg/a/b", "import super::sib;\nimport super::super::util as u_mod;\nfn b_val() -> Nat { Succ(sib::s()) }\nfn b_util() -> Nat { u_mod::u() }\nfn local_x() -> Nat { 4 }\ntheorem self_qual(): self::local_x() = 4 { refl }\ntheorem super_sib_qual(): super::sib::s() = 2 { refl }\n"),
        ("pkg/a", "export import self::b;\nfn a_val() -> Nat { b_val() }\n"),
        ("pkg/a/child", "import super;\ntheorem from_parent(): a::a_val() = 3 { refl }\ntheorem via_super_qual(): super::a_val() = 3 { refl }\n"),
        ("pkg", "export import self::a;\nexport self::util::{u};\ntheorem root_ok(): a_val() = 3 { refl }\ntheorem root_self_qual(): self::a::a_val() = 3 { refl }\n"),
        ("client", "import pkg;\ntheorem c1(): a_val() = 3 { refl }\ntheorem c2(): u() = 10 { refl }\n"),
    ]);

    // `super` from a top-level module is refused.
    let err_top = run(&[("pkg", "import super;\nfn f() -> Nat { 0 }\n")]).err().unwrap();
    assert!(err_top.contains("cannot use `super` from top-level module"), "{err_top}");

    // Too many `super::` segments above package root is refused.
    let err_deep = run(&[
        ("pkg/a", "import super::super::util;\nfn f() -> Nat { 0 }\n"),
    ])
    .err()
    .unwrap();
    assert!(err_deep.contains("too many `super::` segments above package root `pkg`"), "{err_deep}");

    // Duplicate detection recognizes canonical equivalence between full and relative imports.
    let err_dup = run(&[
        ("pkg/sib", "fn s() -> Nat { 1 }\n"),
        ("pkg/cur", "import pkg::sib;\nimport super::sib;\nfn f() -> Nat { 0 }\n"),
    ])
    .err()
    .unwrap();
    assert!(err_dup.contains("imported twice"), "{err_dup}");
}

