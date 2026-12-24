//! A program means what it says, or it is refused.
mod programs;
use programs::{check, check_files, wrong_refusals};

/// A declaration's own name never means another one that has the same name.
#[test]
fn a_name_in_its_own_definition_is_itself() {
    let library = "import std::core; import std::num; import std::data;\n";
    let itself = "is the function that is being declared here, and nothing shows that the recursion ends.";
    let same = "`n` doesn't get smaller at each call (omega: counterexample to n < n [n = 0]). If another number does, write it after the type, as in `decreases n`";
    // The library has a `half` too, and this computed `half(9) = 3`.
    wrong_refusals("own-name", library, &[
        ("fn half(n: Nat) → Nat { if 1 < n { half(n) } else { 0 } }", &format!(":2:36: error: `half` {itself} `n` doesn't get smaller at each call (omega: counterexample to n < n [n = 2]). \
            If another number does, write it after the type, as in `decreases n`. For the one that was there before, write `std::num::nat::half`\n")),
        ("fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(n) }) }", &format!(":2:61: error: `sum` {itself}")),
        ("namespace T { fn half(n: Nat) → Nat { half(n) } }", &format!("`half` {itself} {same}. For the one")),
        ("fn T::half(n: Nat) → Nat { half(n) }", &format!("`half` {itself} {same}. For the one")),
        ("fn T::half(n: Nat) → Nat { T::half(n) }", &format!(" {itself} {same}. For the one")),
        ("fn step(n: Nat) → Nat { n + 1 } fn T::step(n: Nat) → Nat { step(n) }", &format!(":2:60: error: `step` {itself} {same}\n")),
        ("fn Nat::half(n: Nat) → Nat { if 1 < n { (n - 2).half() } else { 0 } }", &format!("`Nat::half` {itself} A number gets smaller at each call. Write it after the type: `decreases n`\n")),
        ("fn half(n: Nat) → Nat { let mut i = 0; while i < n decreasing n - i { i = half(i) + 1; } i }", "while decrease proof failed: omega: counterexample to n - (half(i) + 1) < n - i ["),
        ("fn Some(n: Nat) → Option<Nat> { Some(n) }", &format!("`Some` {itself} {same}. For the one that was there before, write `std::core::option::Some`\n")),
        ("fn Option::Some(n: Nat) → Option<Nat> { Option::Some(n) }", &format!("`Some` {itself} {same}")),
        ("fn half(n: Nat, h: half(n) = 0) → Nat { n }", ":2:20: error: `half` is being declared here, so it can't be part of its own type. For the one that was there before, write `std::num::nat::half`\n"),
        ("axiom half(n: Nat): half(n) = n;", "`half` is being declared here, so it can't be part of its own type"),
        ("theorem half_le(n: Nat): n ≤ n { half_le(n) }", &format!("`half_le` is the theorem that is being declared here, and nothing shows that the recursion ends. {same}. For the one that was there before, write `std::num::nat::half_le`\n")),
        ("theorem omega(n: Nat): n ≤ n { omega() }", "`omega` is the theorem that is being declared here"),
        ("theorem same(n: Nat): n = n + 0 { by rw(same(n)) }", "`same` is the theorem that is being declared here"),
    ]);
    for (ok, text) in check("own-name-control", &[
        "fn half(n: Nat) → Nat { if 1 < n { half(n - 2) + 1 } else { 0 } } theorem four: half(9) = 4 { Refl() }",
        "fn T::half(n: Nat) → Nat { match n { Succ(Succ(k)) => T::half(k), _ => 7 } } theorem seven: T::half(9) = 7 { Refl() }",
        "fn T::half(n: Nat) → Nat decreases n { if 1 < n { T::half(n - 2) } else { 7 } } theorem seven: T::half(9) = 7 { Refl() }",
        "fn half(n: Nat) → Nat decreases n { if 1 < n { half(n - 2) + 1 } else { 0 } } theorem four: half(9) = 4 { Refl() }",
        "fn half(n: Nat) → Nat { match n { Succ(Succ(k)) => half(k), _ => 7 } } theorem seven: half(9) = 7 { Refl() }",
        "fn T::half(n: Nat) → Nat { std::num::nat::half(n) } theorem four: T::half(9) = 4 { Refl() }",
        "fn Some(n: Nat) → Option<Nat> { Option::Some(n) }",
        // A parameter hides the function.
        "fn half(half: Nat → Nat) → Nat { half(3) } theorem three: half(λ n => n) = 3 { Refl() }",
    ].map(|source| format!("{library}{source}\n"))) { assert!(ok, "{text}"); }
}

/// What the last file of each project says. The others are `a.hthr`, `b.hthr`
/// and so on, and an empty text means that it checks.
fn wrong_projects(name: &str, shared: &[&str], last: &[(&str, &str)]) {
    let wrong: Vec<_> = last.iter().enumerate().filter_map(|(i, (source, why))| {
        let files: Vec<_> = shared.iter().chain([source]).map(|text| format!("import std::core;\nimport std::num;\n{text}\n")).collect();
        let (ok, text) = check_files(&format!("{name}-{i}"), &files);
        let right = if why.is_empty() { ok } else { !ok && text.contains(why) };
        (!right).then(|| format!("{source}\nexpected `{why}` in\n{text}"))
    }).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// `priv` on an instance or an operator hides more than the name.
#[test]
fn what_is_private_serves_its_own_module_only() {
    let a = "class C<A> { c: A → Nat }
        priv inst fn hidden() → C<Nat> { C { c: λ x => 7 } }
        fn use<A: C>(a: A) → Nat { A.c(a) }
        fn seven() → Nat { use(3) }
        fn given(n: Nat := use(3)) → Nat { n }
        theorem used(): use(3) = 7 { Refl() }
        struct V { x: Nat }
        priv fn grow as ^(a: V, b: Nat) → V { V { x: a.x + b } }
        theorem grown(a: V): a ^ 3 = grow(a, 3) { Refl() }
        priv class Plus<A> { plus as +: A → A → A }
        inst fn plus_v() → Plus<V> { Plus { plus: λ x y => V { x: x.x + y.x } } }
        theorem added(a: V): (a + a).x = a.x + a.x { Refl() }
        class Seq<A> { seq: A → A → A }
        inst fn seq_nat() → Seq<Nat> { Seq { seq: λ x y => 5 } }
        priv designation ≫ := Seq::seq;
        fn joined(n: Nat := 1 ≫ 2) → Nat { n }
        theorem linked(): (1 ≫ 2) = 5 { Refl() }";
    let hidden = "there is no instance of `C<Nat>`";
    let why = "There is one in `a`, but it is private to that module";
    // `b` passes on what `a` has.
    wrong_projects("private", &[a, "export import a;"], &[
        ("import a; fn t() → Nat { use(3) }", hidden),
        ("import a; fn t() → Nat { use(3) }", why),
        ("import b; fn t() → Nat { use(3) }", why),
        ("import a; fn t(a: V) → V { a ^ 3 }", "`^` needs a type with an instance of `Semiring`"),
        ("import b; fn t(a: V) → V { a ^ 3 }", "`^` needs a type with an instance of `Semiring`"),
        ("import a; fn t(a: V) → V { a + a }", "`+` has no meaning on `V`"),
        ("import a; fn t() → Nat { 1 ≫ 2 }", ":3:26: error: unsupported expression"),
        ("import a; fn t() → Nat { hidden.c(3) }", "name `hidden` is private"),
        // Its public functions still use what is private.
        ("import a; theorem t(): given() = seven() { Refl() }", ""),
        ("import a; theorem t(): joined() = 5 { Refl() }", ""),
        // An importer can have its own.
        ("import a; inst fn mine() → C<Nat> { C { c: λ x => 1 } } theorem t(): use(3) = 1 { Refl() } theorem u(): given() = seven() { Refl() }", ""),
        ("import a; fn wide as ^(a: V, b: Nat) → V { a } theorem t(a: V): a ^ 3 = a { Refl() }", ""),
    ]);
    let public = a.replace("priv ", "");
    wrong_projects("public", &[&public, "export import a;"], &[
        ("import b; theorem t(): use(3) = 7 { Refl() }", ""),
        ("import b; theorem t(a: V): (a ^ 3).x = a.x + 3 { Refl() }", ""),
        ("import b; theorem t(a: V): (a + a).x = a.x + a.x { Refl() }", ""),
        ("import b; theorem t(): (1 ≫ 2) = 5 { Refl() }", ""),
    ]);
}

/// A module has its own instances and those of its imports. `u` stays 7 beside
/// a module with another instance, also when an importer has a mistake. That
/// used to load all imports a second time, where `u` was 9.
#[test]
fn instances_come_from_the_imports_only() {
    wrong_projects("instances", &[
        "class C<A> { c: A → Nat } inst fn seven() → C<Nat> { C { c: λ x => 7 } } fn use<A: C>(a: A) → Nat { A.c(a) }",
        "import a; inst fn nine() → C<Nat> { C { c: λ x => 9 } }",
        "import a; fn u() → Nat { use(3) }",
        "import b; import c;",
    ], &[
        ("import a; import c; import d; theorem t(): u() = 7 { Refl() }", ""),
        ("import a; import c; theorem t(): use(3) = 7 { Refl() }", ""),
        ("import a; import d; theorem t(): use(3) = 9 { Refl() }", ""),
        ("import d; theorem t(): 0 = 1 { Refl() }", ":3:32: error: `Refl()` proves an equality only when"),
    ]);
}

/// A rule of a tactic is private with its theorem, or by itself.
#[test]
fn a_private_rule_serves_its_own_module_only() {
    let rules = |line: &str, theorem: &str| format!("import std::tactic;
        fn size(n: Nat) → Nat {{ match n {{ Zero => 0, Succ(k) => Succ(Succ(size(k))) }} }}
        {theorem}theorem size_even(n: Nat): size(n) = 2 * n {{ match n {{
            Zero => {{ have h: size(0) = 0 := Refl(); by omega }},
            Succ(k) => {{ have ih: size(k) = 2 * k := size_even(k); have h: size(Succ(k)) = Succ(Succ(size(k))) := Refl(); by omega }}
        }} }}
        {line}register omega size_even;
        theorem here(n: Nat): size(n) ≤ 3 * n {{ by omega }}");
    let last = "import a; import std::tactic; theorem t(n: Nat): size(n) ≤ 3 * n { by omega }";
    wrong_projects("rule", &[&rules("", "")], &[(last, "")]);
    let alone = "omega: counterexample to size(n) <= 3 * n";
    wrong_projects("private-line", &[&rules("priv ", "")], &[(last, alone)]);
    wrong_projects("private-theorem", &[&rules("", "priv ")], &[(last, alone)]);
}

/// The default of an argument means the same for importers.
#[test]
fn a_default_means_what_it_meant_in_its_module() {
    let a = "class C<A> { c: A → Nat }
        inst fn seven() → C<Nat> { C { c: λ x => 7 } }
        fn use<A: C>(a: A) → Nat { A.c(a) }
        class K<A> { op: A → A → A }
        inst fn k() → K<Nat> { K { op: λ x y => 5 } }";
    // Others have another instance, and another meaning of `+`.
    let b = "import a; inst fn nine() → C<Nat> { C { c: λ x => 9 } }";
    let c = "import a; fn first(n: Nat := use(3)) → Nat { n } fn early(n: Nat := 1 + 2) → Nat { n }
        designation + := K::op; fn late(n: Nat := 1 + 2) → Nat { n }";
    let all = "import a; import b; import c;";
    wrong_projects("defaults", &[a, b, c], &[
        (&format!("{all} theorem t(): first() = 7 {{ Refl() }}"), ""),
        (&format!("{all} theorem t(): first() = 9 {{ Refl() }}"), "`Refl()` proves an equality only when"),
        (&format!("{all} theorem t(): early() = 3 {{ Refl() }}"), ""),
        (&format!("{all} theorem t(): late() = 5 {{ Refl() }}"), ""),
        // This was accepted.
        (&format!("{all} theorem t(): late() = 3 {{ Refl() }}"), "`Refl()` proves an equality only when"),
        (&format!("{all} theorem t(): use(3) = 9 {{ Refl() }}"), ""),
    ]);
}

/// Two classes with one name can both be linked to `+`. The first one was taken.
#[test]
fn an_operator_has_one_meaning() {
    let link = |v: u8| format!("class K<A> {{ op: A → A → A }} inst fn k() → K<Nat> {{ K {{ op: λ x y => {v} }} }} designation + := K::op;");
    wrong_projects("two-links", &[&link(5), &link(6)], &[
        ("import a; theorem t(): (1 + 2) = 5 { Refl() }", ""),
        ("import b; theorem t(): (1 + 2) = 6 { Refl() }", ""),
        ("import a; import b; theorem t(): (1 + 2) = 5 { Refl() }", "imported modules give `+` two meanings, `a::K::op` and `b::K::op`"),
    ]);
}

/// An importer finds a declaration by its full name. A function could have the
/// name of a field, and then a theorem about the field was one about the
/// function: `bad(): 3 = 4 { four() }` checked in a file that imports this.
#[test]
fn no_two_declarations_have_one_name() {
    let four = "struct P { x: Nat } fn P::x(p: P) → Nat { 3 } theorem four(): (P { x: 4 }).x = 4 { Refl() }";
    wrong_projects("field-name", &[four], &[("import a; theorem bad(): 3 = 4 { four() }", "a.hthr:3:27: error: `P` has a field `x`, so nothing else can be called `P::x`")]);
    // This checked alone, and then no file could import it.
    let counting = "class Judge<J, A> { before: &mut J → A → Bool }
        struct Good<J: Judge<Nat>>(spent: J → Nat) { each: ∀ j: J, spent(j) = spent(j) }
        struct Counting<J> { judge: J, asked: Nat }
        inst fn Counting::judge<J: Judge<Nat>>() → Judge<Counting<J>, Nat> {
            Judge::mk(λ c x => { let answer = J.before(c.judge, x); (answer.fst, Counting { judge: answer.snd, asked: Succ(c.asked) }) })
        }
        theorem Counting::good<J: Judge<Nat>>(): Good::<Counting<J>>(λ c => c.asked) { Good { each: λ c => Refl() } }";
    wrong_refusals("one-name", "import std::core; import std::num;\n", &[
        (counting, ":5:27: error: `Counting` has a field `judge`, so nothing else can be called `Counting::judge`\n"),
        ("struct P { x: Nat } namespace P { theorem x: 3 = 3 { Refl() } }", "`P` has a field `x`, so nothing else can be called `P::x`\n"),
        ("coinductive P { x: Nat } fn P::x(n: Nat) → Nat { n }", "`P` has a field `x`, so nothing else can be called `P::x`\n"),
        ("class B<A> { u: A } class T<A> extends B<A> { v: A } fn T::B(n: Nat) → Nat { n }", "`T` has a field `B`, so nothing else can be called `T::B`\n"),
        ("fn P::x(n: Nat) → Nat { n } struct P { x: Nat }", ":2:36: error: `P::x` is already declared in this module, and `P` would have a part with that name\n"),
        ("inductive T { A, B(t: T) } fn T::rec(t: T) → T { t }", "`T::rec` is the recursion that comes with `T`, so nothing else can have this name\n"),
        ("struct P { mk: Nat }", ":2:12: error: every type has a `mk` of its own already. Choose another name than `mk`\n"),
        ("inductive rec { A } inductive P { rec }", ":2:35: error: every type has a `rec` of its own already. Choose another name than `rec`\n"),
    ]);
    let renamed = counting.replace("fn Counting::judge<", "fn Counting::judges<");
    wrong_projects("other-name", &[&renamed], &[("import a; theorem used<J: Judge<Nat>>(): Good::<Counting<J>>(λ c => c.asked) { Counting::good() }", "")]);
}
