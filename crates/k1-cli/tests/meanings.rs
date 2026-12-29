//! A program means what it says, or it is refused.
mod programs;
use programs::{check, check_files, wrong_refusals};

/// A declaration's own name never means another one that has the same name.
#[test]
fn a_name_in_its_own_definition_is_itself() {
    let library = "import std::core; import std::num; import std::data;\n";
    let itself = "is the function that is being declared here, and nothing shows that the recursion ends.";
    let same = "`n` doesn't get smaller at each call (omega: counterexample to n < n [n = 0]). If another number does, write it after the type, as in `decreases n`";
    // The library has an `id_nat` too, and this once meant that one.
    wrong_refusals("own-name", library, &[
        ("fn id_nat(n: Nat) → Nat { if 1 < n { id_nat(n) } else { 0 } }", &format!(":2:38: error: `id_nat` {itself} `n` doesn't get smaller at each call (omega: counterexample to n < n [n = 2]). \
            If another number does, write it after the type, as in `decreases n`. For the one that was there before, write `std::num::bounded::id_nat`\n")),
        ("fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(n) }) }", &format!(":2:61: error: `sum` {itself}")),
        ("namespace T { fn id_nat(n: Nat) → Nat { id_nat(n) } }", &format!("`id_nat` {itself} {same}. For the one")),
        ("fn T::id_nat(n: Nat) → Nat { id_nat(n) }", &format!("`id_nat` {itself} {same}. For the one")),
        ("fn T::id_nat(n: Nat) → Nat { T::id_nat(n) }", &format!(" {itself} {same}. For the one")),
        ("fn step(n: Nat) → Nat { n + 1 } fn T::step(n: Nat) → Nat { step(n) }", &format!(":2:60: error: `step` {itself} {same}\n")),
        ("fn Nat::id_nat(n: Nat) → Nat { if 1 < n { (n - 2).id_nat() } else { 0 } }", &format!("`Nat::id_nat` {itself} A number gets smaller at each call. Write it after the type: `decreases n`\n")),
        ("fn id_nat(n: Nat) → Nat { let mut i = 0; while i < n decreasing n - i { i = id_nat(i) + 1; } i }", "while decrease proof failed: omega: counterexample to n - (id_nat(i) + 1) < n - i ["),
        ("fn Some(n: Nat) → Option<Nat> { Some(n) }", &format!("`Some` {itself} {same}. For the one that was there before, write `std::core::option::Some`\n")),
        ("fn Option::Some(n: Nat) → Option<Nat> { Option::Some(n) }", &format!("`Some` {itself} {same}")),
        ("fn id_nat(n: Nat, h: id_nat(n) = 0) → Nat { n }", ":2:22: error: `id_nat` is being declared here, so it can't be part of its own type. For the one that was there before, write `std::num::bounded::id_nat`\n"),
        ("axiom id_nat(n: Nat): id_nat(n) = n;", "`id_nat` is being declared here, so it can't be part of its own type"),
        ("theorem half_le(n: Nat): n ≤ n { half_le(n) }", &format!("`half_le` is the theorem that is being declared here, and nothing shows that the recursion ends. {same}. For the one that was there before, write `std::num::nat::half_le`\n")),
        ("theorem omega(n: Nat): n ≤ n { omega() }", "`omega` is the theorem that is being declared here"),
        ("theorem same(n: Nat): n = n + 0 { by rw(same(n)) }", "`same` is the theorem that is being declared here"),
    ]);
    for (ok, text) in check("own-name-control", &[
        "fn id_nat(n: Nat) → Nat { if 1 < n { id_nat(n - 2) + 1 } else { 0 } } theorem four: id_nat(9) = 4 { Refl() }",
        "fn T::id_nat(n: Nat) → Nat { match n { Succ(Succ(k)) => T::id_nat(k), _ => 7 } } theorem seven: T::id_nat(9) = 7 { Refl() }",
        "fn T::id_nat(n: Nat) → Nat decreases n { if 1 < n { T::id_nat(n - 2) } else { 7 } } theorem seven: T::id_nat(9) = 7 { Refl() }",
        "fn id_nat(n: Nat) → Nat decreases n { if 1 < n { id_nat(n - 2) + 1 } else { 0 } } theorem four: id_nat(9) = 4 { Refl() }",
        "fn id_nat(n: Nat) → Nat { match n { Succ(Succ(k)) => id_nat(k), _ => 7 } } theorem seven: id_nat(9) = 7 { Refl() }",
        "fn T::id_nat(n: Nat) → Nat { std::num::bounded::id_nat(n) } theorem nine: T::id_nat(9) = 9 { Refl() }",
        "fn T::low_bit(n: Nat) → Nat { std::num::nat::Nat::low_bit(n) } theorem one: T::low_bit(9) = 1 { Refl() }",
        "fn Some(n: Nat) → Option<Nat> { Option::Some(n) }",
        // A parameter hides the function.
        "fn id_nat(id_nat: Nat → Nat) → Nat { id_nat(3) } theorem three: id_nat(λ n => n) = 3 { Refl() }",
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
        // This file's own one would have been taken. So only that one has a mistake.
        ("import a; import c; import d; import b; inst fn mine() → C<Nat> { C { c: λ x => nothing } } fn t → Nat { use(3) }", "note: `t` was not checked, since it uses `mine`"),
        ("import a; import c; theorem t(): use(3) = 7 { Refl() }", ""),
        ("import a; import d; theorem t(): use(3) = 9 { Refl() }", "two instances of `C<Nat>` fit here, `nine` from `b` and `seven` from `a`"),
        ("import d; theorem t(): 0 = 1 { Refl() }", ":3:32: error: `Refl()` proves an equality only when"),
    ]);
}

/// A line that has one meaning beside `b` and another beside `c`. With both, it
/// has none, whichever is imported first. A file's own instance goes before both.
#[test]
fn an_import_never_changes_what_a_line_means() {
    let a = "class C<A> { c: A → Nat }
        fn use<A: C>(a: A) → Nat { A.c(a) }
        fn size<A: C>(n: Nat) → Nat { n }
        struct V { x: Nat }
        class Adds<A> { adds as +: A → A → A }
        class Minus<A> { minus as -: A → A }
        class Times<A> { times as *: A → A → A }
        class Origin<A> { origin as 0: A }
        class Turn<A> { turn as ⁻¹(x: A, h: 0 < 1 := by omega): A }
        class Has<A> { get: A → Nat }
        struct P(n: Nat) { is: n = 3 }
        fn asked(n: Nat) → P(n) ∨ ¬P(n) { if h: n = 3 { Inl(P { is: h }) } else { Inr(λ p => h(p.is)) } }
        fn other(n: Nat) → P(n) ∨ ¬P(n) { if h: 3 = n { Inl(P { is: by rw(h) }) } else { Inr(λ p => h(by rw(p.is))) } }";
    let operators = "import std::num::operators; import std::core::range; import a;";
    let b = format!("{operators}
        inst fn b_c → C<Nat> {{ C {{ c: λ x => 7 }} }}
        inst fn b_adds → Adds<V> {{ Adds {{ adds: λ x y => x }} }}
        inst fn b_minus → Minus<V> {{ Minus {{ minus: λ x => x }} }}
        inst fn b_times → Times<V> {{ Times {{ times: λ x y => x }} }}
        inst fn b_origin → Origin<V> {{ Origin {{ origin: V {{ x: 3 }} }} }}
        inst fn b_turn → Turn<V> {{ Turn {{ turn: λ x h => x }} }}
        inst fn b_has → Has<V> {{ Has {{ get: λ v => v.x }} }}
        inst fn b_index → Operator::Index<V, Nat, Nat> {{ Operator::Index {{ within: λ v i => i < 1, get: λ v i h => v.x }} }}
        inst fn b_store → Operator::Store<V, Nat, Nat> {{ Operator::Store {{ room: λ v i => i < 1, put: λ v i x h => V {{ x: x }} }} }}
        inst fn b_dec({{ n: Nat }}) → Decide<P(n)> {{ Decide {{ dec: asked(n), bit: or_bit(asked(n)), reflects: or_bit_reflects(asked(n)) }} }}
        inst fn b_divides → Divisibility<V> {{ Divisibility {{ divides: λ x y => x = y }} }}
        fn up as ^(a: V, n: Nat) → V {{ a }}");
    let c = format!("{operators}
        inst fn c_c → C<Nat> {{ C {{ c: λ x => 9 }} }}
        inst fn c_bool → C<Bool> {{ C {{ c: λ x => 9 }} }}
        inst fn c_add → Operator::Add<V> {{ Operator::Add {{ add: λ x y => y }} }}
        inst fn c_sub → Operator::Sub<V> {{ Operator::Sub {{ sub: λ x y => y }} }}
        inst fn c_neg → Operator::Neg<V> {{ Operator::Neg {{ neg: λ x => V {{ x: 0 }} }} }}
        inst fn c_div → Operator::Div<V> {{ Operator::Div {{ div: λ x y => y }} }}
        inst fn c_literal → Operator::Literal<V> {{ Operator::Literal {{ limit: None, literal: λ n => V {{ x: n }} }} }}
        class Other<A> {{ other as ⁻¹(x: A, h: 0 < 1 := by omega): A }}
        inst fn c_other → Other<V> {{ Other {{ other: λ x h => V {{ x: 0 }} }} }}
        class Gets<A> {{ get: A → Nat }}
        inst fn c_gets → Gets<V> {{ Gets {{ get: λ v => 0 }} }}
        inst fn c_index → Operator::Index<V, Nat, Bool> {{ Operator::Index {{ within: λ v i => i < 1, get: λ v i h => true }} }}
        inst fn c_store → Operator::Store<V, Nat, Nat> {{ Operator::Store {{ room: λ v i => i < 1, put: λ v i x h => v }} }}
        inst fn c_dec({{ n: Nat }}) → Decide<P(n)> {{ Decide {{ dec: other(n), bit: or_bit(other(n)), reflects: or_bit_reflects(other(n)) }} }}
        inst fn c_count → Operator::Count<List<Nat>> {{ Operator::Count {{ number: λ w => 0, first: [], next: λ w => w, starts: Refl(), steps: λ i n h => match lt_irrefl(0, h) {{}} }} }}
        inst fn c_divides → Divisibility<V> {{ Divisibility {{ divides: λ x y => y = x }} }}
        fn upper as ^(a: V, n: Nat) → V {{ V {{ x: n }} }}");
    let equal = "and they aren't equal by computing";
    let choose = "To choose one, declare an instance in this file";
    let lines = [
        ("fn t → Nat { use(3) }", format!(":3:44: error: two instances of `C<Nat>` fit here, `c_c` from `c` and `b_c` from `b`, {equal}. {choose}\n")),
        ("fn t → Nat { size(3) }", ":3:44: error: two instances fit here, `c_bool` from `c` and `b_c` from `b`, because nothing says yet which type is meant in".into()),
        ("fn t(n: Nat) → Nat { if P(n) { 1 } else { 2 } }", format!("two instances of `Decide<P(n)>` fit here, `c_dec` from `c` and `b_dec` from `b`, {equal}. {choose}\n")),
        ("fn t(a: V) → V { a + a }", format!("`+` has two meanings on `V`, `b_adds` from `b` and `c_add` from `c`, {equal}\n")),
        ("fn t(a: V) → V { a - a }", format!("`-` has two meanings on `V`, `c_sub` from `c` and `b_adds` from `b`, {equal}\n")),
        ("fn t(a: V) → V { -a }", format!("`-` has two meanings on `V`, `b_minus` from `b` and `c_neg` from `c`, {equal}\n")),
        ("fn t → V { 0 }", format!("`0` has two meanings on `V`, `b_origin` from `b` and `c_literal` from `c`, {equal}\n")),
        ("fn t(a: V) → V { a⁻¹ }", format!("`⁻¹` has two meanings on `V`, `c_other` from `c` and `b_turn` from `b`, {equal}\n")),
        ("fn t(a: V) → Nat { V.get(a) }", "`get` could be from `Has` or from `Gets` here".into()),
        ("fn t(a: V) → Nat { let x := a[0]; 4 }", "two instances fit here, `c_index` from `c` and `b_index` from `b`, because nothing says yet which type is meant in".into()),
        ("fn t(a: V) → V { let mut b = a; b[0] := 5; b }", format!("two instances of `Operator::Store<V, Nat, Nat>` fit here, `c_store` from `c` and `b_store` from `b`, {equal}. {choose}\n")),
        ("fn t(a, b: V) → Sort { a ∣ b }", format!("two instances of `Divisibility<V>` fit here, `c_divides` from `c` and `b_divides` from `b`, {equal}. {choose}\n")),
        ("fn t(a: V) → V { a ^ 3 }", format!("`^` has two meanings on `V`, `up` from `b` and `upper` from `c`, {equal}\n")),
    ];
    let mut last = vec![];
    for (line, why) in &lines {
        for imports in ["import b;", "import c;"] { last.push((format!("import a; {imports} {line}"), "")); }
        for imports in ["import b; import c;", "import c; import b;"] { last.push((format!("import a; {imports} {line}"), why)); }
    }
    let both = "import a; import b; import c;";
    let list = "fn t(xs: List<Nat>) → Nat { let mut n = 0; for x in xs { n = n + 1; } n }";
    last.extend([
        // A list is gone over without any import.
        (format!("import std::core::range; import b; {list}"), ""),
        (format!("import std::core::range; import c; {list}"), "`for` could count up to this `List<Nat>`, by `c_count` from `c`, or go over what is in it"),
        // Only one of them has it.
        (format!("{both} fn t → V {{ 5 }}"), ""),
        (format!("{both} inst fn mine → C<Nat> {{ C {{ c: λ x => 1 }} }} theorem t: use(3) = 1 {{ Refl() }} theorem u: size(3) = 3 {{ Refl() }}"), ""),
        (format!("{both} inst fn mine → Operator::Add<V> {{ Operator::Add {{ add: λ x y => V {{ x: 5 }} }} }} theorem t(a: V): a + a = V {{ x: 5 }} {{ Refl() }}"), ""),
    ]);
    // With another division, `/` doesn't ask for an inverse.
    let quotient = "`/` has two meanings on `V`, `c_div` from `c` and `b_times` from `b`";
    last.push(("import a; import b; inst fn mine → Operator::Div<V> { Operator::Div { div: λ x y => y } } theorem t(a, b: V): a / b = b { Refl() }".into(), ""));
    let last: Vec<_> = last.iter().map(|(source, why)| (&**source, *why)).collect();
    wrong_projects("both", &[a, &b, &c], &last);
    let only_div = "import std::num::operators; import a; inst fn c_div → Operator::Div<V> { Operator::Div { div: λ x y => y } }";
    wrong_projects("division", &[a, &b, only_div], &[
        ("import a; import b; theorem t(x, y: V): x / y = x { Refl() }", ""),
        ("import a; import c; theorem t(x, y: V): x / y = y { Refl() }", ""),
        ("import a; import b; import c; fn t(x, y: V) → V { x / y }", quotient),
        ("import a; import c; import b; fn t(x, y: V) → V { x / y }", quotient),
    ]);
}

/// Two instances that compute to the same are no trouble. Neither are two that
/// nobody can have one of, and then the more special one is taken.
#[test]
fn two_instances_can_be_the_same_or_come_together() {
    let a = "class C<A> { c: A → Nat }
        fn use<A: C>(a: A) → Nat { A.c(a) }
        inst fn every<A>() → C<List<A>> { C { c: λ x => 1 } }
        inst fn numbers → C<List<Nat>> { C { c: λ x => 2 } }
        struct V { x: Nat }";
    let b = "import a; inst fn b_c → C<V> { C { c: λ v => v.x + 2 } } fn b_uses(v: V) → Nat { use(v) }";
    let c = "import a; inst fn c_c → C<V> { C { c: λ v => v.x + (1 + 1) } } fn c_uses(v: V) → Nat { use(v) }
        fn P(n: Nat) → Sort { n = 3 }
        fn asked(n: Nat) → P(n) ∨ ¬P(n) { if h: n = 3 { Inl(h) } else { Inr(h) } }
        inst fn own({ n: Nat }) → Decide<P(n)> { Decide { dec: asked(n), bit: or_bit(asked(n)), reflects: or_bit_reflects(asked(n)) } }";
    // More special than the one beside `C`, and not known to all who have a list.
    let d = "import a; inst fn bools → C<List<Bool>> { C { c: λ x => 3 } }";
    wrong_projects("same", &[a, b, c, d], &[
        ("import a; import b; import c; theorem t(v: V): b_uses(v) = use(v) { Refl() }", ""),
        ("import a; import c; import b; theorem t(v: V): c_uses(v) = use(v) { Refl() }", ""),
        ("import a; theorem t: use([5]) = 2 { Refl() } theorem u: use([true]) = 1 { Refl() }", ""),
        ("import a; import d; theorem t: use([5]) = 2 { Refl() }", ""),
        ("import a; import d; theorem t: use([true]) = 3 { Refl() }", "two instances of `C<List<Bool>>` fit here, `bools` from `d` and `every` from `a`"),
        // `Nat::eq_decide` fits too, but whoever has `P` has its own test.
        ("import c; fn t(n: Nat) → Nat { if P(n) { 1 } else { 2 } }", ""),
    ]);
}

/// `rw` takes the `≈` of the rule's own statement. Which type that is about is
/// only known at the place that fits, and another file can have more instances.
#[test]
fn rw_takes_the_instance_of_its_rule() {
    let tables = r#"import std::algebra::ring::classes;
        struct Table<K, m: ℕ, n: ℕ> { at: ℕ → ℕ → K }
        inst fn Table::setoid<K: Setoid, m: ℕ, n: ℕ> → Setoid<Table<K, m, n>> {
            Setoid {
                same: λ A B => ∀ i, j: ℕ, A.at(i, j) ≈ B.at(i, j),
                refl: λ A i j => K.refl(A.at(i, j)),
                symm: λ A B h i j => K.symm(h(i, j)),
                trans: λ A B C h g i j => K.trans(h(i, j), g(i, j))
            }
        }
        fn Table::twice<K, m: ℕ, n: ℕ>(A: Table<K, m, n>) → Table<K, m, n> { Table { at: λ i j => A.at(i, j) } }
        theorem Table::twice_same<K: Setoid>({ m, n: ℕ }, A: Table<K, m, n>): A.twice() ≈ A { λ i j => K.refl(A.at(i, j)) }
        theorem Table::same_twice<K: Setoid>({ m, n: ℕ }, A: Table<K, m, n>): A ≈ A.twice() { λ i j => K.refl(A.at(i, j)) }"#;
    // A second way to a `≈`, for the square ones.
    let square = r#"import self::a; import std::algebra::ring::classes;
        class Square<A> extends Setoid<A> { size: ℕ }
        inst fn Table::square<K: Setoid, n: ℕ> → Square<Table<K, n, n>> {
            Square {
                same: λ A B => ∀ i, j: ℕ, A.at(i, j) ≈ B.at(i, j),
                refl: λ A i j => K.refl(A.at(i, j)),
                symm: λ A B h i j => K.symm(h(i, j)),
                trans: λ A B C h g i j => K.trans(h(i, j), g(i, j)),
                size: n
            }
        }"#;
    let uses = r#"import self::a; import self::b; import std::algebra::ring::classes;
        theorem column<K: Setoid>({ n: ℕ }, A: Table<K, n, 1>): A.twice().twice() ≈ A { by rw(Table::twice_same, Table::twice_same) }
        theorem back<K: Setoid>({ n: ℕ }, A: Table<K, n, 1>): A ≈ A.twice().twice() { by rw(-Table::same_twice, -Table::same_twice) }
        theorem square<K: Setoid>({ n: ℕ }, A: Table<K, n, n>): A.twice().twice() ≈ A { by rw(Table::twice_same, Table::twice_same) }"#;
    let (ok, text) = check_files("rw_instance", &[tables, square, uses].map(str::to_owned));
    assert!(ok, "{text}");
}

/// `*` can be a function for two types. `n * b` with a number is about the type
/// of `b` by a class, and about what is in `b` by such a function.
#[test]
fn a_product_of_two_types_has_one_meaning() {
    let a = "struct V { x: Nat } struct W { y: Nat } struct Box<A> { it: A }
        class Times<A> { times as *: A → A → A }
        class Unit<A> { unit: A }
        fn W::own as *(w: W, v: V) → V { v }";
    let operators = "import std::num::operators; import a;";
    let b = format!("{operators}
        fn V::left as *(x, y: V) → V {{ x }}
        fn W::take as *(v: V, w: W) → V {{ v }}
        fn Box::few as *<A>(x: A, b: Box<A>) → Box<A> {{ b }}
        fn Box::unit as *<A: Unit>(b: Box<A>, w: W) → A {{ A.unit }}");
    let c = format!("{operators}
        fn V::right as *(x, y: V) → V {{ y }}
        fn W::drop as *(v: V, w: W) → V {{ V {{ x: w.y }} }}
        fn W::also as *(w: W, v: V) → V {{ V {{ x: v.x }} }}
        fn Box::many as *<A>(x: A, b: Box<A>) → Box<A> {{ Box {{ it: x }} }}");
    // By a class, for two values of one type.
    let k = format!("{operators}
        inst fn by_class → Times<V> {{ Times {{ times: λ x y => V {{ x: 9 }} }} }}
        inst fn numbers → Operator::Literal<Box<Nat>> {{ Operator::Literal {{ limit: None, literal: λ n => Box {{ it: n }} }} }}
        inst fn boxes → Times<Box<Nat>> {{ Times {{ times: λ x y => Box {{ it: 9 }} }} }}");
    // More special than the one in `b`, and the same as another.
    let special = format!("{operators}
        fn Box::special as *(x: V, b: Box<V>) → Box<V> {{ Box {{ it: x }} }}
        fn V::first as *(x, y: V) → V {{ x }}");
    let equal = "and they aren't equal by computing";
    let mut last = vec![];
    for (line, one, two, why) in [
        ("fn t(x, y: V) → V { x * y }", "b", "c", format!("`*` has two meanings here, `V::left` from `b` and `V::right` from `c`, {equal}\n")),
        ("fn t(x: V, w: W) → V { x * w }", "b", "c", format!("`*` has two meanings here, `W::take` from `b` and `W::drop` from `c`, {equal}\n")),
        ("fn t(b: Box<Nat>) → Box<Nat> { 3 * b }", "b", "c", format!("`*` has two meanings here, `Box::few` from `b` and `Box::many` from `c`, {equal}\n")),
        ("fn t(x, y: V) → V { x * y }", "b", "d", format!("`*` has two meanings on `V`, `V::left` from `b` and `by_class` from `d`, {equal}\n")),
        ("fn t(b: Box<Nat>) → Box<Nat> { 3 * b }", "b", "d", format!("`*` has two meanings on `Box<Nat>`, `Box::few` from `b` and `boxes` from `d`, {equal}\n")),
        ("fn t(x: V, b: Box<V>) → Box<V> { x * b }", "b", "e", format!("`*` has two meanings here, `Box::special` from `e` and `Box::few` from `b`, {equal}\n")),
    ] {
        for one in [one, two] { last.push((format!("import a; import {one}; {line}"), String::new())); }
        for (one, two) in [(one, two), (two, one)] { last.push((format!("import a; import {one}; import {two}; {line}"), why.clone())); }
    }
    for source in [
        // Equal ones are no trouble, also if one of them is from where the type is.
        "import b; import e; theorem t(x, y: V): x * y = V::left(x, y) { Refl() }",
        "import c; theorem t(w: W, v: V): w * v = W::own(w, v) { Refl() }",
        // This file goes before all others.
        "import b; import c; import d; fn mine as *(x, y: V) → V { V { x: 1 } } theorem t(x, y: V): x * y = V { x: 1 } { Refl() }",
        "import b; import c; fn mine as *(x: V, w: W) → V { V { x: 1 } } theorem t(x: V, w: W): x * w = V { x: 1 } { Refl() }",
        // A function that doesn't fit takes nothing away from the class.
        "import d; fn mine as *(x: V, b: Box<V>) → V { x } theorem t(x, y: V): x * y = V { x: 9 } { Refl() }",
        "import d; import b; inst fn one → Unit<Nat> { Unit { unit: 1 } } theorem t(b: Box<Nat>, w: W): b * w = 1 { Refl() }",
    ] { last.push((format!("import a; {source}"), String::new())); }
    let last: Vec<_> = last.iter().map(|(source, why)| (&**source, &**why)).collect();
    wrong_projects("times", &[a, &b, &c, &k, &special], &last);
}

/// An order for a type that could be compared before changes nothing about it.
/// So its test for `=` is the one that the type had.
#[test]
fn the_orders_change_no_comparison() {
    let types = ["Nat", "Bool", "u8", "u64", "BitVec(k)", "List<u8>", "List<Bool>", "List<List<u8>>", "Char", "String"];
    let tests: String = types.iter().enumerate().map(|(i, ty)| format!("fn t{i}(k: Nat, a, b: {ty}) → Nat {{ if a = b {{ 1 }} else {{ if a != b {{ 2 }} else {{ 3 }} }} }}\n")).collect();
    let less: String = types[..5].iter().enumerate().filter(|(i, _)| *i != 1)
        .map(|(i, ty)| format!("fn l{i}(k: Nat, a, b: {ty}) → Nat {{ if a < b {{ 1 }} else {{ if a <= b {{ 2 }} else {{ 3 }} }} }}\n")).collect();
    let orders = "import std::finite::orders;\nimport std::data::map::route;\n";
    for (ok, text) in check("orders-same", &["", orders].map(|orders| format!("import std::core::condition;\nimport std::data::list::equal;\nimport std::num;\nimport std::text::string;\nimport std::word;\n{orders}{tests}{less}"))) {
        assert!(ok, "{text}");
    }
}

/// An operation on words is the one that they had, beside the orders of `std::finite`.
#[test]
fn the_orders_change_nothing_on_words() {
    for (ok, text) in check("orders", &["", "import std::finite::orders;\n"].map(|orders| format!("import std::word;\nimport std::num;\nimport std::num::facts;\n{orders}
        fn smaller(a, b: u32) → u32 {{ if a < b {{ a }} else {{ b }} }}
        theorem smaller_is(a, b: u32): (smaller(a, b)).to_nat() = Nat::min(a.to_nat(), b.to_nat()) {{ if h: a < b {{ by omega }} else {{ by omega }} }}
        fn down(n: u64) → u64 decreases n.to_nat() {{ if n < 2 {{ n }} else {{ down(n - 1) }} }}"))) { assert!(ok, "{text}"); }
}

/// In `xs[0] + ys[0]`, the proof that `0` is in range runs before anything says
/// which type is added. It chose the instance for that `+`.
#[test]
fn a_proof_inside_doesnt_choose_an_instance() {
    let a = "import std::num::operators; class Put<A> { put: A → A → A }
        struct Box { x: Bool }
        inst fn at → Operator::Index<Box, Nat, Bool> { Operator::Index { within: λ v i => i < 1, get: λ v i h => v.x } }
        fn joined<A: Put>(x, y: A) → A { A.put(x, y) }";
    let b = "import a; inst fn n → Put<Nat> { Put { put: λ x y => x } }";
    let c = "import a; inst fn b → Put<Bool> { Put { put: λ x y => y } }";
    wrong_projects("inside", &[a, b, c], &[("import a; import b; import c; theorem t(v, w: Box): joined(v[0], w[0]) = w.x { Refl() }", "")]);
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
        (&format!("{all} inst fn mine() → C<Nat> {{ C {{ c: λ x => 1 }} }} theorem t(): use(3) = 1 {{ Refl() }} theorem u(): first() = 7 {{ Refl() }}"), ""),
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
/// function: `bad(): 3 = 4 { four }` checked in a file that imports this.
#[test]
fn no_two_declarations_have_one_name() {
    let four = "struct P { x: Nat } fn P::x(p: P) → Nat { 3 } theorem four(): (P { x: 4 }).x = 4 { Refl() }";
    wrong_projects("field-name", &[four], &[("import a; theorem bad(): 3 = 4 { four }", "a.hthr:3:27: error: `P` has a field `x`, so nothing else can be called `P::x`")]);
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
    wrong_projects("other-name", &[&renamed], &[("import a; theorem used<J: Judge<Nat>>(): Good::<Counting<J>>(λ c => c.asked) { Counting::good }", "")]);
}

/// The class of the call needs another one, and two instances fit that. The
/// search ends there. It used to try more, and then to show what it had dropped.
#[test]
fn a_need_with_two_answers_ends_the_search() {
    wrong_refusals("needs", "import std::algebra;\nimport std::num;\ntheorem any<K: CommRing>(n: Nat): n = n { Refl() }\n", &[
        ("theorem t(n: Nat): n = n { any(n) }", ":4:28: error: two instances fit here, `Int::ordered_ring` from `std::num::int` and `OrderedField::OrderedRing` from `std::algebra::field`, because nothing says yet which type is meant"),
    ]);
}
