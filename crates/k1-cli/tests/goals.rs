//! Proofs that work on their goals, and what their author sees when one fails.
//! `docs/language/working-on-goals-design.md` explains them.
mod programs;
use programs::check;

#[test]
fn proofs_name_and_change_their_goals() {
    let (ok, text) = check("written", &[include_str!("goals.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn rw_goes_along_iff() {
    let (ok, text) = check("iff", &[include_str!("iff.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// An induction, as a theorem.
macro_rules! BY_STEPS { () => { "theorem by_steps({ n: Nat }, { Q: Nat → Sort }, zero: Q(0), next: ∀ m: Nat, Q(m) → Q(Succ(m))): Q(n) { match n { Zero => zero, Succ(m) with (ih) => next(m, ih) } }\n" } }

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // Only one goal can do without its name, and each one is shown.
    ("theorem t<K: OrderedField>(x, y, c: K, h: 0 < c): Bound(x, y) { apply Bound::of_either(x, y); λ xy => by linarith }",
        &["`Bound::of_either` leaves 2 goals. Prove each of them below by its name, as in `?up := …;`\n", "\n  ?up: x <= y -> |x| <= y\n  ?down: y <= x -> |x| <= y\ncontext:\n", "\n  h: 0 < c"]),
    ("theorem t<K: OrderedField>(x, y, c: K, h: 0 < c): Bound(x, y) { apply Bound::of_either(x, y); }", &["leaves 2 goals", "\n  ?up: ", "\n  h: 0 < c"]),
    ("theorem t<K: Order>(x, y, z: K, h: x <= y): x <= z { apply K.le_trans(h); }", &["`K.le_trans` leaves a goal. Prove it below, with `?g := …;`"]),
    ("theorem t<K: OrderedField>(x, y, c: K, h: 0 < c): Bound(x, y) { apply Bound::of_either(x, y); ?upp := h; }", &["`Bound::of_either` leaves no goal `?upp`. It leaves `?up` and `?down`"]),
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x <= z { apply K.le_trans(g := g); ?h := h; h }", &["expected another `?name := …;` or }"]),
    // A goal without a proof is shown as it is where it was written.
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x <= z { K.le_trans(?low, g); }", &["unsolved hole `?low`\n", "\ngoal: x <= y\ncontext:", "\n  g: y <= z"]),
    ("theorem t<K: OrderedField>(x, y, c: K, h: 0 < c): Bound(x, y) { Bound::of_either(x, y, ?below, λ yx => ?above); ?below := λ xy => ?here; }", &["unsolved hole `?here`\n", "\ngoal: |x| <= y\n", "\n  xy: x <= y"]),
    // `apply` finds in the goal what the theorem is about, and says so if it can't.
    (concat!(BY_STEPS!(), "theorem t(n: Nat): n + 0 = n { apply by_steps; }"), &["`by_steps` leaves 2 goals", "\n  ?zero: 0 + 0 == 0\n  ?next: (m: Nat) -> m + 0 == m -> Succ(m) + 0 == Succ(m)\n"]),
    (concat!(BY_STEPS!(), "theorem t(n, k: Nat): n + k = k + n { apply by_steps; ?zero := ?a; ?next := ?b; }"),
        &["`by_steps` proves something about a `Nat`, and the goal has several. Say which one it is, with the argument that tells it:\n", "\n  n\n  k\n"]),
    (concat!(BY_STEPS!(), "theorem t(n, k: Nat): n = n { apply by_steps(n = k * 2); ?zero := ?a; ?next := ?b; }"),
        &["`by_steps` proves something about `k * 2`, and the goal says nothing about that\n", "\n  n == n\n"]),
    (concat!(BY_STEPS!(), "fn half(n: Nat) → Nat { n / 2 }\ntheorem t(n: Nat): half(n) <= n { apply by_steps(n = n / 2); ?zero := ?a; ?next := ?b; }"),
        &["the goal says nothing about that\n", "\n  half(n) <= n\n", "\nIt is inside of `half`, which `rw(half);` opens\n"]),
    (concat!(BY_STEPS!(), "theorem t(n: Nat, P: (k: Nat) → k = 2 * n → Sort, h: 2 * n = 2 * n): P(2 * n, h) { apply by_steps(n = 2 * n); ?zero := ?a; ?next := ?b; }"),
        &["`by_steps` proves something for any value in the place of `2 * n`, and `h` in the goal is only right for this one\n"]),
    // `if h: _` takes the next test of the goal, with the name and in the words of the program.
    ("fn smaller(a, b: Nat) → Nat { if a < b { a } else { b } }\ntheorem t(a, b: Nat): smaller(a, b) <= a { rw(smaller); if less: _ { ?yes } else { ?no } }",
        &["\ngoal: a <= a\n", "\n  less: a < b\n", "\ngoal: b <= a\n", "\n  less: ¬(a < b)\n"]),
    ("fn pick(count: Nat, word: (i: Nat) → i < count → Nat, i: Nat) → Nat { if low: i < count { if word(i, low) = 0 { 1 } else { 2 } } else { 3 } }
        theorem t(count: Nat, word: (i: Nat) → i < count → Nat, i: Nat): 1 <= pick(count, word, i) { rw(pick); if low: _ { if none: _ { ?yes } else { ?no } } else { ?far } }",
        &["\n  low: i < count\n  none: word(i, low) == 0\n"]),
    ("theorem t(a, b: Nat): a + b = b + a { if h: _ { ?yes } else { ?no } }", &["the goal takes no test\n", "\n  a + b == b + a\n"]),
    ("fn smaller(a, b: Nat) → Nat { if a < b { a } else { b } }\ntheorem t(a, b: Nat): smaller(a, b) <= a { if h: _ { ?yes } else { ?no } }",
        &["the goal takes no test\n", "\n  smaller(a, b) <= a\n", "\nIt is inside of `smaller`, which `rw(smaller);` opens\n"]),
    ("theorem t(a: Nat): a = a { let x := if h: _ { 1 } else { 2 }; Refl() }", &["`if _` takes the next test from the goal, and nothing here says what to prove. Write the test\n"]),
    // What a known instance says, and not `Shape(0).Round(…)`. A field with a sign keeps it.
    ("class Shape(n: Nat) { Round: (Nat → Nat) → Sort }\ninstance Shape(0) { Round := λ f => ∀ x: Nat, x < f(x) }
        theorem about(n: Nat, inst shape: Shape(n), f: Nat → Nat, round: shape.Round(f)): 0 = 0 { Refl() }
        theorem t: 0 = 0 { about(0, λ x => x + 1, ?round) }", &["unsolved hole `?round`\n", "\ngoal: (n: Nat) -> n < n + 1\n"]),
    ("class Shape(n: Nat) { Round: (Nat → Nat) → Sort }\ninstance Shape(0) { Round := λ f => ∀ x: Nat, x < f(x) }
        theorem about(n: Nat, inst shape: Shape(n), f: Nat → Nat, round: shape.Round(f)): 0 = 0 { Refl() }
        theorem t: 0 = 0 { apply about(0, λ x => x + 1); }", &["`about` leaves a goal.", "\n  ?round: (n: Nat) -> n < n + 1\n"]),
    ("class Shape(n: Nat) { Round: (Nat → Nat) → Sort }
        theorem t(n: Nat, inst shape: Shape(n), h: shape.Round(λ x => x)): shape.Round(λ x => x + 0) { ?g }", &["\ngoal: shape.Round("]),
    ("struct U { n: Nat }\ninstance Setoid<U> { same := λ x y => x.n = y.n, refl := λ _ => Refl(), symm := λ _ _ h => h.symm, trans := λ _ _ _ h g => h.trans(g) }
        theorem t(x, y: U, h: x ≈ y): y ≈ x { ?g }", &["\ngoal: y ≈ x\n", "\n  h: x ≈ y\n"]),
    // Each has one place and one proof.
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x <= z { K.le_trans(?p, g); ?p := h; ?p := h; }", &["expected a goal that has no proof yet, found `p`"]),
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x <= z { K.le_trans(?p, g); ?p := h; ?q := h; }", &["expected the name of a `?goal` above in this block, found `q`"]),
    ("theorem t<K: Order>(x, y: K, h: x <= y): x <= y ∧ x <= y { ⟨?p, ?p⟩; ?p := h; }", &["expected a name that only one goal above has, found `p`"]),
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x <= z { K.le_trans(?p, g); ?p: x <= z := h; }", &["type mismatch\n", "\nexpected: x <= z\n   found: x <= y"]),
    ("theorem t: ∃ n: Nat, n = 3 { ⟨?n, ?p⟩; ?n := 3; ?p := Refl(); }", &["only a proof can come later, and this is a `Nat`. Write the value here"]),
    // Values are left too, and a type that is wrong is that of the value.
    ("fn f(n: Nat) → Pair<Nat, Nat> { apply Pair::mk; n }", &["`Pair::mk` takes 2 more values. Give each of them below by its name, as in `?fst := …;`\n", "\n  ?fst: Nat\n  ?snd: Nat\ncontext:\n  n: Nat"]),
    ("fn f(n: Nat) → Pair<Nat, Nat> { apply Pair::mk; ?fst := n; }", &["`Pair::mk` takes one more value. Give it below, with `?snd := …;`\n", "\n  ?snd: Nat\n"]),
    ("fn f(n: Nat) → Option<Nat> { apply Some; true }", &["type mismatch\n", "\nexpected: Nat\n   found: Bool\n"]),
    ("fn f(n: Nat) → Nat { apply Some; 3 }", &["type mismatch\n"]),
    ("theorem t(a, b, c: Nat, h: ∀ k: Nat, a <= k): a <= c { apply std::num::nat::le_trans; ?n := 3; ?p := h(b); }", &["the goal, or what is in scope, says already that `n` is `a` here. Leave out `?n`\n"]),
    ("theorem t<K: Order>(x, y, z: K, h: x < y, k: y <= z): x < z { apply Order::lt_of_lt_of_le(h); k }",
        &["nothing is left to prove after `Order::lt_of_lt_of_le`. Leave out `apply`"]),
    // A type that only has a `+` has `abel`, and `ring` says so.
    ("theorem t<K: AddCommMonoid>(x, y: K): x + y ≈ y + x { by ring }", &["`ring` needs a type with a `CommRing` instance, and this one only has a `+`. `by abel` proves"]),
    ("theorem t<K: AddCommMonoid>(x, y: K): x + y ≈ x + (y + y) { by abel }", &["abel failed: the two sides don't add up the same things"]),
    ("theorem t<A: Setoid>(x, y: A, h: x ≈ y): y ≈ x { by abel }", &["`abel` proves equations between sums, for `Nat` and for a type with an `AddCommMonoid` instance"]),
    // Every case that a tactic can't prove.
    ("inductive Color { Red, Green, Blue }
        fn code(c: Color) → Nat { match c { Red => 1, Green => 5, Blue => 4 } }
        theorem t(c: Color): code(c) <= 3 { match c { _ => by omega } }",
        &["`_` fails in 2 of 3 cases", "\n  Green\n    omega: ", "\n  Blue\n    omega: "]),
    // Everything that a call lacks, by name.
    ("theorem low<K: OrderedRing>({ a, b: K }, ha: 0 <= a, hb: 0 <= b): 0 <= a + b { by linarith }
        theorem t<K: OrderedRing>(a, b: K): 0 <= a + b { low(a := a, b := b) }",
        &["`low` needs these, and nothing in scope proves them:\n", "\n  ha: 0 <= a\n  hb: 0 <= b\n"]),
    ("theorem t(i, m: Nat, h: i < m): i < m ∧ 1 < m { by omega }", &["omega: counterexample to 1 < m [m = 1, i = 0]"]),
    // `rw` has to find what it changes, and a reason for `≈`.
    ("theorem t(a, b, c: Nat, h: a = b, p: b < c): b < c { rw(h); p }", &["rw found no `a` in the goal\n", "\n  b < c\n"]),
    ("theorem t(a, b, c: Nat, h: a = b, p: b < c): b < c { rw(h) in p; p }", &["rw found no `a` in this hypothesis\n", "\n  b < c\n"]),
    ("theorem t(a, b, c: Nat, h: a < b, p: b < c): b < c { rw(h); p }", &["rw takes proofs of `=`, `≈` and `↔`, and this proves `a < b`"]),
    ("theorem t<K: Order>(f: K → K, a, b, c: K, h: a ≈ b, p: f(b) <= c): f(a) <= c { rw(h); p }",
        &["rw can't change `a` to `b` in `f(a)`: no theorem says that this respects `≈`. One that does can be added with `register rw name;`"]),
    ("theorem t<A: Setoid, B: Setoid>(f: A → B → A, a, b: A, c: B, h: a ≈ b): f(a, c) ≈ f(b, c) { rw(h); A.refl(_) }",
        &["rw can't change `a` to `b` in `f(a, c)`: no theorem says that this respects `≈`."]),
    // Along `↔`, a statement that nothing says enough about, and a rule for `++` where none is.
    ("theorem t(P, Q: Sort, R: Sort → Sort, h: P ↔ Q, r: R(Q)): R(P) { rw(h); r }",
        &["rw can't change `P` to `Q` in `R(P)`: no theorem says that this respects `≈`."]),
    ("theorem t<K: Order>(f: K → Nat, a, b, c: K, h: a ≈ b, p: b <= c ∧ f(b) = 0): a <= c ∧ f(a) = 0 { rw(h); p }",
        &["rw can't change `a` to `b` in `f(a) == 0`: no theorem says that this respects `≈`."]),
    ("import std::data::list::mem;\ntheorem t<A>(ys: List<A>, P: Sort, x: A, h: x ∈ ys ∧ P): x ∈ ys ∧ P { rw(Mem::append); h }",
        &["rw found no `_ ∈ _ ++ _` in the goal\n", "\n  x ∈ ys ∧ P\n"]),
    ("import std::data::list::mem;\ntheorem t<A>(ys: List<A>, P: A → Sort, h: ∀ x ∈ ys, P(x)): ∀ x ∈ ys, P(x) { rw(Mem::append); h }",
        &["rw found no `_ ∈ _ ++ _` in the goal\n", "\n  ∀ x ∈ ys, P(x)\n"]),
    ("register rw Order::le_of_lt;", &["`Order::le_of_lt` can't be a rule of `rw`. One says `f(x) ≈ f(y)`, or takes a statement and proves it about other values"]),
    ("register rw Order::le_congruent;", &["unknown register target"]),
    ("theorem t(a, b: Nat, h: a = b, p: b < 3): a < 4 { let q := { rw(h); p }; by omega }", &["`rw` works on a goal, and nothing here says what to prove"]),
    ("theorem t(a: Nat): 0 <= a / 2 { induct a / 2 { 0 => by omega, Succ(n) => by omega } }",
        &["expected `match f(x) { … }`, since there is no induction along a function yet and only a variable can follow `induct`, found `induct`"]),
    // Neither place fits, whatever `x` and `i` are.
    ("import std::data::vec::array;\nfn double(xs: [ℕ; 2]) → [ℕ; 2] { [xs[0] + xs[0], xs[1]] }\nfn next(xs: [ℕ; 2]) → [ℕ; 2] { [xs[0] + 1, xs[1]] }\ntheorem next_first({ xs: [ℕ; 2] }): (next(xs))[0] = xs[0] + 1 { Refl() }\ntheorem t(xs: [ℕ; 2]): (double(xs))[0] + xs[0] = 0 { rw(next_first); ?goal }",
        &["rw found no `next(_)[0]` in the goal\n"]),
    ("theorem t<K: Ring>(n: Nat, f, g: Nat → K, c: K, h: ∀ i: Nat, f(i) ≈ g(i), p: c ≈ ∑ i < n, g(i)): c ≈ ∑ i < n, f(i) { rw(h); p }",
        &["rw found no `f(_)` in the goal\n", "One is there about the variable of a binder, as in `∑ i < n, f(i)`, and `rw` can't change that. Use the theorem about what binds it, as in `apply K.sum_congr;`"]),
    // The name of a function, where none of its calls can take a step.
    ("fn twice(n: Nat) → Nat { match n { Zero => 0, Succ(n) => Succ(Succ(twice(n))) } }
        theorem t(n: Nat, P: Nat → Sort, h: P(n + n)): P(twice(n)) { rw(twice); h }",
        &["rw found no `twice(…)` in the goal that can take a step\n", "\n  P(twice(n))\n"]),
    // The class and the type that has no instance.
    ("fn plus_itself<K: Ring>(x: K) → K { x + x }\nfn f(b: Bool) → Bool { plus_itself(b) }", &["error: there is no instance of `Ring<Bool>`\n"]),
    // `xs[i] := v` uses what is in scope, so the goal shows a name and no long proof.
    ("import std::memory::marked;
        theorem t<n: Nat>(s: Marked<Nat, n>, i: Nat, h: i < n): { s[i] := 3; s.get(i) = Some(3) } { ?g }", &["\ngoal: s.set(i, 3, _).get(i) == Some(3)\n"]),
    // The operation of a class, by the type that has it or by the parameter.
    ("import std::data::list::list;\nclass Has<A> { get: A → Nat }\nstruct U { n: Nat }\ninstance Has<U> { get := λ _ => 0 }\ninstance Has<List<U>> { get := λ _ => 1 }
        fn all<A: Has>(a: A) → Nat { A.get(a) }
        theorem t(u, w: U, us: List<U>): all(u) = all(w) + all(us) { rw(all); ?g }", &["\ngoal: U.get(u) == U.get(w) + List<U>.get(us)\n"]),
    ("class Has<A> { get: A → Nat }\nclass Knows<A: Has> { known: A → Nat }
        theorem t<A: Knows>(a: A): A.known(a) = A.get(a) { ?g }", &["\ngoal: A.known(a) == A.get(a)\n"]),
    ("class One<A> { get: A → Nat }\nclass Two<A> { get: A → Nat }\nstruct U { n: Nat }\ninstance One<U> { get := λ _ => 0 }\ninstance Two<U> { get := λ _ => 1 }
        fn read(u: U) → Nat { u.get }", &["`get` could be from `One` or from `Two` here, since `U` has an instance of both. In a function for any `A: One`, `A.get` is the one of `One`"]),
    ("class Has<A> { get: A → Nat }\nstruct U { n: Nat }\nfn read(u: U) → Nat { u.get }", &["unknown field or method `get` on `U`"]),
    // `[A; n]` is an `Array<A, n>`, where that name means the one of the library.
    ("import std::data::vec::array;\ntheorem t({ n: Nat }, v: [[Bool; 2]; n + 1], ws: List<[Nat; 3]>): v = v { ?g }",
        &["\n  v: [[Bool; 2]; n + 1]\n  ws: List<[Nat; 3]>\n"]),
    ("import std::data::vec::array;\nstruct Array<A> { items: List<A> }\ntheorem t(a: Array<Nat>, v: std::data::vec::array::Array<Nat, 3>): v = v { ?g }",
        &["\n  a: Array<Nat>\n  v: std::data::vec::array::Array<Nat, 3>\n"]),
    ("fn f(v: [Nat; 3]) → Nat { 0 }", &["error: `[A; n]` is an `Array<A, n>`. `import std::data::vec::array;` has it\n"]),
    // Nobody writes a proof that `omega` finds, so a goal doesn't show it either.
    ("import std::data::vec::array;\nfn swap<A, n: ℕ>(v: [A; n], i, j: ℕ, h: i < n := by omega, g: j < n := by omega) → [A; n] { v.put(i, v[j]).put(j, v[i]) }
        theorem t<A, n: ℕ>(v: [A; n + 2], h: (swap(v, 0, 1).cast(): [A; 2 + n]) = v.cast()): swap(v, 0, 1) = v { ?g }",
        &["\ngoal: swap(v, 0, 1) == v\n", "\n  h: Array::cast::<A, n + 2, 2 + n>(swap(v, 0, 1)) == v.cast()\n"]),
    // A name that nothing has, whatever it is given.
    ("fn f(xs: Lst<Nat, 3>) → Nat { 0 }", &[":4:10: error: unknown name `Lst`\n"]),
    // A chain of an order has no sums, so the message doesn't mention them.
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x < z { by linarith }",
        &["linarith failed: no chain of these gives x < z\n", "\n  x <= y\n  y <= z\n"]),
    // Reflected `Decide` bits fail with arithmetic counterexamples.
    ("theorem t(a, b: Nat): Nat::le_bool(a, b) = true { by omega }", &["omega: counterexample to a <= b"]),
    ("theorem t(a, b: Nat, h: Nat::le_bool(a, b) = true): a < b { by omega }", &["omega: counterexample to a < b"]),
];

#[test]
fn a_refusal_says_what_is_left_to_prove() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::algebra::field;\nimport std::algebra::bound;\nimport std::num;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}

#[test]
fn omega_reflects_nat_bits_without_condition() {
    let sources = [
        "import std::num::nat;\n\
         theorem leb_h(a, b: ℕ, h: Nat::le_bool(a, b) = true): a <= b { by omega }\n\
         theorem leb_g(a, b: ℕ, h: a <= b): Nat::le_bool(a, b) = true { by omega }\n\
         theorem same_h(a, b: ℕ, h: Nat::eq_bool(a, b) = false): a != b { by omega }\n\
         theorem same_g(a, b: ℕ, h: a = b): Nat::eq_bool(a, b) = true { by omega }\n\
         theorem or_taut(x, y: ℕ): Bool::or(Nat::le_bool(x, y), Nat::le_bool(y, x)) = true { by omega }\n".to_owned(),
        "import std::std;\nimport std::finite::compare;\n\
         theorem cmp_eq(a, b: ℕ, h: Compare::is_eq(a, b) = true): Compare::is_eq(b, a) = true { by omega }\n".to_owned(),
    ];
    for (ok, text) in check("omega_decide_bits", &sources) {
        assert!(ok, "{text}");
    }
}

