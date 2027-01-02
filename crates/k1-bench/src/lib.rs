#![forbid(unsafe_code)]
//! Programs of any size, to see how the cost of each construct grows.
//!
//! `tests/growth.rs` of `heather-k1-corpus` counts their steps. The program of
//! this crate times them, and `scripts/perf` shows both. Add one here when a
//! construct turns out to cost too much.
use std::fmt::Write;

pub mod library;
pub mod micro;
pub mod scale;

fn join(n: usize, sep: &str, f: impl Fn(usize) -> String) -> String {
    (0..n).map(f).collect::<Vec<_>>().join(sep)
}

// Sharing is essential when reading the sums and when trying a value for x.
fn shared_sums(n: usize) -> String {
    let repeated = |x| format!("{}{x}{}", "twice(".repeat(n), ")".repeat(n));
    format!(
        "fn twice(x: ℕ) → ℕ {{ x + x }}\n\
         theorem t(x: ℕ): {} ≤ {} {{ by ground(twice) }}\n",
        repeated("x"), repeated("x + 1")
    )
}

// A carry that still needs a circuit even when the solver recognizes
// the arithmetic identity for complementing a word.
fn carry_out(n: usize) -> String {
    format!("theorem t(x, y: BitVec({n})): x.carry_out(y, false) == x.add(y).borrow_out(x, false) {{ by bv_decide }}")
}

fn shared_word_sums(n: usize) -> String {
    let factor = 1u32.checked_shl(n as u32).unwrap_or(0);
    format!("fn twice(x: BitVec(32)) → BitVec(32) {{ BitVec::add(x, x) }}\n\
             theorem t(x: BitVec(32)): {}x{} == BitVec::mul(BitVec::of_nat({factor}), x) {{ by bv_decide }}",
        "twice(".repeat(n), ")".repeat(n))
}

// Each assignment adds a field to the state carried through the loop.
fn while_state(n: usize) -> String {
    let mut s = String::from("fn run(lim: u64) → u64 {\n    let mut i: u64 := 0;\n");
    for k in 0..n {
        writeln!(s, "    let mut s{k}: u64 := {k};").unwrap();
    }
    writeln!(s, "    while i < lim decreases lim.to_nat() - i.to_nat() {{").unwrap();
    for k in 0..n {
        writeln!(s, "        s{k} := s{k} + i;").unwrap();
    }
    writeln!(s, "        i := i + 1;\n    }}").unwrap();
    let ret = join(n, " + ", |k| format!("s{k}"));
    writeln!(s, "    {ret}\n}}").unwrap();
    s
}

pub struct Case {
    pub name: &'static str,
    /// Library module that the program imports, if any.
    pub import: &'static str,
    /// The smallest size.
    pub size: usize,
    pub source: fn(usize) -> String,
    /// The issue about a case that grows too fast, and the measures that do.
    pub issue: Option<(&'static str, &'static [usize])>,
}
const fn case(name: &'static str, size: usize, source: fn(usize) -> String) -> Case {
    Case { name, import: "", size, source, issue: None }
}

/// `C0` to `Cn`, each with a law about the operation at the bottom.
fn classes(n: usize) -> String {
    let mut s = String::from("class C0<A> { add as +: A → A → A }\n");
    for i in 1..=n { writeln!(s, "class C{i}<A> extends C{}<A> {{ p{i}: ∀ x: A, x + x == x + x }}", i - 1).unwrap(); }
    s
}

pub const CASES: &[Case] = &[
    case("definitions", 200, |n| join(n, "\n", |i| match i {
        0 => "fn f0(x: Nat) → Nat { Succ(x) }".into(),
        _ => format!("fn f{i}(x: Nat) → Nat {{ f{}(Succ(x)) }}", i - 1),
    })),
    case("parameters", 10, |n| format!("fn first({}) → Nat {{ x0 }}\nfn call(y: Nat) → Nat {{ first({}) }}",
        join(n, ", ", |i| format!("x{i}: Nat")), join(n, ", ", |_| "y".into()))),
    case("implicit arguments", 10, |n| format!("fn same<A>(x: A, y: A) → A {{ x }}\nfn nest(x: Nat) → Nat {{ {}x{} }}",
        "same(".repeat(n), ", x)".repeat(n))),
    case("lets in a row", 200, |n| format!("fn lets(x0: Nat) → Nat {{ {} x{n} }}",
        join(n, " ", |i| format!("let x{} = Succ(x{i});", i + 1)))),
    Case { issue: Some(("small-kernel-repeats-shared-terms", &[2])), ..case("lets used twice", 3, |n| format!("fn pair(x: Nat, y: Nat) → Nat {{ x }}\nfn lets(x0: Nat) → Nat {{ {} x{n} }}",
        join(n, " ", |i| format!("let x{} = pair(x{i}, x{i});", i + 1)))) },
    case("record fields", 10, |n| format!("struct R {{ {} }}\nfn make(x: Nat) → R {{ R {{ {} }} }}\nfn last(r: R) → Nat {{ r.f{} }}",
        join(n, ", ", |i| format!("f{i}: Nat")), join(n, ", ", |i| format!("f{i}: x")), n - 1)),
    case("nested records", 5, |n| format!("struct R0 {{ x: Nat, p: x == x }}\n{}\nfn deep(r: R{n}) → Nat {{ r{}.x }}",
        join(n, "\n", |i| format!("struct R{} {{ parent: R{i}, q: parent == parent }}", i + 1)), ".parent".repeat(n))),
    case("class hierarchy", 5, classes),
    case("class literal", 4, |n| format!("{}inst fn all → C{n}<Nat> {{ C{n} {{ add: λ a b => a, {} }} }}", classes(n),
        join(n, ", ", |i| format!("p{}: λ a => Refl()", i + 1)))),
    case("constructors", 10, |n| format!("inductive T {{ {} }}\nfn code(t: T) → Nat {{ match t {{ {} }} }}",
        join(n, ", ", |i| format!("K{i}")), join(n, ", ", |i| format!("K{i} => {i}")))),
    case("pairs of constructors", 4, |n| {
        let arms = join(n, ", ", |i| format!("K{i} => {i}"));
        format!("inductive T {{ {} }}\nfn code(s, t: T) → Nat {{ match s {{ {} }} }}",
            join(n, ", ", |i| format!("K{i}")), join(n, ", ", |i| format!("K{i} => match t {{ {arms} }}")))
    }),
    case("mutual types", 5, |n| format!("mutual {{ inductive A {{ Leaf, {} }} inductive B {{ Tip, {} }} }}",
        join(n, ", ", |i| format!("A{i}(b: B)")), join(n, ", ", |i| format!("B{i}(a: A)")))),
    case("instances", 20, |n| format!("class Pick<A> {{ pick as +: A → A → A }}\n{}\nfn use(x: T0) → T0 {{ x + x }}",
        join(n, "\n", |i| format!("inductive T{i} {{ K{i} }}\ninst fn at{i} → Pick<T{i}> {{ Pick {{ pick: λ x y => x }} }}")))),
    case("instance depth", 5, |n| format!("axiom C0(A: Sort): Sort;\ninst axiom first(): C0(Nat);\n{}\naxiom read(inst d: C{n}(Nat)): Nat;\nfn query → Nat {{ read() }}",
        join(n, "\n", |i| format!("axiom C{0}(A: Sort): Sort;\ninst axiom d{i}(inst p: C{i}(Nat)): C{0}(Nat);", i + 1)))),
    case("sum of numbers", 10, |n| format!("fn sum(x: Nat) → Nat {{ {} }}", join(n, " + ", |_| "x".into()))),
    Case { import: "std/algebra/ordered_ring.hthr", ..case("rw inside a sum", 4, |n| format!("theorem swap<K: OrderedRing>({{ x, y, z: K }}, h: x ≈ y, p: y{0} <= z): x{0} <= z {{ rw(h); p }}", " + z * z".repeat(n))) },
    Case { import: "std/data/vec/build.hthr", ..case("rw past other places", 4, |n| format!("fn double(x: [ℕ; 4]) → [ℕ; 4] {{ Array::build(λ i low => x[i] + x[i]) }}
fn next(x: [ℕ; 4]) → [ℕ; 4] {{ Array::build(λ i low => x[i] + 1) }}
theorem next_at({{ x: [ℕ; 4] }}, {{ i: ℕ }}, {{ low: i < 4 }}): (next(x))[i] = x[i] + 1 {{ Array::build_at }}
theorem past(x: [ℕ; 4], i: ℕ, low: i < 4): {0}(next(x))[i] = {0}(x[i] + 1) {{ rw(next_at); Refl() }}", (0..n).map(|i| format!("({}x{})[i] + ", "double(".repeat(i + 1), ")".repeat(i + 1))).collect::<String>())) },
    Case { import: "std/data/list/language.hthr", ..case("rw below a binder", 4, |n| format!("theorem below(xs, ys: List<Nat>, P: Nat → Nat → Sort, p: Nat → Bool, h: ∀ a: Nat, {0} ∧ ∀ b: Nat, b ∈ xs ∨ b ∈ ys → P(a, b)): ∀ a: Nat, {0} ∧ ∀ b ∈ xs ++ ys, P(a, b) {{ rw(Mem::append); h }}",
        join(n, " ∧ ", |i| format!("a + {i} ∈ xs.filter(p)")))) },
    Case { import: "std/algebra/ordered_ring.hthr", ..case("signs in a sum", 4, |n| format!("theorem small<K: OrderedRing>({{ e: K }}, h: 0 < e): 0 < {} {{ by positivity }}", join(n, " + ", |i| format!("e * (e + {i})")))) },
    Case { import: "std/algebra/field.hthr", ..case("signs of quotients", 4, |n| format!("theorem small<F: OrderedField>({{ e: F }}, h: 0 < e): 0 < e{} {{ by positivity }}", " / 2".repeat(n))) },
    case("rw", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ by rw({}) }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({})", i + 1)), join(n, ", ", |i| format!("h{i}")))),
    case("simp", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ by simp({}) }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({n})")), join(n, ", ", |i| format!("h{i}")))),
    case("omega", 4, |n| format!("theorem t(x0: Nat, {}): x0 <= x{n} {{ by omega }}",
        join(n, ", ", |i| format!("x{0}: Nat, h{i}: x{i} <= x{0}", i + 1)))),
    // Only the first of them matters.
    Case { import: "std/core.hthr", ..case("omega, cases", 4, |n| format!("theorem t({}: Nat, {}): x0 != 1 {{ by omega }}",
        join(n, ", ", |i| format!("x{i}")), join(n, ", ", |i| format!("h{i}: x{i} == 0 ∨ x{i} == 2")))) },
    // The two facts contradict each other, whatever `f` says.
    Case { import: "std/tactic/ground.hthr", ..case("ground, calls", 2, |n| format!("fn f({}: Bool) → Nat {{ {} }}\ntheorem t({0}: Bool, h: f({0}) < 5, k: 5 <= f({0})): Empty {{ by ground(h, k, f) }}",
        join(n, ", ", |i| format!("b{i}")), join(n, " + ", |i| format!("(if b{i} {{ {} }} else {{ 0 }})", i + 1)))) },
    Case { import: "std/tactic/ground.hthr", ..case("ground, shared sums", 3, shared_sums) },
    // The type of `s` is only known once the whole call is read.
    Case { import: "std/tactic/ground.hthr", ..case("ground, a hole around it", 4, |n| format!("record Has(m: Nat) {{ {} }}\ntheorem t(m: Nat, a: Has(m)): Has(m) {{ Has({}) }}",
        join(n, ", ", |i| format!("f{i}: Nat::eq_bool(m, {i}) == true → {i} < {}", i + 1)), join(n, ", ", |i| format!("f{i} = λ s => a.f{i}(by ground(s))")))) },
    case("ring", 2, |n| format!("theorem t({}: Nat): {} == {} {{ by ring }}",
        join(n + 1, ", ", |i| format!("x{i}")), join(n + 1, " + ", |i| format!("x{i}")), join(n + 1, " + ", |i| format!("x{}", n - i)))),
    Case { import: "std/tactic/arith/ring.hthr", ..case("ring, large numbers", 100, |n| format!("theorem t(k: Nat): (k + {n}) * (k + {n}) == k * k + {} * k + {} {{ by ring }}", 2 * n, n * n)) },
    // In the second sum each unknown comes before all the others.
    Case { import: "std/tactic/arith/ring.hthr", ..case("ring, many unknowns", 4, |n| format!("theorem t<K: CommRing>({}: K): {} ≈ {} {{ by ring }}",
        join(n, ", ", |i| format!("x{i}")), join(n, " + ", |i| format!("x{i}")), join(n, " + ", |i| format!("x{}", n - 1 - i)))) },
    Case { import: "std/order.hthr", ..case("calc", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ calc {{ {} }} }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({})", i + 1)),
        join(n, ", ", |i| match i { 0 => "a(0) == a(1) := h0".into(), _ => format!("== a({}) := h{i}", i + 1) }))) },
    Case { import: "std/data/bitvec/core.hthr", ..case("word arithmetic", 50, |n| format!("fn f(a0, a1: BitVec(64)) → BitVec(64) {{ {} a{} }}",
        join(n, " ", |i| format!("let a{} = BitVec::add(a{}, a{i});", i + 2, i + 1)), n + 1)) },
    Case { import: "std/data/bitvec/core.hthr", ..case("choices in a row", 50, |n| format!("fn f(a0, a1: BitVec(64)) → BitVec(64) {{ {} a{} }}",
        join(n, " ", |i| format!("let a{2} = match BitVec::unsigned_lt_bit(a{1}, a{0}) {{ true => BitVec::add(a{0}, a{1}), false => a{0} }};", i, i + 1, i + 2)), n + 1)) },
    Case { import: "std/tactic/bv_decide.hthr", ..case("bv_decide", 4, |n|
        format!("theorem t(x, y: BitVec({n})): BitVec::add(x, y) == BitVec::add(y, x) {{ by bv_decide }}")) },
    // The arithmetic proof of two's complement can be independent of width.
    Case { import: "std/tactic/bv_decide.hthr", ..case("bv_decide, carries", 32, |n|
        format!("theorem t(x: BitVec({n})): BitVec::neg(x) == BitVec::add(BitVec::complement(x), BitVec::of_nat(1)) {{ by bv_decide }}")) },
    Case { import: "std/tactic/bv_decide.hthr", ..case("bv_decide, carry out", 32, carry_out) },
    // The source and proof each add one application per doubling.
    Case { import: "std/tactic/bv_decide.hthr", ..case("bv_decide, shared sums", 3, shared_word_sums) },
    case("evaluated recursion", 100, |n| format!("fn twice(n: Nat) → Nat {{ match n {{ Zero => 0, Succ(m) => Succ(Succ(twice(m))) }} }}\ntheorem t: twice({n}) == {} {{ Refl() }}", 2 * n)),
    // Each number is one more than the one before, and two comparisons read it.
    Case { import: "std/data/list/list.hthr", ..case("numbers of a range", 50, |n| format!("fn from(x, n: Nat) → List<Nat> {{ match n generalizing (x) {{ Zero => Nil, Succ(m) => Cons(x, from(Succ(x), m)) }} }}
fn below(xs: List<Nat>) → Bool {{ match xs {{ Nil => true, Cons(x, ys) => Nat::le_bool(x, {n}) && Nat::le_bool(x, {n}) && below(ys) }} }}
theorem t: below(from(0, {n})) == true {{ Refl() }}")) },
    case("nested calls", 20, |n| format!("fn f(x: Nat) → Nat {{ {}x{} }}", "Succ(".repeat(n), ")".repeat(n))),
    case("number patterns", 10, |n| format!("fn code(x: Nat) → Nat {{ match x {{ {}, _ => 0 }} }}", join(n, ", ", |i| format!("{i} => {}", n - i)))),
    case("nested patterns", 4, |n| format!("fn deep(x: Nat) → Nat {{ match x {{ {}, _ => 0 }} }}",
        join(n, ", ", |i| format!("{}Zero{} => {i}", "Succ(".repeat(i), ")".repeat(i))))),
    case("class bounds", 20, |n| format!("class C<A> {{ op as +: A → A → A }}\nfn g0<A: C>(x: A) → A {{ x + x }}\n{}",
        join(n, "\n", |i| format!("fn g{}<A: C>(x: A) → A {{ g{i}(x) + g{i}(x) }}", i + 1)))),
    case("grind", 4, |n| format!("axiom f(n: Nat): Nat;\ntheorem t({}: Nat, {}): f(a0) == f(a{n}) {{ by grind }}",
        join(n + 1, ", ", |i| format!("a{i}")), join(n, ", ", |i| format!("h{i}: a{i} == a{}", i + 1)))),
    Case { import: "std/data/list/list.hthr", ..case("list literal", 50, |n| format!("fn xs → List<Nat> {{ [{}] }}", join(n, ", ", |i| i.to_string()))) },
    // Each reads the variable that the one before may have changed.
    Case { import: "std/core/bool.hthr", ..case("ifs that change it", 10, |n| format!("fn f(b: Bool, x: Nat) → Nat {{ let mut t = x; {} t }}", join(n, " ", |_| "if b { t := Succ(t); }".into()))) },
    Case { import: "std/core/bool.hthr", ..case("lets in ifs", 10, |n| format!("fn f(b: Bool, x: Nat) → Nat {{ let mut t = x; {} t }}",
        join(n, " ", |_| "if b { let u = Succ(t); t := Succ(u); }".into()))) },
    Case { import: "std/core.hthr", ..case("ifs that change two", 10, |n| format!("fn f(b: Bool, x: Nat) → Nat {{ let mut t = x; let mut s = x; {} s }}",
        join(n, " ", |_| "if b { t := Succ(t); s := t; }".into()))) },
    Case { import: "std/word.hthr", ..case("ifs that ask it", 10, |n| format!("fn f(x: u64) → u64 {{ let mut t = x; {} t }}",
        join(n, " ", |i| format!("if t < {} {{ t := t * 3; }}", i + 1)))) },
    // `v` puts an arm one level deeper than the value before it.
    Case { import: "std/core/option.hthr", ..case("matches that change it", 10, |n| format!("fn f(o: Option<Nat>, x: Nat) → Nat {{ let mut t = x; {} t }}",
        join(n, " ", |_| "match o { Some(v) => { t := Succ(t); }, None => {} }".into()))) },
    Case { import: "std/core/loop.hthr", ..case("statements in a loop", 10, |n| format!("fn sum(xs: List<Nat>) → Nat {{ let mut s := 0; for x in xs {{ {} }} s }}", join(n, " ", |_| "s := Succ(s);".into()))) },
    Case { import: "std/word.hthr", ..case("variables in a loop", 8, while_state) },
];
