//! What a user sees when a file does not check, with library imports in scope.
use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("heather-diagnostics-{}-{name}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) { fs::write(self.0.join(name), source).unwrap() }

    /// Output of a check run from this directory, and whether it passed.
    fn check(&self, args: &[&str]) -> (bool, String) {
        let out = Command::new(binary()).current_dir(&self.0).env("XDG_CACHE_HOME", self.0.join("home")).arg("check").args(args).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }

    fn refused(&self, source: &str) -> String {
        self.write("main.hthr", source);
        let (ok, text) = self.check(&["main.hthr", "--cache", "cache"]);
        assert!(!ok, "{source}: {text}");
        text
    }
}
fn copy(from: &std::path::Path, to: &std::path::Path) {
    fs::create_dir(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let to = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() { copy(&entry.path(), &to) } else { fs::copy(entry.path(), to).unwrap(); }
    }
}
impl Drop for Dir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[test]
fn errors_point_into_the_file_with_and_without_imports() {
    let dir = Dir::new("plain");
    dir.write("lib.hthr", "fn one -> Nat { 1 }");
    let mismatch = "fn f(b: Bool) -> Nat { b }";
    let expected = "error: type mismatch\nfn f(b: Bool) -> Nat { b }\n                       ^\nexpected: Nat\n   found: Bool\n";
    let bools = "inductive Bool { True, False }\n";
    assert_eq!(dir.refused(&format!("{bools}{mismatch}")), format!("main.hthr:2:24: {expected}"));
    let imported = dir.refused(&format!("import lib;\n{bools}{mismatch}"));
    assert_eq!(imported, format!("main.hthr:3:24: {expected}"));

    // The file at fault can be an imported one.
    dir.write("broken.hthr", "fn two -> Nat {\n    missing\n}\n");
    let text = dir.refused("import broken;\nfn f -> Nat { two }");
    assert_eq!(text, "broken.hthr:2:5: error: unknown name `missing`\n    missing\n    ^^^^^^^\n\
        1 error in 1 file. 1 other file was not checked, since it imports one with errors\n");
    let text = dir.refused("import lib;\nimport absent;");
    assert!(text.starts_with("main.hthr:2:1: error: cannot import absent ("), "{text}");
    let text = dir.refused("import std::nun;");
    assert!(text.contains("cannot import std::nun (") && text.ends_with("Did you mean `std::num`?\n"), "{text}");
}

/// A struct's constructor is `Type::mk`. It used to be `MkType`, which says so.
/// The type of `is` has a hole that only the statement fills. The two sides are
/// compared then, and the error is still about `is`.
#[test]
fn a_type_that_had_to_wait_is_reported_where_it_is_used() {
    let dir = Dir::new("waited");
    let proof = |call: &str| dir.refused(&format!("theorem t(on: Nat → Nat → Nat, first: (s: Nat → Nat) → (s(0) == 0 → Nat) → s == s, fives: (m: Nat) → on(5, m) == 0 → Nat): (λ (_: Nat) => on(7, 0)) == (λ (_: Nat) => on(7, 0)) {{\n    {call}\n}}"));
    let text = proof("first(_, λ is => fives(_, is))");
    assert!(text.contains("main.hthr:2:31: error: type mismatch\n") && text.contains("\nexpected: on(5, ?") && text.contains("\n   found: on(7, 0) == 0"), "{text}");
    // As it is without the hole
    let text = proof("first(λ _ => on(7, 0), λ is => fives(_, is))");
    assert!(text.contains("main.hthr:2:45: error: type mismatch\n") && text.contains("\nexpected: on(5, ?") && text.contains("\n   found: on(7, 0) == 0"), "{text}");
}

#[test]
fn constructors_have_one_name() {
    let dir = Dir::new("constructors");
    let boxed = "struct Box { x: Nat }\nstruct Two<A, B> { fst: A, snd: B }\n";
    dir.write("main.hthr", &format!("{boxed}namespace Deep {{ struct In {{ x: Nat }} fn one -> In {{ In::mk(1) }} }}
        fn nested(b: Two<Box, Box>) -> Nat {{ match b {{ Two::mk(Box::mk(x), Box::mk(_)) => x }} }}
        theorem same: Deep::one == Deep::In::mk(1) {{ Refl() }}"));
    let (ok, text) = dir.check(&["main.hthr", "--cache", "cache"]);
    assert!(ok, "{text}");
    let text = dir.refused(&format!("{boxed}fn f -> Box {{ MkBox(1) }}"));
    assert!(text.contains("unknown name `MkBox`. The constructor of a struct `Box` is `Box::mk`"), "{text}");
    let text = dir.refused(&format!("{boxed}fn f(b: Box) -> Nat {{ match b {{ Box::make(x) => x }} }}"));
    assert!(text.contains("`Box::make` isn't a constructor of `Box`"), "{text}");
}

/// An imported theorem is used like one from the same file: the goal says what a call leaves out,
/// and the goals that `apply` leaves have the names of its parameters.
#[test]
fn an_import_is_called_like_a_neighbour() {
    let dir = Dir::new("imported-calls");
    dir.write("base.hthr", "import std::core;
theorem back(a, b: Nat, h: a = b): b <= a { by omega }
theorem no_more(a, b: Nat, left: a <= b, right: b <= a): a = b { by omega }
");
    dir.write("main.hthr", "import std::core;
import self::base;
theorem turned(x, y: Nat, h: x = y): x <= y { back(_, _, h) }
theorem named(x, y, z: Nat, p: x <= z, r: z <= y, q: y + 1 <= x + 1): x = y {
    apply no_more;
    ?right := by omega;
    ?left := by omega;
}
");
    let (ok, text) = dir.check(&["main.hthr", "--cache", "cache"]);
    assert!(ok, "{text}");
}

/// `[]` and `[x, ..rest]` are patterns of lists, and of nothing else.
#[test]
fn list_patterns_say_what_they_take() {
    let dir = Dir::new("list-patterns");
    let library = ["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")];
    let refused = |source: &str| {
        dir.write("main.hthr", &format!("import std::core;\nimport std::data::list::list;\n{source}\n"));
        let (ok, text) = dir.check(&[&["main.hthr"], &library[..]].concat());
        assert!(!ok, "{source}: {text}");
        text
    };
    let text = refused("fn f(o: Option<Nat>) → Nat { match o { [] => 0, [x, ..t] => x } }");
    assert!(text.contains("main.hthr:3:40: error: `[…]` takes a list apart, and this is a `Option<Nat>`\n"), "{text}");
    let text = refused("fn f(xs: List<Nat>) → Nat { match xs { [..t] => 0 } }");
    assert!(text.contains("main.hthr:3:41: error: expected an item before `..`, as in `[x, ..rest]`, found `.`\n"), "{text}");
    let text = refused("theorem t(xs: List<Nat>): xs.len() = 3 { match xs { [] => ?none, [x, ..rest] => ?some } }");
    assert!(text.contains("goal: [x, ..rest].len() == 3\n"), "{text}");
}

/// `(a, b)` is the library's `Pair` with or without an expected type, and
/// waits for the type of an argument that isn't known yet.
#[test]
fn tuples_are_library_pairs() {
    let dir = Dir::new("tuples");
    dir.write("main.hthr", "import std::core;
theorem inferred(a, b: Nat): (a, b) = Pair::mk(a, b) { Refl() }
theorem nested(a: Nat): ((a, a), (a, true)).fst.snd = a { Refl() }
theorem listed(a: Nat): [(a, a)] = Cons(Pair::mk(a, a), Nil) { Refl() }
fn dependent(x: Nat, h: (n: Nat) → n = n) → Option<Sigma(λ (n: Nat) => n = n)> { Some((x, h(x))) }
theorem both(P, Q, R: Sort(0), h: P ∧ (Q ∧ R)): R ∧ (Q ∧ P) { match h { ⟨p, q, r⟩ => ⟨r, q, p⟩ } }
fn swap(p: Pair<Nat, Nat>) → Pair<Nat, Nat> { match p { (a, b) => (b, a) } }
theorem open(stop: Bool, a, b: Nat): (match stop { true => (a, b), false => (b, a) }).fst = (match stop { true => a, false => b }) {
    match stop { true => Refl(), false => Refl() }
}
");
    let library = ["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")];
    let (ok, text) = dir.check(&[&["main.hthr"], &library[..]].concat());
    assert!(ok, "{text}");
    dir.write("main.hthr", "import std::core;\nfn f(a: Nat) → Nat { (a, a) }\n");
    let (ok, text) = dir.check(&[&["main.hthr"], &library[..]].concat());
    assert!(!ok && text.contains("expected: Nat\n   found: Nat × Nat"), "{text}");
}

/// A failed proof is tried again with the arithmetic library. Whatever happens
/// to that attempt, the message is about the proof.
#[test]
fn a_mistake_in_a_proof_is_named_when_the_library_is_imported() {
    let dir = Dir::new("retry");
    dir.write("main.hthr", "import std::core;\ntheorem t(a, b: Nat): b == a { by rw(nonsense) }\n");
    let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
    assert!(!ok, "{text}");
    assert!(text.starts_with("main.hthr:2:38: error: unknown name `nonsense`"), "{text}");
}

#[test]
fn ring_says_how_the_sides_differ() {
    let dir = Dir::new("ring");
    let class = "import std::tactic::arith::ring;
class Number<K> extends CommRing<K> { lt as <: K → K → Sort }
";
    let lib = format!("{ROOT}/lib");
    let run = |theorem: &str| {
        dir.write("main.hthr", &format!("{class}{theorem}"));
        dir.check(&["main.hthr", "--root", &lib, "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    let (ok, text) = run("theorem a<K: Number>(x, y: K): (x + y) * (x - y) ≈ x * x - y * y { by ring }
        theorem b<K: Number>(a, b, x, y: K, h: a * x ≈ 1, g: b * y ≈ 1): b * a * (x - y) ≈ b - a { by ring(h, g) }
        theorem c<K: Number>(x, y, z: K, h: x ≈ y, g: x ≈ z): y ≈ z { by ring(h, g) }
        theorem d<K: Number>(x: K, f: K → K): f(x) * x + 0 ≈ x * f(x) { by ring }");
    assert!(ok, "{text}");
    for (theorem, reason) in [
        ("theorem a<K: Number>(x, y: K): x * y ≈ y { by ring }", "the two sides differ by x * y - y"),
        ("theorem a<K: Number>(x, y: K, h: x ≈ y): x * x ≈ y { by ring(h) }", "the two sides differ by"),
        ("theorem a<K: Number>(x, y: K, h: x < y): x ≈ y { by ring(h) }", "ring takes proofs of equations like the goal, and this proves `x < y`"),
    ] {
        let (ok, text) = run(theorem);
        assert!(!ok && text.contains(reason), "{theorem}: {text}");
    }
}

/// On `Nat` it takes numbers of any size, unless what it rests on isn't imported.
#[test]
fn ring_on_nat_says_what_is_missing() {
    let dir = Dir::new("ring-nat");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    for (source, reason) in [
        ("import std::num; theorem a(k: Nat): (k + 5) * (k + 5) = k * k + 10 * k + 24 { by ring }", "ring failed: the two sides differ by 1"),
        ("import std::num::nat; theorem a(k: Nat): k + 48 = 48 + k { by ring }", "`import std::tactic::arith::ring;` for any size"),
    ] {
        let (ok, text) = run(source);
        assert!(!ok && text.contains(reason), "{source}: {text}");
    }
    // The small kernel counts up to a million here, so this isn't in the library.
    let (ok, text) = run("import std::num::nat; import std::tactic::arith::ring;
        theorem a(k: Nat): (k + 1000000) * (k + 3) = k * k + 1000003 * k + 3000000 { by ring }");
    assert!(ok, "{text}");
}

/// `linarith` for any ordered ring adds up what is in scope and what it is given.
#[test]
fn linarith_adds_up_inequalities_of_any_ordered_ring() {
    let dir = Dir::new("linarith");
    let lib = format!("{ROOT}/lib");
    let run = |theorems: &str| {
        dir.write("main.hthr", &format!("import std::algebra::bound;\nimport std::algebra::field;\n{theorems}"));
        dir.check(&["main.hthr", "--root", &lib, "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    let (ok, text) = run("section<K: OrderedRing> {
        theorem chain({ x, y, z: K }, h: x < y, g: y <= z): x < z { by linarith }
        theorem divides({ x: K }, h: 0 < x + x + x): 0 < x { by linarith }
        theorem multiplies({ x, y, z: K }, h: x + x + y <= z + z + y): x + 1 <= z + 1 { by linarith }
        theorem rearranges(x, y: K): x + y <= y + x { by linarith }
        theorem both({ x, y: K }, h: x <= y, g: y <= x): x ≈ y { by linarith }
        theorem equations({ x, y, z: K }, h: x ≈ y + 1, g: y ≈ z): z < x { by linarith }
        theorem never({ x, y: K }, h: x < y): ¬(y + 1 <= x) { λ g => by linarith }
        theorem anything({ x, y, z: K }, h: x < y, g: y < x): z <= x { by linarith }
        theorem negated({ x, y: K }, h: ¬(x < y)): y <= x { by linarith }
        theorem named({ x, y, a, b: K }, h: Bound(x, a), g: Bound(y, b)): x - y <= a + b { by linarith }
        theorem given(x, y: K): x * y + x * y <= x * x + y * y { by linarith(K.square_nonneg(x - y)) }
        theorem bound({ x, y, a, b: K }, h: Bound(x, a), g: Bound(y, b)): Bound(x - y, a + b) { by linarith }
        theorem beside({ x, y: K }, { m, n: Nat }, h: x < y, g: m < n): x <= y ∧ m <= n { ⟨by linarith, by omega⟩ }
        theorem local({ x, y: K }, h: x < y): x < y + 1 { have g: y < y + 1 := by linarith; by linarith }
    }
    theorem half_way<K: OrderedField>({ e, x, y: K }, h: x <= e / (1 + 1), g: y < e / (1 + 1)): x + y < e { by linarith }");
    assert!(ok, "{text}");
    for (theorem, reason) in [
        ("theorem a<K: OrderedRing>({ x, y, z: K }, h: x < y, g: y <= z): z < x { by linarith }",
            "linarith failed: no sum of these gives z < x\n"),
        ("theorem a<K: OrderedRing>({ x, y, z: K }, h: x < y, g: y <= z): z < x { by linarith }", "\n  x < y\n  y <= z\n"),
        ("theorem a<K: OrderedRing>({ x, y: K }, h: x <= y): x < y { by linarith }", "no sum of these"),
        ("theorem a<K: OrderedRing>(x, y: K): x < y { by linarith }", "nothing here says anything about this order"),
        ("theorem a<K: OrderedRing>(x, y: K, n: Nat): x < y { by linarith(n) }", "linarith takes proofs of `<`, `<=` and `≈`, and this proves `Nat`"),
    ] {
        let (ok, text) = run(theorem);
        assert!(!ok && text.contains(reason), "{theorem}: {text}");
    }
}

/// Proofs that a call leaves out are looked up in scope.
#[test]
fn a_call_can_leave_out_proofs_that_are_in_scope() {
    let dir = Dir::new("scope");
    let lib = format!("{ROOT}/lib");
    let run = |source: &str| {
        dir.write("main.hthr", &format!("import std::algebra::field;\nimport std::core;\nimport std::tactic::ground;\n{source}"));
        dir.check(&["main.hthr", "--root", &lib, "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    let numbers = "prop inductive Has(x: Nat): List<Nat> → Sort { Here(xs: List<Nat>): Has(x, Cons(x, xs)), There(y: Nat, xs: List<Nat>, h: Has(x, xs)): Has(x, Cons(y, xs)) }
        fn at(x: Nat, xs: List<Nat>, h: Has(x, xs)) → Nat { x }
        fn takes(n: Nat, h: 0 < n) → Nat { n }
        fn plus(n, m: Nat) → Nat { n + m }
        theorem both_sides(n: Nat, h, g: 0 < n): 0 < n + 1 { by omega }
        theorem factor<K: OrderedField>({ c, e: K }, hc: 0 <= c, he: 0 < e): ∃ v: K, 0 < v ∧ c * v <= e { K.small_factor(c, e) }
        ";
    let (ok, text) = run(&format!("{numbers}section<K: OrderedField> {{
        theorem name({{ x: K }}, h: x < 0): 0 < -x {{ K.neg_pos }}
        theorem nested({{ x: K }}, h: 0 < x): 0 < -(-x) {{ K.neg_pos(K.neg_below) }}
        theorem taken_apart({{ x, y: K }}, h: x < 0 ∧ y < 1): 0 < -x {{ have ⟨neg, small⟩ := h; K.neg_pos }}
        // `a` starts at `x` too, but nothing goes on from `w`.
        theorem middle({{ x, y, z, w: K }}, a: x < w, h: x < y, g: y < z, b: x < z): x < z {{ K.lt_trans }}
        theorem all_of_it({{ x, y: K }}, h: 0 < x, near: ∀ z: K, 0 < z → z < y): x < y {{ near }}
        theorem before_a_tactic({{ m, u: K }}, hm: 0 <= m, hu: 0 < u): ∃ v: K, m * v <= u {{ let ⟨v, pv, hv⟩ := factor(_, _); ⟨v, by linarith⟩ }}
        fn inverse(x: K, h: x # 0) → K {{ K.inv(x, _) }}
    }}
    // Any proof will do in a theorem.
    theorem two(n: Nat, a, b: 0 < n): 0 < n + 1 {{ both_sides }}
    fn one(n: Nat, h: 0 < n) → Nat {{ takes(n, _) }}
    // Two proofs of the same thing: the older one, whatever comes after it.
    fn pair(n: Nat, h, g: 0 < n) → Nat {{ takes(n, _) }}
    theorem oldest(n: Nat, h, g: 0 < n): pair(n, h, g) = takes(n, h) {{ Refl() }}
    fn place(x: Nat, xs: List<Nat>, h: Has(x, xs)) → Nat {{ at(x, xs, _) }}"));
    assert!(ok, "{text}");
    for (source, reason) in [
        ("theorem t<K: OrderedField>({ x, y: K }, hx: 0 < x, hy: 0 <= y): 0 < x * y { K.mul_pos }",
            "error: `K.mul_pos` needs `0 < y`, and nothing in scope proves it\n"),
        ("theorem t<K: OrderedField>({ x, y: K }, hx: 0 < x, hy: 0 <= y): 0 < x * y { K.mul_pos }", "\nin scope:\n  hy: 0 <= y\n"),
        ("theorem t<K: OrderedField>({ x, y: K }, hx: 0 < x, hy: 0 <= y): 0 < x * y { K.mul_pos(hx, _) }",
            "error: `_` stands for a proof of `0 < y`, and nothing in scope proves it\n"),
        ("theorem t<K: OrderedField>({ x, y, z: K }, h: x < y, g: y <= z): x < z { K.lt_trans }", "and nothing in scope proves them together"),
        // `v` depends on which of the two it is.
        ("theorem t<K: OrderedField>({ m, u: K }, hm: 0 <= m, hu: 0 < u, hw: 0 < m): ∃ v: K, m * v <= u { let ⟨v, pv, hv⟩ := factor(_, _); ⟨v, by linarith⟩ }",
            "both `hw` and `hu` fit `_`, and what follows depends on which it is"),
        // A tactic says more about a value that it can't find.
        ("fn twice(n: Nat) → Nat { n + n }
        theorem named(n, r: Nat, e: twice(n) = r): r = twice(n) { by ground(e) }
        theorem t(n: Nat, h: n = 1): 2 = twice(n) { let e := named(n, _, by ground(h, twice)); by ground(h, twice) }", "ground: the goal isn't known in full: twice(n) == ?"),
        // Data is never looked up (including unmarked indexed inductives without `prop`).
        ("fn guess(n: Nat) → Nat { plus(n, _) }", "unsolved hole `_`"),
        ("inductive HasData(x: Nat): List<Nat> → Sort { HereData(xs: List<Nat>): HasData(x, Cons(x, xs)) }
        fn at_data(x: Nat, xs: List<Nat>, h: HasData(x, xs)) → Nat { x }
        fn place_data(x: Nat, xs: List<Nat>, h: HasData(x, xs)) → Nat { at_data(x, xs, _) }", "unsolved hole `_`"),
        // `k` is tried as `λ x. x + x`, which is wrong here. Without that nothing fills it.
        ("struct Is(n: Nat) { any: Nat }
        theorem same(k: Nat → Nat, x: Nat, h: Is(k(x)), one: k(1) = x + x, two: k(2) = x + x): x = x { Refl() }
        theorem always(x: Nat, h: Is(x + x)): x = x { same(_, x, h, Refl(), Refl()) }", "unsolved hole `_`"),
    ] {
        let (ok, text) = run(&format!("{numbers}{source}"));
        assert!(!ok && text.contains(reason), "{source}: {text}");
    }
}

/// `h: P := by omega` runs at each call that leaves `h` out, also in a file that
/// doesn't mention `omega`.
#[test]
fn a_default_tactic_runs_at_the_call() {
    let dir = Dir::new("default");
    // The files import each other, so they share a root with the library.
    copy(format!("{ROOT}/lib/std").as_ref(), &dir.0.join("std"));
    let run = |file: &str, source: &str| {
        dir.write(file, source);
        dir.check(&[file, "--root", ".", "--cache", "cache"])
    };
    let base = "import std::num;
theorem small(n, d: Nat, pos: 0 < d := by omega): 0 < n + d { by omega }
fn first(n, d: Nat, pos: 0 < d := by omega) → Nat { n }
theorem any<A>(x: A, n: Nat, pos: 0 < n := by omega): x = x ∧ 0 < n { ⟨Refl(), pos⟩ }
theorem down(n, d: Nat, pos: 0 < d := by omega): 0 < n + d {
    match n { Zero => by omega, Succ(k) => { have h: 0 < k + d := down(k, d); by omega } }
}
theorem given(n, d: Nat, h: 0 < d): 0 < n + d { small(n, d, pos := h) }
";
    let (ok, text) = run("base.hthr", base);
    assert!(ok, "{text}");
    let client = "import base;
theorem number(n: Nat): 0 < n + 3 { small(n, 3) }
theorem from_scope(n, d: Nat, h: 5 < d): 0 < n + d { small }
theorem generic(n: Nat, h: 2 < n): n = n ∧ 0 < n { any(n, n) }
fn value(n, d: Nat, h: 3 < d) → Nat { first(n, d) }
theorem same(n, d: Nat, h: 0 < d): first(n, d) = n { Refl() }
";
    // Once from source and once with everything but the client in the cache.
    for change in ["", "theorem more(n: Nat): 0 < n + 1 { small }\n"] {
        let (ok, text) = run("client.hthr", &format!("{client}{change}"));
        assert!(ok, "{text}");
    }
    let (ok, text) = run("main.hthr", "import base;\ntheorem t(n, d: Nat, h: 0 <= d): 0 < n + d { small(n, d) }\n");
    assert!(!ok && text.contains("error: `small` needs `0 < d`. Nothing in scope proves it, nor does `by omega`:\n"), "{text}");
    assert!(text.contains("counterexample to 0 < d [d = 0]"), "{text}");
    for (tactic, reason) in [
        ("omega(n)", "this tactic runs at each call that leaves the argument out"),
        ("nonsense", "unknown tactic `nonsense`"),
    ] {
        let (ok, text) = run("main.hthr", &format!("import std::num;\ntheorem t(n, d: Nat, pos: 0 < d := by {tactic}): 0 < n + d {{ by omega }}\n"));
        assert!(!ok && text.contains(reason), "{tactic}: {text}");
    }
}

#[test]
fn syntax_errors_quote_the_source() {
    let dir = Dir::new("syntax");
    dir.write("lib.hthr", "");
    for (source, expected) in [
        ("fn f -> Nat { let x = }", "main.hthr:1:23: error: expected expression, found `}`"),
        ("fn f -> Nat { 0", "found the end of the file"),
        ("fn f -> Nat { 0 }\nimport lib;", "main.hthr:2:1: error: `import` must come before every declaration"),
    ] {
        let text = dir.refused(source);
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn rejected_proofs_say_which_expression_and_why() {
    let dir = Dir::new("proofs");
    for (source, expected) in [
        ("theorem t: 2 == 3 { Refl() }",
            "main.hthr:1:21: error: `Refl()` proves an equality only when both sides compute to the same value\n\
             theorem t: 2 == 3 { Refl() }\n                    ^^^^^^\n goal: 2 == 3\n left: 2\nright: 3\n"),
        // The kernel rejects the whole theorem. The report names the arm.
        ("theorem t(n: Nat): n == n {\n    match n {\n        Zero => Refl(),\n        Succ(k) => t(k),\n    }\n}",
            "main.hthr:4:20: error: type mismatch\n        Succ(k) => t(k),\n                   ^^^^\nexpected: Succ(k) == Succ(k)\n   found: k == k\n"),
        ("theorem t(n: Nat, h: n == 2): 3 == n { h }",
            "main.hthr:1:40: error: type mismatch\ntheorem t(n: Nat, h: n == 2): 3 == n { h }\n                                       ^\nexpected: 3 == n\n   found: n == 2\n"),
        ("theorem t: 1 == 1 { refl }",
            "main.hthr:1:21: error: unknown name `refl`. Write `Refl()` for a proof by computation\ntheorem t: 1 == 1 { refl }\n                    ^^^^\n"),
    ] {
        assert_eq!(dir.refused(source), expected);
    }
}

#[test]
fn running_out_of_fuel_is_not_a_rejection() {
    let dir = Dir::new("fuel");
    // Doubling a unary number is cheap to state and too long to compare.
    let twice = "fn twice(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(Succ(twice(k))) } }\n\
                 fn power(n: Nat) -> Nat { match n { Zero => 1, Succ(k) => twice(power(k)) } }\n";
    let small = format!("{twice}theorem t(): power(4) == 16 {{ Refl() }}");
    dir.write("main.hthr", &small);
    let (ok, text) = dir.check(&["main.hthr"]);
    assert!(ok, "{text}");
    let wrong = dir.refused(&small.replace("== 16", "== 17"));
    assert!(wrong.contains("left: 16\nright: 17"), "{wrong}");
    // Neither the true nor the false statement is decided.
    for value in [16_777_216, 16_777_217] {
        let text = dir.refused(&format!("{twice}theorem t(): power(24) == {value} {{ Refl() }}"));
        assert!(text.starts_with("main.hthr:3:"), "{text}");
        assert!(text.contains("error: the kernel ran out of steps before it could decide this declaration. It may still be correct."), "{text}");
        assert!(!text.contains("rejected"), "{text}");
    }
}

#[test]
fn omega_and_holes_use_source_names() {
    let dir = Dir::new("omega");
    let cache = format!("{ROOT}/target/k1-cache");
    let root = format!("{ROOT}/lib");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", &cache]);
        assert!(!ok);
        assert!(!text.contains('#'), "{text}");
        text
    };
    let text = run("import std::num;\ntheorem t(low, high: Nat, h: low <= high): high <= low { by omega }");
    assert!(text.starts_with("main.hthr:2:58: error: omega: counterexample to high <= low ["), "{text}");
    // The numbers have to agree with every hypothesis, also with one of two cases.
    let choices = |n: usize| ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k"][..n].to_vec();
    let sum = |n: usize, claim: &str| run(&format!("import std::core;\ntheorem t({}: Nat, {}): {} {claim} {{ by omega }}", choices(n).join(", "),
        choices(n).iter().map(|x| format!("h{x}: {x} == 0 ∨ {x} == 2")).collect::<Vec<_>>().join(", "), choices(n).join(" + ")));
    assert!(sum(3, "!= 4").contains("omega: counterexample to a + b + c != 4 [a = 2, b = 2, c = 0]"), "{}", sum(3, "!= 4"));
    // This is true, but takes too many cases.
    assert!(sum(11, "!= 21").contains("error: omega: gave up after 512 cases"), "{}", sum(11, "!= 21"));
    let text = run("import std::num;\ntheorem t(low, high: Nat, h: low < high): low < high + 1 { ?goal }");
    assert!(text.ends_with("goal: low < high + 1\ncontext:\n  low: Nat\n  high: Nat\n  h: low < high\n"), "{text}");
    let text = run("import std::num;\ntheorem t: 2 * 3 == 7 { Refl() }");
    assert!(text.contains("goal: 2 * 3 == 7\n left: 6\nright: 7"), "{text}");
}

#[test]
fn a_bad_literal_says_what_is_wrong() {
    let dir = Dir::new("literals");
    let cache = format!("{ROOT}/target/k1-cache");
    let root = format!("{ROOT}/lib");
    for (literal, reason) in [
        (r#""a\q""#, "unknown escape in this literal"),
        (r#""\xff""#, r"`\x` above 7F is a byte and not a character: write `\u{..}`"),
        (r#""\u{D800}""#, "this code is not a character"),
        ("b'é'", r"a byte literal holds ASCII characters and `\x` escapes"),
        (r#"b"\u{41}""#, "unknown escape in this literal"),
    ] {
        dir.write("main.hthr", &format!("import std::text::string;\nimport std::data::bitvec::core;\nfn x → String {{ {literal} }}"));
        let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", &cache]);
        assert!(!ok && text.starts_with(&format!("main.hthr:3:17: error: {reason}\n")), "{text}");
    }
    dir.write("main.hthr", "fn x → Unit { \"a\" }");
    let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", &cache]);
    assert!(!ok && text.contains("this literal needs the library's `Char`: import std::text::string"), "{text}");
}

#[test]
fn help_covers_every_command() {
    let run = |args: &[&str]| {
        let out = Command::new(binary()).args(args).output().unwrap();
        (out.status.code(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    };
    let (code, overview) = run(&["--help"]);
    assert_eq!(code, Some(0));
    assert_eq!(run(&["help"]), (code, overview.clone()));
    let commands: Vec<_> = overview.lines().skip_while(|l| *l != "Commands:").skip(1)
        .take_while(|l| !l.is_empty()).map(|l| l.split_whitespace().next().unwrap()).collect();
    assert!(commands.contains(&"check") && commands.contains(&"build"), "{overview}");
    for command in commands {
        let page = run(&[command, "--help"]);
        assert!(page.0 == Some(0) && page.1.contains(&format!("Usage: heather {command}")), "{page:?}");
        assert_eq!(run(&["help", command]), page);
    }
    let (code, text) = run(&["check", "--frobnicate", "x.hthr"]);
    assert!(code != Some(0) && text.contains("--frobnicate") && text.contains("heather check --help"), "{text}");
}

#[test]
fn a_measure_says_why_it_was_refused() {
    let dir = Dir::new("measure");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
        assert!(!ok, "{source}: {text}");
        text
    };
    for (body, reason) in [
        // The arm without the call is the one that knows `0 < i`.
        ("if 0 < i { 0 } else { f(i - 1) }", "decreases proof failed for `f`: omega: counterexample to "),
        // The test is about something else.
        ("if i == 3 { 0 } else { f(i - 1) }", "decreases proof failed for `f`: omega: counterexample to "),
        ("if i == 3 || 5 < i || i < 2 { f(i - 1) } else { 0 }", "decreases proof failed for `f`: omega: counterexample to "),
        ("let g = f; 0", "recursive reference to `f` must be directly called"),
        ("if i != 0 { f() } else { 0 }", "recursive call to `f` is missing the argument `i`"),
    ] {
        let text = run(&format!("import std::core;\nfn f(i: Nat) → Nat decreases i {{ {body} }}"));
        assert!(text.starts_with("main.hthr:2:") && text.contains(reason), "{body}: {text}");
    }
    let text = run("import std::core;\naxiom P: Sort;\nfn f(i: Nat) → Nat decreases i { if P { f(i - 1) } else { 0 } }");
    assert!(text.contains("this proposition has no `Decide` instance, so it can't be tested: P"), "{text}");
    let text = run(&format!("import std::core;\nfn f(i: Nat) → Nat decreases i {{ if {}i = 0 {{ f(i - 1) }} else {{ 0 }} }}", "i = 0 ∧ ".repeat(24)));
    assert!(text.contains("no `Decide` instance was found for this proposition, since the search stops after 24 instances that need one another: i == 0"), "{text}");
    dir.write("bare.hthr", "fn f(i: Nat) → Nat decreases i { if 0 < i { f(i - 1) } else { 0 } }");
    let text = dir.check(&["bare.hthr", "--cache", "cache"]);
    assert!(!text.0 && text.1.contains("Add `import std::core;`"), "{}", text.1);
}

#[test]
fn loops_compute_and_have_equations() {
    let dir = Dir::new("loops");
    dir.write("main.hthr", include_str!("loops.hthr"));
    let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
    assert!(ok, "{text}");
}

#[test]
fn a_let_is_computed_once() {
    let dir = Dir::new("lets");
    dir.write("main.hthr", include_str!("lets.hthr"));
    let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
    assert!(ok, "{text}");
}

#[test]
fn a_loop_says_why_it_was_refused() {
    let dir = Dir::new("loop");
    let library = [&format!("{ROOT}/lib"), &format!("{ROOT}/target/k1-cache")];
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", library[0], "--cache", library[1]]);
        assert!(!ok, "{source}: {text}");
        text
    };
    for (body, reason) in [
        // The measure goes up, or the test doesn't bound it.
        ("while x != 0 decreasing x { x = Succ(x); }", "while decrease proof failed: omega: counterexample to "),
        ("while x == 3 decreasing y { x = x - 1; }", "while decrease proof failed: omega: counterexample to "),
        // One arm leaves the measure as it was.
        ("while 0 < x decreasing x { if y == 0 { x = x - 1; } else { y = 0; } }", "while decrease proof failed: omega: counterexample to "),
        // The distance is found, and doesn't go down.
        ("while 0 < x { x = x + 1; }", "nothing shows that this loop ends: counterexample to "),
        ("while x < y { }", "nothing shows that this loop ends: counterexample to "),
        ("while x == 3 { x = x - 1; }", "nothing in this condition is a distance that could go down"),
        ("while f(x) decreasing x { x = x - 1; }", "no `Decide` instance"),
        ("for i in 3 { i = 1; }", "local var"),
        ("for i in true { x = i; }", "`for` can't go over `Bool`. It takes a number, a list, or a type with an instance of `Operator::Count`"),
        ("for i in 2 { let wrong: i == 0 = Refl(); }", "`Refl()` proves an equality only when both sides compute to the same value"),
    ] {
        let source = format!("import std::core;\naxiom f(n: Nat): Sort;\nfn g(a, b: Nat) → Nat {{\n    var x = a; var y = b;\n    {body}\n    x\n}}");
        let text = run(&source);
        assert!(text.starts_with("main.hthr:5:") && text.contains(reason), "{body}: {text}");
    }
    // A loop in a function with a measure.
    for (body, reason) in [
        ("while f > 0 decreasing x { x = x - 1; }", "recursive reference to `f` must be directly called"),
        ("while x > 0 decreasing f { x = x - 1; }", "recursive reference to `f` must be directly called"),
        ("while x > 0 decreasing x { x = f; }", "recursive reference to `f` must be directly called"),
        ("for f in f { x = f; }", "recursive reference to `f` must be directly called"),
        ("for i in n { x = f(i); }", "this loop calls `f` with a value that changes in the loop, so the equation `f_eq` can't be proved."),
        ("for i in n { x = f(n); }", "decreases proof failed for `f`: omega: counterexample to "),
    ] {
        let text = run(&format!("import std::core;\nfn f(n: Nat) → Nat decreases n {{ var x = n; {body} x }}"));
        assert!(text.starts_with("main.hthr:2:") && text.contains(reason), "{body}: {text}");
    }
    // A loop that takes everything from an input.
    for (import, params, body, reason) in [
        ("", "xs: &mut List<Nat>", "for x in &mut xs { }", "main.hthr:3:42: error: `for x in &mut …` needs `std::core::source`. Import it"),
        ("import std::core::source; ", "xs: &mut List<Nat>", "for x in &mut xs { }", "main.hthr:3:42: error: nothing comes from a `List<Nat>`. Say what does with an instance of `Operator::Source`"),
        ("import std::core::source; ", "xs: List<Nat>", "for x in &mut xs { }", "main.hthr:3:37: error: `xs` can't be lent, since it isn't `mut`"),
        ("import std::core::source; ", "xs: &mut List<Nat>", "for x in &mut xs { let y = xs; }", "error: this loop takes everything that comes from `xs`, so its body can't use `xs`"),
    ] {
        let text = run(&format!("import std::core;\n{import}import std::data::list::core;\nfn f({params}) {{ {body} }}"));
        assert!(text.contains(reason), "{body}: {text}");
    }
    let text = run("import std::core;\nnamespace f { fn loop() → Nat { 0 } }\nfn f(n: Nat) → Nat { for i in n { } n }");
    assert!(text.contains("main.hthr:3:") && text.contains("the loop here is declared as `f::loop`, but this module already declares that name"), "{text}");
    dir.write("bare.hthr", "fn f(n: Nat) → Nat { var x = 0; for i in n { x = i; } x }");
    let text = dir.check(&["bare.hthr", "--cache", "cache"]);
    assert!(!text.0 && text.1.contains("Add `import std::"), "{}", text.1);
}

#[test]
fn ownership_words_are_refused() {
    let dir = Dir::new("ownership");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    let twice = |word: &str| run(&format!(
        "import std::core;\nimport std::data::list::core;\n{word}fn twice(xs: List<Nat>) → Pair<List<Nat>, List<Nat>> {{ Pair::mk(xs, xs) }}"));
    for word in ["owned", "runtime"] {
        let (ok, text) = twice(&format!("{word} "));
        assert!(!ok && text.starts_with(&format!("main.hthr:3:1: error: expected declaration, found `{word}`")), "{text}");
        // Also with a measure, and in a namespace.
        let (ok, text) = run(&format!("namespace A {{\n{word} fn f(n: Nat) → Nat decreases n {{ match n {{ Zero => 0, Succ(k) => f(k) }} }}\n}}"));
        assert!(!ok && text.starts_with(&format!("main.hthr:2:1: error: expected declaration, found `{word}`")), "{text}");
    }
    let (ok, text) = twice("");
    assert!(ok, "{text}");
}

#[test]
fn lending_computes() {
    let dir = Dir::new("lending");
    dir.write("main.hthr", include_str!("lending.hthr"));
    let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
    assert!(ok, "{text}");
}

/// Each refusal names its reason, at the place in the source that has to change.
#[test]
fn lending_says_why_it_was_refused() {
    let known = "import std::core;
struct App { log: Nat, out: Nat }
struct Deep { app: App, n: Nat }
record Even { n: Nat, twice: Nat, even: twice == n + n }
class Write<W> { write: &mut W → Nat → Unit }
fn bump(x: &mut Nat) { x = x + 1; }
fn next(x: &mut Nat) → Nat { let old = x; x = x + 1; old }
fn both(x: &mut Nat, k: Nat, y: &mut Nat) { x = x + k; y = y + k; }
fn mixed(a: &mut App, n: &mut Nat) { }
fn plain(n: Nat) → Nat { n }
fn App::note(self: &mut App) { bump(&mut self.log); }
";
    // The source, where the message points, and what it says.
    let refused = [
        // Places that overlap.
        ("fn f(n: &mut Nat) { both(&mut n, 1, &mut n); }", "n); }", "one call can't lend `n` twice"),
        ("fn f(d: &mut Deep) { mixed(&mut d.app, &mut d.app.log); }", "d.app.log", "can't lend both `d.app` and `d.app.log`, since `d.app.log` is part of `d.app`"),
        ("fn f(d: &mut Deep) { mixed(n = &mut d.app.log, a = &mut d.app); }", "d.app.log", "can't lend both `d.app` and `d.app.log`"),
        // What isn't a place, or can't change.
        ("fn f(n: Nat) { bump(&mut n); }", "n); }", "`n` can't be lent, since it isn't `mut`. Copy it with `let mut n = n;`"),
        ("fn f(n: Nat) { let m = n; bump(&mut m); }", "m); }", "Declare it with `let mut m`"),
        ("fn f(n: Nat) { bump(&mut 5); }", "5", "only a variable or a field of one can be lent"),
        ("fn f(xs: &mut List<Nat>) { bump(&mut xs[0]); }", "xs[0]", "an element can't be lent yet"),
        ("fn f(n: &mut Nat) { bump(&mut n.nope); }", "nope", "`nope` can't be lent: only a record has fields that can change"),
        ("fn f(a: &mut App) { bump(&mut a.nope); }", "nope", "unknown field `nope` on `App`"),
        ("fn f(p: &mut Sigma(λ (n: Nat) => n == 3)) { bump(&mut p.fst); }", "p.fst", "the first part can't be lent by itself, since the type of the second depends on it"),
        ("fn f(e: &mut Even) { bump(&mut e.twice); }", "e.twice", "`twice` can't be lent by itself, since `even` of `Even` says something about it"),
        ("fn f(n: Nat) { bump(&mut nope); }", "nope", "unknown name `nope`"),
        ("fn f(n: &mut Nat) { nope(&mut n); }", "nope", "unknown name `nope`"),
        ("fn f(n: &mut Nat) → Nat { let p = &mut n; 1 }", "&mut n; 1", "`&mut` goes on an argument of a call"),
        // The call and the function have to agree.
        ("fn f(n: &mut Nat) { both(&mut n, 1, n); }", "n); }", "`both` changes `y`, so lend it: write `&mut n`"),
        ("fn f(n: &mut Nat) { both(&mut n, 1, 2); }", "2", "`both` changes `y`, so this has to be a variable or a field of one"),
        ("fn f(n: &mut Nat) { both(&mut n, &mut n, &mut n); }", "&mut n, &mut n); }", "`both` doesn't change `k`. Write it without `&mut`"),
        ("fn f(n: &mut Nat) → Nat { plain(&mut n) }", "&mut n) }", "`plain` takes nothing as `&mut`"),
        ("fn f(g: Nat → Nat) { let mut n = 1; g(&mut n); }", "&mut n); }", "`g` is a value here, and only a `fn` or a field says what it changes"),
        ("fn f(n: &mut Nat) { both(&mut n, 1); }", "both(", "this call of `both` lends nothing for `y`"),
        ("inductive Unit { one } fn f(n: &mut Nat) → Unit { }", "fn f", "`Unit` as the result of a function with `&mut` has to be the built-in one"),
        // Nothing that comes back is lost.
        ("fn f(n: &mut Nat) { bump(n); }", "bump(n)", "this call returns the new value of `x`, which would be lost here"),
        ("fn f(n: &mut Nat) { next(&mut n); }", "next(", "`next` also gives an answer, which would be lost here"),
        ("fn f(n: &mut Nat) { plain(n); }", "plain(", "`plain` changes nothing that is lent to it"),
        // When it runs.
        ("fn f(n: &mut Nat) → Nat { n + next(&mut n) }", "n + next", "`n` is read here before a call in the same statement changes it"),
        ("fn f(n: &mut Nat, b: Bool) → Bool { b && next(&mut n) == 0 }", "n) == 0", "`n` can't be changed here, since this may run later, more than once or not at all"),
        ("fn f(n: &mut Nat) → Nat → Nat { λ k => next(&mut n) }", "n) }", "`n` can't be changed here"),
        ("fn f(n: &mut Nat) { while 0 < next(&mut n) decreases n { n = n - 1; } }", "0 < next", "the condition of a loop can't change `n`"),
        ("fn f(b: Bool, n: &mut Nat) → Nat { let r = if b { next(&mut n) } else { 0 }; r + 1 }", "if b", "this gives a value and also changes `n`. Write the type of the value"),
        // Methods.
        ("fn f(a: App) { a.note(); }", "a.note", "`a` can't be lent, since it isn't `mut`"),
        ("fn f(a: App) { App(log = 1, out = 2).note(); }", "App(log", "`note` changes the value before the dot, so that has to be a variable or a field of one"),
        ("fn f<W: Write>(w: W) { w.write(3); }", "w.write", "`w` can't be lent, since it isn't `mut`"),
        ("fn f<W>(inst to: Write<W>, w: &mut W) { to.write(w, 3); }", "to.write", "this call returns the new value of what it takes"),
        // Where `&mut` may stand.
        ("fn f(mut n: &mut Nat) { }", "&mut Nat", "leave out the `mut` before it"),
        ("fn f(n: &mut Nat := 3) { }", "n: &mut", "a `&mut` parameter has no default"),
        ("fn f(implicit n: &mut Nat) { }", "&mut Nat", "only an explicit parameter can be `&mut`"),
        ("theorem f(n: &mut Nat): n == n { Refl() }", "&mut Nat", "only a `fn` takes `&mut`"),
        ("axiom f(n: &mut Nat): n == n;", "&mut Nat", "only a `fn` takes `&mut`"),
        ("fn f(n: Nat) → &mut Nat { n }", "&mut Nat", "`&mut` isn't part of a type here"),
        ("fn f(g: (&mut Nat) → Nat) { }", "(&mut Nat)", "`&mut` isn't part of a type here"),
        ("fn f(n: Nat) → Nat { let g = λ (m: &mut Nat) => m; n }", "&mut Nat", "`&mut` goes on a parameter of a `fn`"),
        // Statements and proofs of theorems go by the same rules.
        ("theorem f(n: Nat): both(&mut n, 1, &mut n); n == n { Refl() }", "n); n == n", "one call can't lend `n` twice"),
        ("theorem f(n: Nat): next(&mut n); n == n { Refl() }", "next(", "`next` also gives an answer"),
        ("theorem f(n: Nat): let m = n; bump(&mut m); m == n { Refl() }", "m); m", "Declare it with `let mut m`"),
        ("theorem f(n: Nat): n == next(&mut n) { Refl() }", "n == next", "`n` is read here before"),
        ("theorem f(n: Nat): n == n → next(&mut n) == 1 { λ _ => Refl() }", "n) == 1", "`n` can't be changed here"),
        ("theorem f(a: App): bump(&mut a.log); bump(a.out); a == a { Refl() }", "bump(a.out)", "this call returns the new value of `x`"),
        ("theorem f(n: Nat): n == n { both(&mut n, 1, &mut n); Refl() }", "n); Refl", "one call can't lend `n` twice"),
        ("theorem f(n: Nat): n == n { let m = n; bump(&mut m); Refl() }", "m); Refl", "Declare it with `let mut m`"),
        ("theorem f(n: Nat): { bump(&mut n); } { Refl() }", "{ bump", "expected a claim after these statements"),
        ("theorem f(n: Nat): bump(&mut n);", "", "expected a proof in place of `;`, or a claim after it"),
    ];
    let dir = Dir::new("lend");
    let line = known.lines().count() + 1;
    std::thread::scope(|scope| for part in 0..4 {
        let (dir, refused) = (&dir, &refused);
        scope.spawn(move || for (i, (source, at, reason)) in refused.iter().enumerate().filter(|(i, _)| i % 4 == part) {
            let file = format!("refused{i}.hthr");
            dir.write(&file, &format!("{known}{source}"));
            let (ok, text) = dir.check(&[&file, "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
            assert!(!ok && text.contains(reason), "{source}: {text}");
            // From the end, since the text can come before the place too.
            let column = source.rfind(at).map(|at| source[..at].chars().count() + 1).unwrap();
            assert!(text.starts_with(&format!("{file}:{line}:{column}: error: ")), "{source}: {column}: {text}");
        });
    });
}

/// A caller in another file has only the interface to go by, fresh or from the cache.
#[test]
fn a_module_says_what_it_lends() {
    let dir = Dir::new("lends");
    let library = "struct App { log: Nat, out: Nat }
class Write<W> { write: &mut W → Nat → Unit }
fn bump(x: &mut Nat) { x = Succ(x); }
fn App::note(self: &mut App) { bump(&mut self.log); }
fn twice<W>(inst to: Write<W>, w: &mut W) { w.write(3); w.write(4); }
";
    dir.write("lib.hthr", library);
    dir.write("main.hthr", "import lib;
fn use<W: Write>(app: &mut App) { app.note(); bump(&mut app.out); }
fn more<W: Write>(w: &mut W) { twice(&mut w); w.write(5); }
theorem used<W>(inst to: Write<W>, w: W): let was = w; more(&mut w); w == to.write(to.write(to.write(was, 3), 4), 5) { Refl() }
");
    for _ in 0..2 {
        let (ok, text) = dir.check(&["main.hthr", "--cache", "cache"]);
        assert!(ok, "{text}");
    }
    // The type of `bump` stays the same, but what it says about callers doesn't.
    dir.write("lib.hthr", &library.replace("fn bump(x: &mut Nat) { x = Succ(x); }", "fn bump(x: Nat) → Nat { Succ(x) }").replace("bump(&mut self.log)", "self = App(log = bump(self.log), out = self.out)"));
    let (ok, text) = dir.check(&["main.hthr", "--cache", "cache"]);
    assert!(!ok && text.contains("`bump` takes nothing as `&mut`"), "{text}");
}

/// Goals look like the source they came from. The left column of the table in
/// `docs/elaborator/small-elaborator-design.md` §5 is what they looked like.
#[test]
fn goals_print_as_source() {
    let dir = Dir::new("goals");
    let shows = |params: &str, statement: &str, goal: &str| {
        dir.write("main.hthr", &format!("import std::core;\nimport std::num::nat;\nimport std::data::list::list;\nimport std::text::string;\nimport std::word;
            struct App {{ log: Nat, out: Nat }}
            fn twice(a: App) -> App {{ a with {{ log = a.log + a.log }} }}
            fn sum(n: Nat) -> Nat {{ let mut t = 0; let mut i = 0; while i < n decreases n - i {{ t = t + i; i = i + 1; }} t }}
            theorem t({params}): {statement} {{ ?goal }}"));
        let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
        assert!(!ok, "{text}");
        let shown = text.lines().find_map(|line| line.strip_prefix("goal: ")).unwrap_or_else(|| panic!("{statement}: {text}"));
        assert_eq!(shown, goal, "{statement}");
    };
    // Each is written as it should be shown, except where a goal says more.
    for (params, statement) in [
        ("a: App", "twice(a).log == 7"),
        ("a: App", "twice(a with { log = 3 }).out == a.out"),
        ("n: Nat", "(if n < 3 { 1 } else { 2 }) == 1"),
        ("a, b: Nat", r#"(if a == b && !(a <= b) { "x" } else { "y" }) == "x""#),
        ("n: Nat", "(match n { 0 => 1, Succ(k) with (ih) => ih + k }) == n"),
        ("s: String", r#"s == "Hi""#),
        ("s: String", r#"s == "a\n\"b\"" -> 'x' == '\''"#),
        ("n, i, t: Nat", "sum::loop(n).run((t, i)) == sum::loop(n).run((i, t))"),
        // A function in the namespace of its first argument's type. A proof has no `()`.
        ("o: Option<Nat>, f: Nat -> Nat", "o.map(f).unwrap_or(0) == 3 ∨ o.is_some() ∨ Some(3).is_none()"),
        ("p: 0 == 0 ↔ 1 == 1", "p.symm.symm == p"),
        ("n: Nat", "Option::unwrap_or(None, n) == n"),
        // An empty list says what could be in it.
        ("x: Nat, xs: List<Nat>", "[x, ..xs].len() == Nil<Nat>.len() ∨ [None<Nat>, Some(x)].len() == 2"),
        ("xs: List<Nat>", "[1, 2, 3] ++ xs == []"),
        ("x: Nat, xs: List<Nat>", "[x, ..xs] == [1, x, ..xs]"),
        ("a, b: Nat", "(a, b) == (b, a)"),
        ("P: Nat -> Type, Q: Nat -> Type", "(P(3) ↔ Q(3)) -> (∃ x: Nat, P(x)) -> 1 != 2"),
        ("a, b, c: Nat", "a * (b + c) - 1 <= a - (b - c)"),
        ("b: Bool", "(if b { 1 } else { 2 }) == 1"),
        ("a, b: Nat", "a * b == b * a"),
        ("f, g: Nat -> Nat", "f * g + 1 == g"),
        ("a, b: u8", "a + 1 == b * 2 - 3"),
        ("a, b: u64", "a & 255 == b >> 8"),
        ("n: u64", "n.to_nat() < 9 -> n < 9"),
        ("xs: List<u8>, i: u64, h: i.to_nat() < xs.len(), b: u8", "(if xs[i] < b { 1 } else { 2 }) == 1"),
    ] { shows(params, statement, statement) }
    shows("xs: List<Nat>", "(match xs { [] => 0, [x, ..r] => x }) == 0", "(match xs { [] => 0, [x, .._] => x }) == 0");
    shows("n: Nat", "(λ (x: Nat) => x + 1) == (λ (x: Nat) => 1 + x)", "(λ (x: Nat) => x + 1) == (λ x => 1 + x)");
    // Steps that anybody sees are taken.
    shows("a: App", "(a with { log = 3 }).log == a.log", "3 == a.log");
    shows("b: Bool", "(if false { 1 } else { 2 }) == 1", "2 == 1");
    // A cut is visible.
    let long = (100..400).map(|n| n.to_string()).collect::<Vec<_>>().join(", ");
    shows("xs: List<Nat>", &format!("xs == [{long}]"), "xs == [100, 101, 102, 103, 104, 105, 106, 107, …]");
}

/// A type found in two places is called what both agree on, in either order.
#[test]
fn two_names_of_a_type_meet_in_the_plainer_one() {
    let dir = Dir::new("plainer");
    for (one, other, met) in [
        ("Word", "Word", "Word"),
        ("Word", "BitVec(64)", "BitVec(64)"),
        ("Word", "Address", "BitVec(64)"),
        ("Words", "List<Word>", "List<Word>"),
        ("Words", "List<BitVec(64)>", "List<BitVec(64)>"),
        ("List<Address>", "Words", "List<BitVec(64)>"),
    ] {
        for (one, other) in [(one, other), (other, one)] {
            dir.write("main.hthr", &format!("import std::core;\nimport std::num;\nimport std::data::bitvec;\nimport std::data::list::list;
                fn Word -> Type {{ BitVec(64) }}\nfn Address -> Type {{ BitVec(64) }}\nfn Words -> Type {{ List<Word> }}
                fn two<A>(x: A, y: A) -> Pair<A, A> {{ Pair::mk(x, y) }}
                fn t(z: {one}, w: {other}) -> Nat {{ let r = two(z, w); ?goal }}"));
            let (_, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
            assert!(text.contains(&format!("  r: {met} × {met}\n")), "{one} and {other}: {text}");
        }
    }
}

/// A rule applies whatever a type is called, but not to another type.
#[test]
fn a_rule_for_another_type_does_not_apply() {
    let dir = Dir::new("other-type");
    let refused = |tactic: &str| {
        dir.write("main.hthr", &format!("import std::core;\nimport std::num;\nimport std::data::bitvec;
            fn Word -> Type {{ BitVec(64) }}\nfn Half -> Type {{ BitVec(32) }}
            axiom size(A: Type): Nat;\ntheorem t(h: size(Word) == 3): Succ(size(Half)) == 4 {{ by {tactic} }}"));
        let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
        assert!(!ok, "{text}");
        text
    };
    let text = refused("rw(h)");
    assert!(text.contains("left residual Succ(size(Half)) == 4"), "{text}");
    let text = refused("simp(h)");
    assert!(text.contains("simp could not prove the equality (Succ(size(Half)) == 4)"), "{text}");
}

/// Terms that differ only in a hidden argument are printed with it.
#[test]
fn what_differs_is_shown() {
    let dir = Dir::new("differs");
    let same = "inductive Tag<A> { Mark }\nfn weigh<A>(x: Tag<A>) -> Nat { 0 }\ninductive Bool { True, False }\n";
    let text = dir.refused(&format!("{same}fn f -> weigh::<Nat>(Mark) == weigh::<Bool>(Mark) {{ ?goal }}"));
    assert!(text.contains("goal: weigh(Mark<Nat>) == weigh(Mark<Bool>)\n"), "{text}");
    let text = dir.refused("inductive Bool { True, False }\naxiom size<A>: Nat;\naxiom P(n: Nat): Type;\naxiom p: P(size<Nat>);\nfn f -> P(size<Bool>) { p }");
    assert!(text.contains("expected: P(size<Bool>)\n   found: P(size<Nat>)\n"), "{text}");
}

/// Two variables with one name can't be told apart by it.
#[test]
fn a_hidden_name_is_marked() {
    let dir = Dir::new("hidden");
    let text = dir.refused("fn f(n: Nat, p: Id(Nat, n, 0)) -> Id(Nat, n, 0) { let n = p; ?goal }");
    assert!(text.ends_with("goal: n✝ == 0\ncontext:\n  n✝: Nat\n  p: n✝ == 0\n  n: n✝ == 0\n"), "{text}");
    // One that nothing shown is about is left out.
    let text = dir.refused("fn f(n: Nat) -> Nat { let n = 1; ?goal }");
    assert!(text.ends_with("goal: Nat\ncontext:\n  n: Nat\n"), "{text}");
}

#[test]
fn watching_shows_the_work_for_one_declaration() {
    let dir = Dir::new("watch");
    dir.write("main.hthr", "fn twice(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(Succ(twice(k))) } }\n\
        namespace N { theorem six(): twice(3) == 6 { Refl() } }\n\
        theorem other(): twice(2) == 4 { Refl() }");
    let out = dir.0.join("out.json");
    let out = out.to_str().unwrap();
    let watched = ["main.hthr", "--cache", "cache", "--profile", out, "--watch", "six"];
    // The second time everything is in the cache, but this has to be done again.
    for _ in 0..2 {
        let (ok, text) = dir.check(&watched);
        assert!(ok, "{text}");
        let profile = fs::read_to_string(out).unwrap();
        // One thread proves it. If a second one joins, that checks what it states.
        let trees: Vec<_> = profile.split("\"trees\":").skip(1).collect();
        assert!(trees.iter().all(|t| t.starts_with("[{\"name\":\"N::six\",\"spans\":[\n[-1,\"declaration\",")), "{profile}");
        assert_eq!(trees.iter().filter(|t| t.contains("[\"declarations\",\"twice\",")).count(), 1, "{profile}");
    }
    // Without it nothing is recorded, and the cache is used.
    let (ok, text) = dir.check(&watched[..5]);
    assert!(ok && text.contains("1 hits, 0 misses"), "{text}");
    assert!(!fs::read_to_string(out).unwrap().contains("\"trees\""));
    let (ok, text) = dir.check(&["main.hthr", "--watch", "six"]);
    assert!(!ok && text.contains("--watch requires --profile"), "{text}");
    dir.write("second.hthr", "theorem t(): 1 == 1 { Refl() }");
    let (ok, text) = dir.check(&["main.hthr", "second.hthr", "--profile", out, "--watch", "six"]);
    assert!(!ok && text.contains("--watch requires exactly one input file"), "{text}");
}

const ERRORS: &str = r#"import std::num;
theorem a: 1 = 2 { Refl() }
theorem b: 1 = 3 { Refl() }
theorem c: missing = 3 { Refl() }
fn f(n: ℕ) → ℕ { nothing(n) }
fn g(n: ℕ) → ℕ { f(n) + 1 }
theorem h(n: ℕ): g(n) = f(n) + 1 { Refl() }
theorem by_a: 1 = 2 { a }
fn local(f: ℕ) → ℕ { let g = f; g + absent }
/// The library has a function of this name.
fn len(n: ℕ) → ℕ { nowhere }
fn length(n: ℕ) → ℕ { len(n) }
struct Point { x: ℕ, y: ℕ }
instance Add<Point> { add := λ p q => unheard }
fn sum(p, q: Point) → Point { p + q }
fn holes(p, q: ℕ, h: p = q) → p = q ∧ q = p { ⟨?one, ?two⟩ }
"#;

/// The first line of each error, the notes, and the line at the end.
fn outline(text: &str) -> Vec<&str> {
    text.lines().filter(|l| l.contains(": error: ") || l.contains(": note: ") || l.contains(" in ") && l.contains(" file")).collect()
}

#[test]
fn a_check_shows_every_error() {
    let dir = Dir::new("every");
    let cache = format!("{ROOT}/target/k1-cache");
    let check = |files: &[&str]| {
        let (ok, text) = dir.check(&[files, &["--cache", &cache]].concat());
        assert!(!ok, "{text}");
        text
    };
    dir.write("main.hthr", ERRORS);
    let text = check(&["main.hthr"]);
    let refl = "`Refl()` proves an equality only when both sides compute to the same value";
    let own = [
        &format!("main.hthr:2:20: error: {refl}"),
        &format!("main.hthr:3:20: error: {refl}"),
        "main.hthr:4:12: error: unknown name `missing`",
        "main.hthr:5:18: error: unknown name `nothing`",
        "main.hthr:9:37: error: name `absent` is private or not exported here. Its full path is `std::core::fintype::absent`",
        "main.hthr:11:20: error: unknown name `nowhere`",
        "main.hthr:14:39: error: unknown name `unheard`",
        "main.hthr:16:48: error: unsolved hole `?one`",
        "main.hthr:16:54: error: unsolved hole `?two`",
        // What only uses something with an error is no error. A theorem still says the same.
        "main.hthr:5:1: note: `g` and `h` were not checked, since they use `f`",
        "main.hthr:11:1: note: `length` was not checked, since it uses `len`",
        "main.hthr:14:1: note: `sum` was not checked, since it uses `Add<Point>`",
    ];
    assert_eq!(outline(&text), [&own[..], &["9 errors in 1 file"]].concat(), "{text}");

    // The other files go on, except those that import one with errors.
    dir.write("user.hthr", "import self::main;\nfn user → Nat { also_wrong }");
    dir.write("other.hthr", "import std::num;\nfn other → ℕ { wrong }");
    dir.write("syntax.hthr", "import std::num;\nfn one → ℕ { 1 + }\ntheorem two(n: ℕ) = { }\nfn three → ℕ { unread }");
    dir.write("imports.hthr", "import std::nuum;\nimport self::nowhere;\nfn one → ℕ { 1 }");
    dir.write("names.hthr", "import std::num::{nonsense};\nfn one → ℕ { 1 }");
    let text = check(&["user.hthr", "other.hthr", "syntax.hthr", "imports.hthr", "names.hthr"]);
    let lines = outline(&text);
    let of = |file: &str| lines.iter().filter(|l| l.starts_with(file)).copied().collect::<Vec<_>>();
    assert_eq!(of("main.hthr"), own, "{text}");
    assert_eq!(of("user.hthr"), [""; 0], "{text}");
    assert_eq!(of("other.hthr"), ["other.hthr:2:16: error: unknown name `wrong`"], "{text}");
    // Without all of its text or its imports, a file has no other errors to show.
    assert_eq!(of("syntax.hthr"), ["syntax.hthr:2:18: error: expected expression, found `}`", "syntax.hthr:3:19: error: expected :, found `=`"], "{text}");
    assert_eq!(of("imports.hthr").len(), 2, "{text}");
    assert_eq!(of("names.hthr"), ["names.hthr:1:1: error: module `std::num` has no importable name `nonsense` (it is private or unknown)"], "{text}");
    assert_eq!(lines.last(), Some(&"15 errors in 5 files. 1 other file was not checked, since it imports one with errors"), "{text}");
    // The order is the same each time.
    assert_eq!(check(&["user.hthr", "other.hthr", "syntax.hthr", "imports.hthr", "names.hthr"]), text);
}

#[test]
fn a_hole_hides_no_error() {
    let dir = Dir::new("hole-beside-error");
    let (cache, root) = (format!("{ROOT}/target/k1-cache"), format!("{ROOT}/lib"));
    dir.write("main.hthr", "import std::num;
theorem before(n: ℕ): n = n { have wrong: 1 = 2 := Refl(); ?rest }
theorem beside(a: ℕ): a = a ∧ 1 = 2 { ⟨?left, Refl()⟩ }
theorem fine(n: ℕ): n = n { have right: 1 + 1 = 2 := Refl(); ?rest }
");
    let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", &cache]);
    assert!(!ok);
    let refl = "error: `Refl()` proves an equality only when both sides compute to the same value";
    assert_eq!(outline(&text), [
        &format!("main.hthr:2:52: {refl}"), "main.hthr:2:60: error: unsolved hole `?rest`",
        "main.hthr:3:40: error: unsolved hole `?left`", &format!("main.hthr:3:47: {refl}"),
        "main.hthr:4:62: error: unsolved hole `?rest`", "5 errors in 1 file",
    ], "{text}");
}

#[test]
fn many_errors_end_with_their_number() {
    let dir = Dir::new("many");
    dir.write("main.hthr", &(0..130).map(|i| format!("fn f{i} → Nat {{ missing }}\n")).collect::<String>());
    let (ok, text) = dir.check(&["main.hthr", "--cache", "cache"]);
    assert!(!ok);
    assert_eq!(outline(&text).len(), 101, "{text}");
    assert!(text.ends_with("130 errors in 1 file, of which these are the first 100\n"), "{text}");
}
