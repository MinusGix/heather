//! Print every statement of the library and elaborate the text again.
use heather_k1_modules::{build_files, files};
use std::{collections::BTreeMap, fs, path::{Path, PathBuf}, sync::{Mutex, atomic::{AtomicUsize, Ordering}}, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() { sources(&path, found) }
        else if path.extension().is_some_and(|x| x == "hthr") { found.push(path) }
    }
}

type Found = BTreeMap<String, (String, Option<String>)>;

/// One test at a time, and each with all cores. A thread reserves 128 MiB for its stack, so
/// six tests with 16 threads each would need all of the 12 GiB that `scripts/test` allows.
static TURN: Mutex<()> = Mutex::new(());

/// Each statement of the files, with what its text says instead.
fn read_back(root: &Path, dir: &str) -> Found {
    let mut paths = vec![];
    sources(&root.join(dir), &mut paths);
    paths.sort();
    let files = files::discover_all(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>(), root).unwrap();
    statements(&files, dir)
}

fn statements(files: &[files::Source], dir: &str) -> Found {
    let _turn = TURN.lock().unwrap_or_else(|failed| failed.into_inner());
    let build = build_files(&Path::new(ROOT).join("target/k1-cache"), files).unwrap();
    let statements = build.statements().unwrap();
    // `READ_BACK_ONLY=std::num` looks at part of the library.
    let only = std::env::var("READ_BACK_ONLY").unwrap_or_default();
    let names: Vec<_> = build.modules.keys().filter(|name| name.starts_with(dir) && name.contains(&only)).collect();
    let (next, found) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
    let width = thread::available_parallelism().map_or(4, usize::from);
    thread::scope(|scope| for _ in 0..width {
        heather_k1::nesting::spawn(scope, || while let Some(name) = names.get(next.fetch_add(1, Ordering::Relaxed)) {
            let rows = statements.read_back(name).unwrap_or_else(|e| panic!("{name}: {e}"));
            let mut found = found.lock().unwrap();
            for (title, r) in rows {
                found.insert(format!("{name}::{title}"), (r.text, r.problem));
            }
        });
    });
    found.into_inner().unwrap()
}

/// Statements whose text says something else, or nothing. The kernel decides
/// that, so another spelling of the same statement is not here. Shorten this
/// list, never extend it: a new entry means that errors now show a wrong term.
const EXCEPTIONS: [(&str, &str); 2] = [
    // The type of a finished call no longer has holes, so a later argument
    // can't give it a plainer name (issues/type-names-in-finished-calls.md).
    ("x86::Thread::Machine::Words::some_bytes", "`Byte` instead of `Bits(8)`"),
    // No arm of the `match` gives both parameters of its type.
    ("k1::kernel::laws::Kernel::expect_bit", "blocked conversion"),
];

fn check(area: &str, root: &str, dir: &str) {
    let found = heather_k1::nesting::deep(|| read_back(&Path::new(ROOT).join(root), dir));
    // `READ_BACK_REPORT=/tmp/x` writes every text to `/tmp/x.std` and so on.
    if let Ok(path) = std::env::var("READ_BACK_REPORT") {
        fs::write(format!("{path}.{area}"), found.iter().map(|(name, (text, problem))| {
            format!("{name}{text}{}\n", problem.as_ref().map_or(String::new(), |p| format!("\n    !! {p}")))
        }).collect::<String>()).unwrap();
    }
    let (mut failed, mut wrong) = (0, vec![]);
    for (name, (text, problem)) in &found {
        let known = EXCEPTIONS.iter().find(|x| x.0 == name).map(|x| x.1);
        failed += problem.is_some() as usize;
        match (problem, known) {
            (Some(problem), Some(known)) if problem.starts_with(known) => {}
            (Some(problem), _) => wrong.push(format!("{name} reads back as {problem}\n    printed: {name}{text}")),
            (None, Some(_)) => wrong.push(format!("{name} reads back now: remove it from the exceptions")),
            (None, None) => {}
        }
    }
    println!("{area}: {} of {} statements read back", found.len() - failed, found.len());
    assert!(!found.is_empty());
    assert!(wrong.is_empty(), "{} statements in {area}:\n{}", wrong.len(), wrong.join("\n"));
}

#[test]
fn std_reads_back() { check("std", "lib", "std") }

#[test]
fn x86_reads_back() { check("x86", "lib", "x86") }

#[test]
fn k1_reads_back() { check("k1", "lib", "k1") }

#[test]
fn native_reads_back() { check("native", "lib", "native") }

#[test]
fn c0_reads_back() { check("c0", "lib/c0", "") }

/// Forms that no statement in the library has.
const FORMS: &str = r#"
import std::core;
import std::num::nat;
import std::data::list::list;
import std::text::string;
import std::data::bitvec;
import std::word;
import std::algebra::bound;
import std::data::list::index;
struct Counter { log: List<Nat>, out: Nat }
inductive Shape { Dot, Line(length: Nat), Join(left: Shape, right: Shape) }
axiom both(P: Nat -> Type, Q: Nat -> Type): (P(1) ↔ Q(1)) -> P(1) ↔ Q(1);
axiom ends(P: Type, Q: Type, R: Type): P ↔ (Q -> R);
axiom some_number: Sigma(λ (n: Nat) => n == 3);
axiom of_pair(p: Sigma(λ (n: Nat) => n == 3)): p.snd == p.snd;
axiom hypothesis(n: Nat): (match n { 0 => 1, Succ(k) with (ih) => ih + k }) == n;
axiom two_hypotheses(s: Shape): (match s { Dot => 1, Line(n) => n, Join(a, b) with (l, r) => l + r }) == 0;
axiom dependent(n: Nat): (match n as λ (m: Nat) => m == m { 0 => Refl(), Succ(k) => Refl() }) == Refl(n);
axiom taken_apart(c: Counter): (match c { Counter::mk(l, o) => o + l.len() }) == 0;
axiom bytes(xs: List<BitVec(8)>): b"ab\n\"" ++ xs == b"\\x";
axiom characters(c: Char): c != 'a' -> c != '\'' -> c == '\n';
axiom text(s: String): s != "a\tb\"\\é" -> s == "";
axiom with_fact(a, b: Nat): (if h: a < b { a } else { b }) == 0;
fn below(a, b: Nat, h: a < b) → Nat { b - a }
axiom uses_a_fact(a, b: Nat): (if h: a < b { below(a, b, h) } else { 0 }) == 0;
axiom conditions(a, b: Nat, c: Bool): (if a != b && !(c || a <= b) { 1 } else if c { 2 } else { 3 }) == 0;
axiom changed(c: Counter): c with { log = Cons(1, c.log) } == c;
fn Path → Sort { List<Nat> }
axiom type_of_the_constructor(n: Nat, x, y: Path): Cons(n, x) == y;
axiom type_of_the_rest(n: Nat, x, y: Path): [n, ..x] == y;
axiom changed_type(p: Pair<Nat, Nat>): Pair::mk(p.fst, true) == Pair::mk(p.fst, false);
axiom nested(f: (Nat -> Nat) -> Nat -> Nat, g: Nat -> Nat): f(λ x => f(g, x), 3) == f(f(g), 2);
axiom functions: (λ (x: Nat, y: Nat) => x - y - (x - 1)) == λ (x: Nat, y: Nat) => x * (y + 1) * 2;
axiom applied(n: Nat): (λ (x: Nat) => x + 1)(n) == n;
axiom ignored(n: Nat): { let _ = n + 1; n } == n;
axiom ignored_all(n: Nat): { let _ = n + 1; let _ = n + 2; let _ = Succ(n); n } == n;
axiom choice(b: Bool, f: Nat -> Nat, g: Nat -> Nat): (if b { f } else { g })(3) == 3;
axiom squashed(P: Type, x: ∥P∥): x == x;
axiom transported(P: Nat -> Type, a, b: Nat, p: a == b, x: P(a)): J(λ c _ => P(c), x, p) == J(λ c _ => P(c), x, p);
axiom impossible(e: Empty): ElimEmpty(λ _ => Nat, e) == 3;
axiom strict(a, b: Nat, p: SEq(Nat, a, b)): SEq(Nat, b, a);
axiom levels.[u, v](A: Sort(max(u, v + 1)), B: Sort(3)): Sort(max(u, 2));
axiom inside(xs: List<List<Nat>>): xs == [[], [1], [1, 2, 3]] -> ∃ ys: List<Nat>, Cons(ys, Nil) == xs;
axiom words(x, y: u64, k: Nat): x + y * 3 - x / y % 7 == (x & y | x ⊕ 12) << k >> y;
axiom word_first(x: u8, n: Nat, y: BitVec(n)): (3 == x) -> 0 - x == -x -> y + 0 == y;
axiom word_orders(x, y: u32): x < y -> 5 <= x -> y > 7 -> (if x < y && !(y <= 9) { x } else { 1 }) == y;
axiom of_numbers(n, m: Nat): n / 3 + n % m == 2;
axiom powers_of_two(n: Nat): 2 ^ (2 * n) == 2 ^ n * 2 ^ n;
axiom element(xs: List<u8>, i: Nat, h: i < xs.len()): xs[i] == 7 -> xs[i] + xs[i] == xs[i];
axiom element_of_word(xs: List<List<Nat>>, i: u64, h: i.toNat() < xs.len(), j: Nat): j < xs[i].len() -> xs[i] == Nil;
axiom element_by_name(xs: List<Nat>, i: Nat, h: i < xs.len()): at(xs, i, h) == 7;
axiom element_twice(xs: List<Nat>, i: Nat, h, g: i < xs.len()): at(xs, i, h) == at(xs, i, g);
axiom element_by_index(xs: List<Nat>, i: Index(xs)): xs[i] == 7;
axiom element_by_index_word(xs: List<Nat>, i: Index(xs, u64)): xs[i] == 7;
axiom element_by_index_any<N: Natural>(xs: List<Nat>, i: Index(xs, N)): xs[i] == 7;
axiom element_of_another(xs, ys: List<Nat>, i: Index(xs), h: i.at < ys.len()): ys[i.at] == 7;
axiom element_followed(xs: List<Nat>, i: Index(xs)): (xs ++ [1])[(i.follow(): Index(xs ++ [1]))] == 7;
axiom guarded(xs: List<u8>, i, n: u64, c: u8, fits: n.toNat() <= xs.len()): (if i < n && xs[i] != c { 1 } else if n <= i || xs[i] == c { 2 } else { 3 }) == 1;
axiom powers<K: OrderedRing>(x: K, n: Nat): x ^ 2 ≈ x -> |x ^ n - 1| <= 2 ^ n -> -x ^ 2 ≈ (-x) ^ (n + 2);
axiom sums<K: OrderedRing>(x: K, n: Nat): (∑ i < n, 3 * x ^ i) + 1 ≈ ∏ i <= n, x;
axiom typed<K: OrderedRing>(n: Nat): (0: K) < 2 -> (1: K) <= 2 ^ n;
axiom negated(P: Type, n: Nat): ¬¬P -> ¬(n == 1 -> P) -> ¬P ;
struct Labels<R, V> { values: List<V> }
fn Labels::of<R, V>(values: List<V>) → Labels<R, V> { Labels { values: values } }
axiom two_names(x: BitVec(8), y: List<u8>): ∀ m: Nat, ∀ h: m < y.len(), x == at(y, m, h);
axiom two_names_by_range(x: BitVec(8), y: List<u8>): ∀ m < y.len(), x == at(y, m, _);
fn differ<A>(x, y: A) → Bool { true }
axiom two_names_in_a_pair(x: u8, y: BitVec(8), n: Nat): (differ(x, y) == false) × (x == x);
axiom one_type_in_brackets<R, A>(x: A): (Labels::of<R, List<A>>(Cons(Nil, Nil))).values.len() == 1;
"#;

#[test]
fn other_forms_read_back() {
    let lib = Path::new(ROOT).join("lib");
    let path = std::env::temp_dir().join(format!("k1-forms-{}.hthr", std::process::id()));
    fs::write(&path, FORMS).unwrap();
    let files = files::discover(&path, Some(&lib), FORMS.to_owned());
    fs::remove_file(&path).unwrap();
    let files = files.unwrap();
    let found: Found = heather_k1::nesting::deep(|| statements(&files, &files.last().unwrap().name))
        .into_iter().map(|(name, x)| (name.rsplit("::").next().unwrap().to_owned(), x)).collect();
    let mut wrong = String::new();
    for (name, (text, problem)) in &found { if let Some(p) = problem { wrong += &format!("{name}{text}\n    {p}\n"); } }
    assert!(wrong.is_empty(), "{wrong}");
    // They come back as the form they were, and not only as the same term.
    let shows = |name: &str, text: &str| assert_eq!(found.get(name).unwrap().0, text, "{name}");
    shows("both", "(P: Nat -> Type, Q: Nat -> Type, x: P(1) ↔ Q(1)): P(1) ↔ Q(1)");
    shows("two_hypotheses", "(x: Shape): (match x { Dot => 1, Line(length) => length, Join(_, _) with (ih, ih1) => ih + ih1 }) == 0");
    shows("dependent", "(n: Nat): (match n as (λ (m: Nat) => m == m) { 0 => Refl(0), Succ(m) => Refl(Succ(m)) }) == Refl()");
    shows("bytes", r#"(x: List<BitVec(8)>): b"ab\n\"" ++ x == b"\\x""#);
    shows("conditions", "(n: Nat, m: Nat, x: Bool): (if n != m && !(x || n <= m) { 1 } else if x { 2 } else { 3 }) == 0");
    shows("changed", "(x: Counter): x with { log = [1, ..x.log] } == x");
    // Both are equations of `List<Nat>`, or what is shown wouldn't read back as the first one.
    shows("type_of_the_constructor", "(n: Nat, x: Path, y: Path): [n, ..x] == y");
    shows("type_of_the_rest", "(n: Nat, x: Path, y: Path): [n, ..x] == y");
    shows("changed_type", "(x: Nat × Nat): (x.fst, true) == (x.fst, false)");
    shows("functions", ": (λ (n: Nat, m: Nat) => n - m - (n - 1)) == (λ n m => n * (m + 1) * 2)");
    shows("words", "(x: u64, y: u64, n: Nat): x + y * 3 - x / y % 7 == (x & y | x ⊕ 12) << n >> y");
    shows("word_first", "(x: u8, n: Nat, y: BitVec(n), h: 3 == x, h1: 0 - x == -x): y + 0 == y");
    shows("word_orders", "(x: u32, y: u32, h: x < y, h1: 5 <= x, h2: 7 < y): (if x < y && !(y <= 9) { x } else { 1 }) == y");
    shows("of_numbers", "(n: Nat, m: Nat): n / 3 + n % m == 2");
    shows("element", "(x: List<u8>, n: Nat, h: n < List::len(x), h1: x[n] == 7): x[n] + x[n] == x[n]");
    shows("element_of_word", "(x: List<List<Nat>>, y: u64, h: y.toNat() < List::len(x), n: Nat, h1: n < List::len(x[y])): x[y] == []");
    // Any proof does, so it isn't shown.
    shows("element_by_name", "(x: List<Nat>, n: Nat, h: n < List::len(x)): x[n] == 7");
    shows("element_twice", "(x: List<Nat>, n: Nat, h: n < List::len(x), h1: n < List::len(x)): x[n] == x[n]");
    // A position in this list, and one in another.
    shows("element_by_index", "(x: List<Nat>, y: Index<Nat>(x, Nat)): x[y] == 7");
    shows("element_by_index_word", "(x: List<Nat>, y: Index<Nat>(x, u64)): x[y] == 7");
    shows("element_of_another", "(x: List<Nat>, y: List<Nat>, z: Index<Nat>(x, Nat), h: z.at < List::len(y)): y[z.at] == 7");
    shows("guarded", "(x: List<u8>, y: u64, z: u64, v: u8, h: z.toNat() <= List::len(x)): \
        (if y < z && x[y] != v { 1 } else if z <= y || x[y] == v { 2 } else { 3 }) == 1");
    shows("powers", "(A: Sort(u0), inst x: OrderedRing<A>, y: A, n: Nat, z: y ^ 2 ≈ y, v: |y ^ n - 1| <= 2 ^ n): -(y ^ 2) ≈ (-y) ^ (n + 2)");
    shows("sums", "(A: Sort(u0), inst x: OrderedRing<A>, y: A, n: Nat): (∑ m < n, 3 * y ^ m) + 1 ≈ (∏ _ < Succ(n), y)");
    shows("typed", "(A: Sort(u0), inst x: OrderedRing<A>, n: Nat, h: (0: A) < 2): (1: A) <= 2 ^ n");
    shows("negated", "(A: Type, n: Nat, x: ¬¬A, y: ¬(n == 1 -> A)): ¬A");
}
