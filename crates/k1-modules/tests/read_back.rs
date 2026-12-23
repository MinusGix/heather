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

/// Each statement of the files, with what its text says instead.
fn read_back(root: &Path, dir: &str) -> Found {
    let mut paths = vec![];
    sources(&root.join(dir), &mut paths);
    paths.sort();
    let mut files = BTreeMap::new();
    for path in paths {
        if files.values().any(|f: &files::Source| f.path == path) { continue }
        let text = fs::read_to_string(&path).unwrap();
        for file in files::discover(&path, Some(root), text).unwrap() { files.entry(file.name.clone()).or_insert(file); }
    }
    statements(&files.into_values().collect::<Vec<_>>(), dir)
}

fn statements(files: &[files::Source], dir: &str) -> Found {
    let build = build_files(&Path::new(ROOT).join("target/k1-cache"), files).unwrap();
    let statements = build.statements().unwrap();
    // `READ_BACK_ONLY=std::num` looks at part of the library.
    let only = std::env::var("READ_BACK_ONLY").unwrap_or_default();
    let names: Vec<_> = build.modules.keys().filter(|name| name.starts_with(dir) && name.contains(&only)).collect();
    let (next, found) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
    thread::scope(|scope| for _ in 0..4 {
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

/// Statements whose text says something else, or nothing. Shorten this list,
/// never extend it: a new entry means that errors now show a wrong term.
const EXCEPTIONS: [(&str, &str); 18] = [
    // A hidden type argument was given as `BindState<..>`, and is found again as
    // the `Or<..>` that this stands for.
    ("std::codata::coitree::core::CoTree::bind_ret_obs", "`Or.[0, 0]` instead of `BindState<"),
    ("std::codata::coitree::core::CoTree::bind_return_step", "`Or.[0, 0]` instead of `BindState<"),
    ("std::codata::coitree::core::CoTree::iter_next_obs", "`Or.[0, 0]` instead of `BindState<"),
    ("std::codata::coitree::core::CoTree::iter_depth_step", "`Continuation.[0]` instead of `@IterState`"),
    ("std::codata::coitree::rec::CoTree::safe_call_bind", "`Events::sum(v1, v2)` instead of `v1`"),
    // The same for a width: the text gives the sum before it is computed.
    ("x86::Tests::Base::base29", "`13 + 13` instead of `26`"),
    ("x86::Tests::Base::base69", "`1 + 1` instead of `2`"),
    ("x86::Tests::Base::base109", "`13 + 13` instead of `26`"),
    ("x86::Tests::Base::base149", "`80 + 80` instead of `160`"),
    ("x86::Tests::Base::base189", "`2 + 2` instead of `4`"),
    ("native::forms::Form::size", "`bits(w64)` instead of `64`"),
    // And for what a machine word is called in the model.
    ("x86::Thread::LoadStore::Stored::placed", "`Bits(8)` instead of `Byte`"),
    ("x86::Thread::Machine::Words::some_bytes", "`Byte` instead of `Bits(8)`"),
    ("x86::Thread::Memory::InHalf::address", "`Linear` instead of `Bits(64)`"),
    ("x86::Thread::Memory::InHalf::aligned", "`Linear` instead of `Bits(64)`"),
    ("x86::Thread::Memory::InHalf::checked", "`Linear` instead of `Bits(64)`"),
    ("x86::Thread::Memory::InHalf::linear", "`Linear` instead of `Bits(64)`"),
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
struct Counter { log: List<Nat>, out: Nat }
inductive Shape { Dot, Line(length: Nat), Join(left: Shape, right: Shape) }
axiom both(P: Nat -> Type, Q: Nat -> Type): (P(1) ↔ Q(1)) -> P(1) ↔ Q(1);
axiom ends(P: Type, Q: Type, R: Type): P ↔ (Q -> R);
axiom some_number: Sigma(|n: Nat| n == 3);
axiom of_pair(p: Sigma(|n: Nat| n == 3)): p.snd == p.snd;
axiom hypothesis(n: Nat): (match n { 0 => 1, Succ(k) with (ih) => ih + k }) == n;
axiom two_hypotheses(s: Shape): (match s { Dot => 1, Line(n) => n, Join(a, b) with (l, r) => l + r }) == 0;
axiom dependent(n: Nat): (match n as |m: Nat| m == m { 0 => Refl(), Succ(k) => Refl() }) == Refl(n);
axiom taken_apart(c: Counter): (match c { MkCounter(l, o) => o + len(l) }) == 0;
axiom bytes(xs: List<BitVec(8)>): append(b"ab\n\"", xs) == b"\\x";
axiom characters(c: Char): c != 'a' -> c != '\'' -> c == '\n';
axiom text(s: String): s != "a\tb\"\\é" -> s == "";
axiom with_fact(a, b: Nat): (if h: a < b { a } else { b }) == 0;
axiom conditions(a, b: Nat, c: Bool): (if a != b && !(c || a <= b) { 1 } else if c { 2 } else { 3 }) == 0;
axiom changed(c: Counter): c with { log = Cons(1, c.log) } == c;
axiom changed_type(p: Pair<Nat, Nat>): MkPair(p.fst, true) == MkPair(p.fst, false);
axiom nested(f: (Nat -> Nat) -> Nat -> Nat, g: Nat -> Nat): f(|x| f(g, x), 3) == f(f(g), 2);
axiom functions: (|x: Nat, y: Nat| x - y - (x - 1)) == |x: Nat, y: Nat| x * (y + 1) * 2;
axiom applied(n: Nat): (|x: Nat| x + 1)(n) == n;
axiom ignored(n: Nat): { let _ = n + 1; n } == n;
axiom choice(b: Bool, f: Nat -> Nat, g: Nat -> Nat): (if b { f } else { g })(3) == 3;
axiom squashed(P: Type, x: ∥P∥): x == x;
axiom transported(P: Nat -> Type, a, b: Nat, p: a == b, x: P(a)): J(|c, _| P(c), x, p) == J(|c, _| P(c), x, p);
axiom impossible(e: Empty): ElimEmpty(|_| Nat, e) == 3;
axiom strict(a, b: Nat, p: SEq(Nat, a, b)): SEq(Nat, b, a);
axiom levels.[u, v](A: Sort(max(u, v + 1)), B: Sort(3)): Sort(max(u, 2));
axiom inside(xs: List<List<Nat>>): xs == [[], [1], [1, 2, 3]] -> ∃ ys: List<Nat>, Cons(ys, Nil) == xs;
axiom negated(P: Type, n: Nat): ¬¬P -> ¬(n == 1 -> P) -> ¬P ;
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
    shows("dependent", "(n: Nat): (match n as (|m: Nat| m == m) { 0 => Refl(0), Succ(m) => Refl(Succ(m)) }) == Refl()");
    shows("bytes", r#"(x: List<BitVec(8)>): append(b"ab\n\"", x) == b"\\x""#);
    shows("conditions", "(n: Nat, m: Nat, x: Bool): (if n != m && !(x || n <= m) { 1 } else if x { 2 } else { 3 }) == 0");
    shows("changed", "(x: Counter): x with { log = Cons(1, x.log) } == x");
    shows("changed_type", "(x: Pair<Nat, Nat>): MkPair(x.fst, true) == MkPair(x.fst, false)");
    shows("functions", ": (|n: Nat, m: Nat| n - m - (n - 1)) == (|n, m| n * (m + 1) * 2)");
    shows("negated", "(A: Type, n: Nat, x: ¬¬A, y: ¬(n == 1 -> A)): ¬A");
}
