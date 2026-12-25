use heather_syntax_v2::*;
use std::{fs, time::Instant};

fn library() -> Vec<(std::path::PathBuf, String)> {
    let mut dirs = vec![std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib")];
    let mut files = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|ext| ext == "hthr") {
                let source = fs::read_to_string(&path).unwrap();
                files.push((path, source));
            }
        }
    }
    files.sort();
    assert!(!files.is_empty());
    files
}

#[test]
#[ignore = "release throughput sanity check"]
fn library_throughput() {
    let files = library();
    let bytes: usize = files.iter().map(|(_, s)| s.len()).sum();
    let mut samples = Vec::new();
    for _ in 0..7 {
        let start = Instant::now();
        for (_, source) in &files {
            assert!(parse_file(source).errors.is_empty());
        }
        samples.push(bytes as f64 / start.elapsed().as_secs_f64() / 1e6);
    }
    samples.sort_by(f64::total_cmp);
    eprintln!("{bytes} bytes, median {:.2} MB/s", samples[3]);
}

fn comments<'a>(s: &'a str, tokens: &[Token]) -> Vec<&'a str> {
    let mut end = 0;
    let mut result = Vec::new();
    for t in tokens {
        let mut gap = &s[end..t.span.start as usize];
        while let Some((_, rest)) = gap.split_once("//") {
            let len = rest.find(['\n', '\r']).unwrap_or(rest.len());
            result.push(rest[..len].trim_end());
            gap = &rest[len..];
        }
        end = t.span.end as usize;
    }
    result
}

#[test]
fn library_round_trip() {
    let files = library();
    let mut count = 0;
    for (path, source) in &files {
        let a = parse_file(source);
        let formatted = format_source(source).unwrap_or_else(|e| panic!("{path:?}: {e:?}"));
        let b = parse_file(&formatted);
        assert!(b.errors.is_empty(), "{path:?}: {:?}", b.errors.first());
        // Check the concrete stream as well as the span-independent AST
        // rendering. The latter distinguishes e.g. comparisons from generics.
        let sugar = |ast: &Ast<'_>| ast.tokens.iter().filter(|t| matches!(t.kind, Kind::Not | Kind::Exists)).count();
        if sugar(&a) == sugar(&b) {
            assert_eq!(a.tokens.len(), b.tokens.len(), "{path:?}");
            for (left, right) in a.tokens.iter().zip(&b.tokens) {
                assert_eq!(left.kind, right.kind, "{path:?}");
                let spelling = if left.kind == Kind::Arrow { "→" } else { &source.as_str()[left.span] };
                assert_eq!(spelling, &formatted.as_str()[right.span], "{path:?}");
            }
            assert_eq!(a.symbols, b.symbols, "{path:?}");
            assert_eq!(format_ast(&a), format_ast(&b), "{path:?}");
        }
        assert_eq!(a.roots, b.roots, "{path:?}");
        assert_eq!(normalized(&a), normalized(&b), "{path:?}");
        let original = comments(source, &a.tokens);
        count += original.len();
        assert_eq!(original, comments(&formatted, &b.tokens), "{path:?}");
        assert_eq!(formatted, format_source(&formatted).unwrap(), "{path:?}");
    }
    eprintln!("{} files, {count} comments", files.len());
}

#[test]
fn bottom_and_arrows() {
    let src = "fn f() -> ⊥ { f() } theorem t(h: ⊥): Nat { impossible(h) }";
    assert_eq!(lex("⊥")[0].kind, Kind::Ident);
    assert_eq!(lex("→")[0].kind, Kind::Arrow);
    assert_eq!(format_source(src).unwrap(), "fn f() → ⊥ { f() }\n\ntheorem t(h: ⊥): Nat { impossible(h) }\n");
}

#[test]
fn layout_and_comment_anchors() {
    let src = r#"
// module
import a;

import b; // here
// divider
namespace N { // scope
// docs
struct Pair { x: Nat, // first
// second
y: Nat }
inductive Choice { A,B }
codata Stream { Cons(Nat) }
class Op { fn run(x: Nat) -> Nat }
struct Unit {}
fn f(x: Nat -> Nat) -> Nat { // body
// setup
let y := x(1); // value
y }
}
// end"#;
    let expected = r#"// module
import a;

import b; // here

// divider
namespace N { // scope
    // docs
    struct Pair {
        x: Nat, // first
        // second
        y: Nat
    }

    inductive Choice {
        A,
        B
    }

    codata Stream {
        Cons(Nat)
    }

    class Op {
        fn run(x: Nat) → Nat
    }

    struct Unit {}

    fn f(x: Nat → Nat) → Nat { // body
        // setup
        let y := x(1); // value
        y
    }
}
// end
"#;
    assert_eq!(format_source(src).unwrap(), expected);
    assert_eq!(format_source(expected).unwrap(), expected);
}

#[test]
fn the_authors_breaks_stay() {
    // A header on several lines has its brace on a line of its own.
    let kept = "theorem long(
    x, y: Nat,
    h: x == y,
): y == x
{
    let a := x;

    // why
    foo(a,
        y)
        + bar(λ z => {
            let b := z;
            b
        })
}

theorem claim(x: Nat):
    x == x
{
    Refl()
}

fn short(x: Nat) → Nat {
    match x {
        Zero => 0,

        Succ(n) =>
            n
    }
}

theorem block: {
    let n := 1;
    n
} == 1 { Refl() }
";
    assert_eq!(format_source(kept).unwrap(), kept);
    for (src, expected) in [
        // Indentation and the place of the brace are up to the formatter.
        ("fn f(\n x: Nat,\n      y: Nat) → Nat {\n\n\nx\n\n}", "fn f(\n    x: Nat,\n    y: Nat\n) → Nat\n{\n    x\n}\n"),
        ("fn f(x: Nat) → Nat\n{ x }", "fn f(x: Nat) → Nat { x }\n"),
        ("fn f(x: Nat) → Nat { let a := x;\n\n\n\na }", "fn f(x: Nat) → Nat {\n    let a := x;\n\n    a\n}\n"),
        ("// about\n\n\nimport a;\nimport b;", "// about\n\nimport a;\nimport b;\n"),
    ] {
        assert_eq!(format_source(src).unwrap(), expected);
        assert_eq!(format_source(expected).unwrap(), expected);
    }
}

#[test]
fn a_result_after_a_loop_begins_a_line() {
    let source = "fn sum(xs: List<u64>) → u64 { let mut t = 0; for x in xs { t := t + x; } t }\n";
    let formatted = "fn sum(xs: List<u64>) → u64 {
    let mut t = 0;
    for x in xs {
        t := t + x;
    }
    t
}
";
    assert_eq!(format_source(source).unwrap(), formatted);
    assert_eq!(format_source(formatted).unwrap(), formatted);
}

#[test]
fn gaps_and_literals() {
    for (src, expected) in [
        ("fn f<T>()->F<T>{g(| x:T |x-1)}", "fn f<T>() → F<T> { g(|x: T| x - 1) }\n"),
        ("class C<A> { p: (0: A) < 1, q: ∀ x: A, (x: A) = x, }", "class C<A> {\n    p: (0: A) < 1,\n    q: ∀ x: A, (x: A) = x,\n}\n"),
        (" // only  \r\n// last", "// only\n// last\n"),
        ("def s=\"// ->\";// ->", "def s = \"// ->\"; // ->\n"),
        ("fn f( // arg\nx:T)->T{x}", "fn f( // arg\n    x: T\n) → T { x }\n"),
    ] {
        assert_eq!(format_source(src).unwrap(), expected);
        assert_eq!(format_source(expected).unwrap(), expected);
    }
    assert!(format_source("// keep\nfn oops {").is_err());
}

#[path = "std400/shape.rs"]
mod shape;

// Parentheses become Group nodes. Compare their contents, including the
// full operator tree, and visit both edges of a shared ∃ domain.
fn normalized(ast: &Ast<'_>) -> Vec<String> {
    let mut a = ast.clone();
    for i in 0..a.exprs.len() {
        if let Expr::Group(x) = a.exprs[i].kind {
            a.exprs[i].kind = a[x].kind.clone();
        }
    }
    shape::snapshot(&a)
}

#[test]
fn logical_calls() {
    for (input, output) in [
        ("Not(Not(P))", "¬¬P"), ("Not(a == b)", "¬(a == b)"),
        ("Not(P) == Q", "(¬P) == Q"), ("Not(P)(x)", "(¬P)(x)"),
        ("Not(P → Q)", "¬(P → Q)"), ("N::Not(P)", "N::Not(P)"),
        ("Exists<T>(|x: T| P(x))", "∃ x: T, P(x)"),
        ("Exists(|x: T| P(x))", "∃ x: T, P(x)"),
        ("Exists<U>(|x: T| P(x))", "Exists<U>(|x: T| P(x))"),
        ("a≫b∘c", "a ≫ b ∘ c"),
        ("Not(P) ≈ Q", "(¬P) ≈ Q"),
        ("a == Not(b) == c", "a == (¬b) == c"),
        ("Not(P) ∧ Not(Q) ∨ R", "¬P ∧ ¬Q ∨ R"),
        ("Not(Exists<T>(|x: T| P(x))) → Q", "¬(∃ x: T, P(x)) → Q"),
    ] {
        let src = format!("fn f → Sort {{ {input} }}");
        let printed = format_source(&src).unwrap();
        assert_eq!(printed.trim(), format!("fn f → Sort {{ {output} }}"));
        assert_eq!(format_source(&printed).unwrap(), printed);
    }
}

#[test]
fn one_field_can_stay_on_the_line_of_its_instance() {
    for text in ["instance<K: C> D<K> { law := K.law }\n", "instance D<Nat> {\n    law := 1\n}\n"] {
        assert_eq!(format_source(text).unwrap(), text);
    }
}

#[test]
fn namespaces_take_parameters() {
    let text = "namespace Bound<K: Ring>({ d: K → Sort }) {\n    theorem at(x: K): d(x) { p }\n}\n";
    assert_eq!(format_source(text).unwrap(), text);
}

#[test]
fn requirements_and_comments() {
    let input = r#"fn Not(P: Sort) → Sort { P → False }
fn f<A: C + D> requires E<A, A>, d: F<A>(x: A) → Sort { Not( // outer
    Exists<A>(|y: A| x == y)) }
instance<A> C<A> requires D<A> { v := A.v }
"#;
    let out = format_source(input).unwrap();
    assert!(out.contains("fn Not(P: Sort)"));
    assert!(out.contains("<A: C + D> requires E<A, A>, d: F<A>(x: A)"));
    assert!(out.contains("instance<A> C<A> requires D<A>"));
    assert!(out.contains("// outer"));
    assert!(out.contains("∃ y: A, x == y"));
    assert_eq!(format_source(&out).unwrap(), out);
    let ast = parse_file(input);
    let printed = format_ast(&ast);
    let b = parse_file(&printed);
    assert!(b.errors.is_empty(), "{printed} {:?}", b.errors);
    assert_eq!(shape::snapshot(&ast), shape::snapshot(&b));
}

#[test]
fn every_calculation_step_has_a_line() {
    let expected = "theorem t(h: a <= b): a < c {
    calc {
        a <= b := h,
        < c := by omega,
    }
}
";
    for src in [expected, "theorem t(h: a <= b): a < c { calc { a <= b := h, < c := by omega, } }"] {
        assert_eq!(format_source(src).unwrap(), expected);
    }
}

/// The values in a text are written as they are elsewhere, and stay on one line.
/// What `heather fmt` doesn't write yet. See docs/library/layout-design.md.
#[test]
fn the_next_layout() {
    let all = |source: &str| {
        let once = format_by(source, &Rules::ALL).unwrap();
        assert_eq!(format_by(&once, &Rules::ALL).unwrap(), once);
        once
    };
    // In a theorem, values share a line, and so do plain facts. The order stays.
    assert_eq!(all("theorem pow_back({ p, q, k: ℕ }, hp: Prime(p), hq: Prime(q), apart: ¬(p = q), once: k % ((p - 1) * (q - 1)) = 1, x: Mod(p * q)): x ^ k = x { by ring }"),
        "theorem pow_back(
    { p, q, k: ℕ },
    hp: Prime(p), hq: Prime(q),
    apart: ¬(p = q),
    once: k % ((p - 1) * (q - 1)) = 1,
    x: Mod(p * q),
): x ^ k = x {
    by ring
}
");
    assert_eq!(all("fn grep_file<R: Read>(search: LineSearch(fits), disk: &mut D, name: Text, out: &mut W, errors: &mut E) → Result<Bool, CopyError> { a }"),
        "fn grep_file<R: Read>(
    search: LineSearch(fits),
    disk: &mut D,
    name: Text,
    out: &mut W,
    errors: &mut E,
) → Result<Bool, CopyError> {
    a
}
");
    // Each parameter of a function has a line. Names with one type are one parameter.
    assert_eq!(all("fn joined<A: Number>({ m, n: ℕ }, left: Matrix<A, m, n>, right: Matrix<A, m, n>, x, y: A, fits: m <= n, more: List<A>) → A { a }"),
        "fn joined<A: Number>(
    { m, n: ℕ },
    left: Matrix<A, m, n>,
    right: Matrix<A, m, n>,
    x, y: A,
    fits: m <= n,
    more: List<A>,
) → A {
    a
}
");
    // It doesn't matter where the author broke a head.
    let head = "theorem t(x, y: ℕ, h: x = y): y = x { h.symm }\n";
    for broken in ["theorem t(\n    x, y: ℕ,\n    h: x = y,\n): y = x\n{ h.symm }", "theorem t(x, y: ℕ, h: x = y):\n    y = x\n{ h.symm }"] {
        assert_eq!(all(broken), head);
    }
    // What is long breaks: here the claim, and not the parameters.
    let sum = "theorem sum_swap(m, n: ℕ, f: (i: ℕ) → i < m → (j: ℕ) → j < n → K):
    ∑ i < m, ∑ j < n, f(i, _, j, _) ≈ ∑ j < n, ∑ i < m, f(i, _, j, _)
{
    proof
}
";
    assert_eq!(all(sum), sum);
    // What an author laid out inside of a claim or a type stays, and so does a comment.
    for kept in ["theorem four: code(p, 0) = [
    first(1),
    second(2),
]
{
    Refl()
}
", "theorem t(
    // The number of rounds.
    n: ℕ,
): P(n) {
    proof
}
"] { assert_eq!(all(kept), kept); }
    // What follows a block has a line of its own, and then everything has.
    assert_eq!(all("theorem t: P {
    (induct(P, λ x => {
        let y := x;
        y
    }, found))(out)
}
"), "theorem t: P {
    (induct(
        P,
        λ x => {
            let y := x;
            y
        },
        found,
    ))(out)
}
");
    assert_eq!(all("theorem t: P ↔ Q {
    ⟨λ h => {
        let y := h;
        y
    }, λ h => h⟩
}
"), "theorem t: P ↔ Q {
    ⟨
        λ h => {
            let y := h;
            y
        },
        λ h => h,
    ⟩
}
");
    // A block as the last thing is easy to find.
    let last = "theorem t: P {\n    induct(P, λ x => {\n        let y := x;\n        y\n    })\n}\n";
    assert_eq!(all(last), last);
    assert_eq!(all("theorem t(a: ℕ): P(a) {
    match a {
        0 => (f(a)).left,
        k + 1 => if c(k) { x } else {
            let y := k;
            (f(y)).left.right
        }
    }
}
"), "theorem t(a: ℕ): P(a) {
    match a {
        0 => f(a).left,
        k + 1 => if c(k) {
            x
        } else {
            let y := k;
            f(y).left.right
        },
    }
}
");
    assert_eq!(all("theorem t: a = c {\n    calc {\n        a = b := h,\n        = c := g,\n    }\n}\n"),
        "theorem t: a = c {\n    calc {\n        a = b := h,\n        _ = c := g,\n    }\n}\n");
    assert_eq!(all("theorem t: P {\n    out.text = a ∧ errors.text = b\n        ∧ fine\n}\n"),
        "theorem t: P {\n    out.text = a\n        ∧ errors.text = b\n        ∧ fine\n}\n");
    // Two chains with the same first part.
    assert_eq!(all("theorem t: P {\n    a ∧\n    b →\n    c\n}\n"), "theorem t: P {\n    a\n            ∧ b\n        → c\n}\n");
    // A long claim has a line for each part, at the sign that binds most loosely, and those after the
    // first one are further in.
    let long = |claim: &str| all(&format!("theorem t(a: ℕ): {claim} {{ proof }}")).replace("theorem t(a: ℕ):\n", "");
    let (p, q, r) = ("first_of_them(a, a, a, a, a, a, a, a)", "second_of_them(a, a, a, a, a, a, a, a)", "third_of_them(a, a, a, a, a, a, a, a)");
    assert_eq!(long(&format!("{p} → {q} ∧ {r}")), format!("    {p}\n        → {q} ∧ {r}\n{{\n    proof\n}}\n"));
    assert_eq!(long(&format!("{p} ↔ {q} ∧ {r}")), format!("    {p}\n        ↔ {q} ∧ {r}\n{{\n    proof\n}}\n"));
    assert_eq!(long(&format!("{p} ∧ {q} ∧ {r}")), format!("    {p}\n        ∧ {q}\n        ∧ {r}\n{{\n    proof\n}}\n"));
    // What stands under a `∀` stays with it.
    let under = format!("∀ b: ℕ, {p} → {q} → {r}");
    assert_eq!(long(&under), format!("    {under}\n{{\n    proof\n}}\n"));
    // These come out wrong today.
    let right = "theorem b(x, y: ℕ, h: x <= y):
    let m := x + 1;
    m <= y + 1
{
    by omega
}

fn two() → Two {
    Two {
        // The first.
        a: 1,
        b: 2,
    }
}

fn sum() → ℕ {
    for i in (32: u64) {
        f(λ n (h: P(n)) => h);
    }
    ⟨
        p,
        q,
    ⟩
}
";
    assert_eq!(all(right), right);
}

/// `..t` is the last thing in a list, so no comma comes after it.
#[test]
fn the_next_layout_of_what_is_left() {
    let source = "fn a(high: Bool, t: List<ℕ>) → List<ℕ> {\n    [\n        match high {\n            true => 1,\n            false => 2,\n        }, 3, ..t]\n}\n";
    let once = format_by(source, &Rules::ALL).unwrap();
    assert!(once.contains("..t\n") || once.contains("..t]"), "{once}");
    assert_eq!(once, format_by(&once, &Rules::ALL).unwrap());
}

/// All rules together change no program of the library, and a second pass changes nothing.
#[test]
fn the_next_layout_of_the_library() {
    // `_ = b` in a `calc` is another tree than `= b`, though the same proof.
    let rules = Rules { steps: false, ..Rules::ALL };
    for (path, source) in &library() {
        let once = format_by(source, &rules).unwrap_or_else(|e| panic!("{path:?}: {e:?}"));
        assert_eq!(once, format_by(&once, &rules).unwrap_or_else(|e| panic!("{path:?}: {e:?}")), "{path:?}");
        let (a, b) = (parse_file(source), parse_file(&once));
        assert_eq!(normalized(&a), normalized(&b), "{path:?}");
        assert_eq!(comments(source, &a.tokens), comments(&once, &b.tokens), "{path:?}");
    }
}

#[test]
fn values_in_a_text() {
    let long = "a_long_name + another_long_name + ".repeat(5);
    for (source, expected) in [
        ("fn a -> T { f\"x {  n+1 }{ g( a,b ) }, {{}}\" }", "fn a → T { f\"x {n + 1}{g(a, b)}, {{}}\" }\n".to_owned()),
        ("fn a -> T { f\"{ f\"<{x}>\" }\" }", "fn a → T { f\"{f\"<{x}>\"}\" }\n".to_owned()),
        ("fn a -> T { f\"{match c { Red=>1,Blue=>2 }}\" }", "fn a → T {\n    f\"{match c { Red => 1, Blue => 2 }}\"\n}\n".to_owned()),
        (&*format!("fn a -> T {{ f\"{{{long}1}}\" }}"), format!("fn a → T {{\n    f\"{{{long}1}}\"\n}}\n")),
    ] {
        let ast = parse_file(source);
        assert!(ast.errors.is_empty(), "{source}: {:?}", ast.errors);
        let printed = format_width(source, Some(100), false).unwrap();
        assert_eq!(printed, expected);
        assert_eq!(format_source(&printed).unwrap(), printed);
    }
}
