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
coinductive Stream { head: Nat, tail: Stream }
class Op { run(x: Nat): Nat }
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
        y: Nat,
    }

    inductive Choice {
        A,
        B,
    }

    coinductive Stream {
        head: Nat,
        tail: Stream,
    }

    class Op {
        run(x: Nat): Nat,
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
    // But not in a head. That is one line if it fits.
    let kept = "theorem long(x, y: Nat, h: x == y): y == x {
    let a := x;

    // why
    foo(a,
        y)
        + bar(λ z => {
            let b := z;
            b
        })
}

fn short(x: Nat) → Nat {
    match x {
        Zero => 0,

        Succ(n) =>
            n,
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
        ("fn f(\n x: Nat,\n      y: Nat) → Nat {\n\n\nx\n\n}", "fn f(x: Nat, y: Nat) → Nat {\n    x\n}\n"),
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
        ("fn f<T>()->F<T>{g(λ ( x:T )=>x-1)}", "fn f<T>() → F<T> { g(λ (x: T) => x - 1) }\n"),
        ("class C<A> { p: (0: A) < 1, q: ∀ x: A, (x: A) = x, }", "class C<A> {\n    p: (0: A) < 1,\n    q: ∀ x: A, (x: A) = x,\n}\n"),
        (" // only  \r\n// last", "// only\n// last\n"),
        ("def s: String=\"// ->\";// ->", "def s: String = \"// ->\"; // ->\n"),
        ("fn f( // arg\nx:T)->T{x}", "fn f( // arg\n    x: T,\n) → T {\n    x\n}\n"),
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
        } else if let Expr::Block(ref stmts, Some(x)) = a.exprs[i].kind && stmts.is_empty() {
            a.exprs[i].kind = a[x].kind.clone();
        }
    }
    shape::snapshot(&a)
}

// Same as `normalized`, additionally equating bare 2-arg `And`/`Or`/`Iff`/`Pair`
// generic types with `∧`/`∨`/`↔`/`×` so connective canonicalization can prove AST equivalence.
fn normalized_connectives(ast: &Ast<'_>) -> Vec<String> {
    let mut a = ast.clone();
    let mut base = std::collections::HashSet::new();
    for expr in &a.exprs {
        match &expr.kind {
            Expr::Call(f, _) | Expr::Generic(f, ..) | Expr::Universes(f, _) => { base.insert(*f); }
            Expr::Project(x, _) | Expr::Try(x) | Expr::Unary(Unary::Explicit, x) => { base.insert(*x); }
            _ => {}
        }
    }
    let times_sym = SymId(a.symbols.len() as u32);
    a.symbols.push("×");
    let times_head = ExprId(a.exprs.len() as u32);
    let zero = Span { start: 0, end: 0 };
    a.exprs.push(Node { span: zero, kind: Expr::Path(vec![Node { span: zero, kind: times_sym }]) });
    for i in 0..a.exprs.len() {
        let id = ExprId(i as u32);
        if base.contains(&id) { continue }
        let replacement = if let Expr::Generic(f, args, _) = &a.exprs[i].kind
            && let [x, y] = args.as_slice()
            && x.kind.name.is_none() && y.kind.name.is_none()
            && let Expr::Path(p) = &a[*f].kind
            && let [n] = p.as_slice()
        {
            match a[n.kind] {
                "And" => Some(Expr::Binary(Binary::Conj, x.kind.value, y.kind.value)),
                "Or" => Some(Expr::Binary(Binary::Disj, x.kind.value, y.kind.value)),
                "Iff" => Some(Expr::Binary(Binary::Iff, x.kind.value, y.kind.value)),
                "Pair" => Some(Expr::Call(times_head, vec![x.clone(), y.clone()])),
                _ => None,
            }
        } else {
            None
        };
        if let Some(kind) = replacement {
            a.exprs[i].kind = kind;
        }
    }
    loop {
        let mut changed = false;
        for i in 0..a.exprs.len() {
            let next = match &a.exprs[i].kind {
                Expr::Group(x) => Some(a[*x].kind.clone()),
                Expr::Block(stmts, Some(x)) if stmts.is_empty() => Some(a[*x].kind.clone()),
                _ => None,
            };
            if let Some(kind) = next {
                a.exprs[i].kind = kind;
                changed = true;
            }
        }
        if !changed { break }
    }
    shape::snapshot(&a)
}

#[test]
fn logical_calls() {
    for (input, output) in [
        ("Not(Not(P))", "¬¬P"), ("Not(a == b)", "¬(a == b)"),
        ("Not(P) == Q", "(¬P) == Q"), ("Not(P)(x)", "(¬P)(x)"),
        ("Not(P → Q)", "¬(P → Q)"), ("N::Not(P)", "N::Not(P)"),
        ("Exists<T>(λ (x: T) => P(x))", "∃ x: T, P(x)"),
        ("Exists(λ (x: T) => P(x))", "∃ x: T, P(x)"),
        ("Exists<U>(λ (x: T) => P(x))", "Exists<U>(λ (x: T) => P(x))"),
        ("a≫b∘c", "a ≫ b ∘ c"),
        ("Not(P) ≈ Q", "(¬P) ≈ Q"),
        ("a == Not(b) == c", "a == (¬b) == c"),
        ("Not(P) ∧ Not(Q) ∨ R", "¬P ∧ ¬Q ∨ R"),
        ("Not(Exists<T>(λ (x: T) => P(x))) → Q", "¬(∃ x: T, P(x)) → Q"),
    ] {
        let src = format!("fn f → Sort {{ {input} }}");
        let printed = format_source(&src).unwrap();
        assert_eq!(printed.trim(), format!("fn f → Sort {{ {output} }}"));
        assert_eq!(format_source(&printed).unwrap(), printed);
    }
}

#[test]
fn one_field_can_stay_on_the_line_of_its_instance() {
    for text in ["instance<K: C> D<K> { law := K.law }\n", "instance D<Nat> {\n    law := 1,\n}\n"] {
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
    Exists<A>(λ (y: A) => x == y)) }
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
        _ < c := by omega,
    }
}
";
    for src in [expected, "theorem t(h: a <= b): a < c { calc { a <= b := h, < c := by omega, } }"] {
        assert_eq!(format_source(src).unwrap(), expected);
    }
}

/// Each rule of docs/library/layout-design.md.
#[test]
fn the_layout() {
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
fn what_is_left_has_no_comma() {
    let source = "fn a(high: Bool, t: List<ℕ>) → List<ℕ> {\n    [\n        match high {\n            true => 1,\n            false => 2,\n        }, 3, ..t]\n}\n";
    let once = format_by(source, &Rules::ALL).unwrap();
    assert!(once.contains("..t\n") || once.contains("..t]"), "{once}");
    assert_eq!(once, format_by(&once, &Rules::ALL).unwrap());
}

/// The layout changes no program of the library, and a second pass changes nothing.
#[test]
fn library_round_trip() {
    // `_ = b` in a `calc` and `∧`/`∨`/`↔`/`×` for `And`/`Or`/`Iff`/`Pair` have different
    // surface AST nodes, though the same proofs.
    let rules = Rules { steps: false, connectives: false, ..Rules::ALL };
    for (path, source) in &library() {
        let once = format_by(source, &rules).unwrap_or_else(|e| panic!("{path:?}: {e:?}"));
        let (a, b) = (parse_file(source), parse_file(&once));
        assert!(b.errors.is_empty(), "{path:?}: {:?}", b.errors.first());
        // The tokens too, but for commas and brackets around a call. The tree tells a comparison
        // from the types of a call.
        let words = |source: &str, ast: &Ast<'_>| -> Vec<String> {
            ast.tokens.iter().filter(|t| !matches!(t.kind, Kind::Comma | Kind::LParen | Kind::RParen))
                .map(|t| if t.kind == Kind::Arrow { "→".into() } else { source[t.span].to_owned() }).collect()
        };
        let sugar = |ast: &Ast<'_>| ast.tokens.iter().filter(|t| matches!(t.kind, Kind::Not | Kind::Exists)).count();
        let spaces = |ast: &Ast<'_>| ast.tokens.iter().filter(|t| t.kind == Kind::Namespace).count();
        if sugar(&a) == sugar(&b) && spaces(&a) == spaces(&b) { assert_eq!(words(source, &a), words(&once, &b), "{path:?}"); }
        assert_eq!(a.roots, b.roots, "{path:?}");
        assert_eq!(normalized(&a), normalized(&b), "{path:?}");
        assert_eq!(comments(source, &a.tokens), comments(&once, &b.tokens), "{path:?}");
        assert_eq!(once, format_by(&once, &rules).unwrap_or_else(|e| panic!("{path:?}: {e:?}")), "{path:?}");
        let written = format_source(source).unwrap_or_else(|e| panic!("{path:?}: {e:?}"));
        let c = parse_file(&written);
        assert!(c.errors.is_empty(), "{path:?}: {:?}", c.errors.first());
        assert_eq!(comments(source, &a.tokens), comments(&written, &c.tokens), "{path:?}");
        if rules.steps || !source.contains("calc") {
            assert_eq!(normalized_connectives(&a), normalized_connectives(&c), "connective AST mismatch in {path:?}");
        }
        assert_eq!(written, format_source(&written).unwrap(), "{path:?}");
    }
}

/// The values in a text are written as they are elsewhere, and stay on one line.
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
        let printed = format_source(source).unwrap();
        assert_eq!(printed, expected);
        assert_eq!(format_source(&printed).unwrap(), printed);
    }
}

#[test]
fn prop_inductive_and_struct_parse_unread_and_format() {
    let source = r#"import std::tactic::bv::prop;

prop inductive Le(m: Nat): Nat → Sort {
    Refl: Le(m, m),
    Step(n: Nat, h: Le(m, n)): Le(m, Succ(n)),
}

prop struct Sorted(xs: List<Nat>) {
    ok: xs == xs,
}

priv prop inductive Hidden(x: Nat) {
    Mk,
}

priv prop struct HiddenStruct(x: Nat) {
    ok: x == x,
}

mutual {
    prop inductive Even: Nat → Sort {
        EZ: Even(0),
    }

    prop inductive Odd: Nat → Sort {
        OS(n: Nat, h: Even(n)): Odd(Succ(n)),
    }
}

fn prop(prop: Nat → Sort) → Sort { prop(0) }

struct HasPropField {
    prop: Nat,
}
"#;
    let ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    assert!(ast.unread().is_empty(), "{:?}", ast.unread());
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::Prop(_))).count(), 6);

    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, source);
    assert_eq!(format_source(&formatted).unwrap(), formatted);

    // `format_ast` preserves `prop` on inductive, struct, priv prop, and mutual members.
    let printed = format_ast(&ast);
    let reparsed = parse_file(&printed);
    assert!(reparsed.errors.is_empty(), "{printed}\n{:?}", reparsed.errors);
    assert!(reparsed.unread().is_empty(), "{printed}\n{:?}", reparsed.unread());
    assert_eq!(reparsed.syntax.iter().filter(|s| matches!(s, Surface::Prop(_))).count(), 6);
    assert_eq!(normalized(&ast), normalized(&reparsed));

    // `prop` is rejected before non-inductive/non-struct declarations.
    for bad in [
        "prop fn f(x: Nat) → Nat { x }",
        "prop theorem t: 0 == 0 { Refl() }",
        "prop class C<A> { f: A → A }",
        "prop coinductive S { head: Nat }",
        "prop record R { x: Nat }",
        "prop priv inductive P { Mk }",
    ] {
        let ast = parse_file(bad);
        assert!(!ast.errors.is_empty(), "expected parse error for `{bad}`");
    }
}

#[test]
fn linear_resource_modes_and_defer_parse_unread_and_format() {
    let source = r#"linear struct SplitFile {
    fd: Nat,
}

linear inductive Handle {
    Open(fd: Nat),
}

priv linear struct HiddenFile {
    fd: Nat,
}

mutual {
    linear inductive LeftH {
        L(fd: Nat),
    }

    linear inductive RightH {
        R(fd: Nat),
    }
}

fn open(disk: &mut Disk, path: Nat) → split(disk) SplitFile {
    SplitFile { fd: path }
}

fn close(disk: &mut Disk, file: merge(disk) SplitFile) → Unit {
    ()
}

fn register(buf: &mut steady Buf) → pin(buf) Guard {
    Guard::mk
}

fn unregister(guard: unpin Guard) → Unit {
    ()
}

fn passthrough(file: forward SplitFile) → forward(file) SplitFile {
    file
}

extern C fn c_open(disk: &mut Disk, path: Nat) → split(disk) SplitFile;

fn with_defer(disk: &mut Disk) → Unit {
    let f := open(&mut disk, 0);
    defer close(&mut disk, f);
    defer let _ := close(&mut disk, f);
    defer for item in items {
        close(&mut disk, item);
    }
    ()
}

// Contextual keywords still work as ordinary identifiers and `defer()` tactic holes.
fn linear(steady: Nat, split: Nat, merge: Nat, forward: Nat, defer: Nat) → Nat {
    defer()
}
"#;
    let ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    assert!(ast.unread().is_empty(), "{:?}", ast.unread());
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::Linear(_))).count(), 5);
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::ParamResource(..))).count(), 4);
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::ReturnResource(..))).count(), 4);
    assert_eq!(ast.stmts.iter().filter(|s| matches!(s.kind, Stmt::Defer(_))).count(), 3);

    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, source);
    assert_eq!(format_source(&formatted).unwrap(), formatted);

    let printed = format_ast(&ast);
    let reparsed = parse_file(&printed);
    assert!(reparsed.errors.is_empty(), "{printed}\n{:?}", reparsed.errors);
    assert!(reparsed.unread().is_empty(), "{printed}\n{:?}", reparsed.unread());
    assert_eq!(normalized(&ast), normalized(&reparsed));

    for bad in [
        "linear fn f(x: Nat) → Nat { x }",
        "linear prop struct S { x: Nat }",
        "prop linear struct S { x: Nat }",
        "fn f() → Unit { defer return (); () }",
    ] {
        let ast = parse_file(bad);
        assert!(!ast.errors.is_empty(), "expected parse error for `{bad}`");
    }

    // `&mut steady` outside a declaration parameter type is caught by `unread()`.
    let bad_steady = parse_file("fn f(x: &mut Nat) → Unit { let y := &mut steady x; () }");
    assert!(bad_steady.errors.is_empty(), "{:?}", bad_steady.errors);
    assert!(!bad_steady.unread().is_empty(), "expected unread error for `&mut steady` in expression");
}

#[test]
fn nested_namespaces_collapse() {
    let check = |src: &str, expected: &str| {
        let out = format_source(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(out, expected, "input:\n{src}");
        assert_eq!(format_source(&out).unwrap(), out, "idempotent:\n{out}");
        let (a, b) = (parse_file(src), parse_file(&out));
        assert!(b.errors.is_empty(), "{out}: {:?}", b.errors);
        assert_eq!(normalized(&a), normalized(&b), "AST changed:\n{src}");
        assert_eq!(comments(src, &a.tokens), comments(&out, &b.tokens), "comments changed:\n{src}");
    };
    // 2-deep, 3-deep, mixed, empty, and parameterized inner.
    check(
        "namespace A {\n    namespace B {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A::B {\n    fn f() → Nat { 0 }\n}\n",
    );
    check(
        "namespace Native {\n    namespace Owning {\n        namespace InHeap {\n            // # One\n\n            fn f() → Nat { 0 }\n        }\n    }\n}\n",
        "namespace Native::Owning::InHeap {\n    // # One\n\n    fn f() → Nat { 0 }\n}\n",
    );
    check(
        "namespace A::B {\n    namespace C {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A::B::C {\n    fn f() → Nat { 0 }\n}\n",
    );
    check(
        "namespace A {\n    namespace B::C {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A::B::C {\n    fn f() → Nat { 0 }\n}\n",
    );
    check("namespace A { namespace B {} }\n", "namespace A::B {}\n");
    check(
        "namespace A {\n    namespace B<K: Ring>(x: K) {\n        fn f() → K { x }\n    }\n}\n",
        "namespace A::B<K: Ring>(x: K) {\n    fn f() → K { x }\n}\n",
    );
    // Comments outside the collapsed boundaries stay intact.
    check(
        "// outer doc\nnamespace A {\n    namespace B { // inner scope\n        fn f() → Nat { 0 }\n        // tail\n    }\n} // end\n",
        "// outer doc\nnamespace A::B { // inner scope\n    fn f() → Nat { 0 }\n    // tail\n} // end\n",
    );
    // Partial collapse when only one boundary carries a comment.
    check(
        "namespace A {\n    // about B::C\n    namespace B {\n        namespace C {\n            fn f() → Nat { 0 }\n        }\n    }\n}\n",
        "namespace A {\n    // about B::C\n    namespace B::C {\n        fn f() → Nat { 0 }\n    }\n}\n",
    );
    check(
        "namespace A {\n    namespace B {\n        // about C\n        namespace C {\n            fn f() → Nat { 0 }\n        }\n    }\n}\n",
        "namespace A::B {\n    // about C\n    namespace C {\n        fn f() → Nat { 0 }\n    }\n}\n",
    );
    // Non-collapsing cases: multi-child, sections, outer params, comments in boundaries.
    for kept in [
        "namespace A {\n    fn g() → Nat { 0 }\n\n    namespace B {\n        fn f() → Nat { 1 }\n    }\n}\n",
        "section {\n    namespace A {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A {\n    section<T> {\n        fn f(x: T) → T { x }\n    }\n}\n",
        "namespace A<K: Ring> {\n    namespace B {\n        fn f(x: K) → K { x }\n    }\n}\n",
        "namespace A { // scope A\n    namespace B {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A {\n    // before B\n    namespace B {\n        fn f() → Nat { 0 }\n    }\n}\n",
        "namespace A {\n    namespace B {\n        fn f() → Nat { 0 }\n    } // end B\n}\n",
        "namespace A {\n    namespace B {\n        fn f() → Nat { 0 }\n    }\n    // end A\n}\n",
    ] {
        check(kept, kept);
    }
    // Named rule alone and disabled rule.
    let nested = "namespace A {\n    namespace B {\n        fn f() → Nat { 0 }\n    }\n}\n";
    let only = Rules::named("namespaces").unwrap();
    assert_eq!(format_by(nested, &only).unwrap(), "namespace A::B {\n    fn f() → Nat { 0 }\n}\n");
    let without = Rules { namespaces: false, ..Rules::ALL };
    assert_eq!(format_by(nested, &without).unwrap(), nested);
}

/// A `λ` always has a space before its parameters, while calls to a value named `λ` and
/// other binder forms keep their spacing.
#[test]
fn space_after_lambda() {
    for (written, expected) in [
        ("λ(b: Bool) => b", "λ (b: Bool) => b"),
        ("λ (b: Bool) => b", "λ (b: Bool) => b"),
        ("λ(a, b: Nat) => a", "λ (a, b: Nat) => a"),
        ("λ(a: Nat, b: Bool) => a", "λ (a: Nat, b: Bool) => a"),
        ("λ{x: T} => x", "λ { x: T } => x"),
        ("λ {x: T} => x", "λ { x: T } => x"),
        ("λ{x} => x", "λ { x } => x"),
        ("λ{x: T} (y: U) => y", "λ { x: T } (y: U) => y"),
        ("λ{x: T}(y: U) => y", "λ { x: T } (y: U) => y"),
        ("λ(x: T) {y: U} => x", "λ (x: T) { y: U } => x"),
        ("λ(x: T){y: U} => x", "λ (x: T) { y: U } => x"),
        ("λ({x: T}) => x", "λ ({ x: T }) => x"),
        ("λ(implicit x: T) => x", "λ (implicit x: T) => x"),
        ("λ(inst d: C) => d", "λ (inst d: C) => d"),
        ("λ(mut x: T) => x", "λ (mut x: T) => x"),
        ("λ x => x", "λ x => x"),
        ("λ x y => x", "λ x y => x"),
        ("λ => x", "λ => x"),
        ("f(λ => x)", "f(λ => x)"),
        ("[λ => x]", "[λ => x]"),
        ("λ ⟨a, b⟩ => a", "λ ⟨a, b⟩ => a"),
        ("λ⟨a, b⟩ => a", "λ ⟨a, b⟩ => a"),
        ("λ(a, b) => a", "λ (a, b) => a"),
        ("λ[x, ..rest] => x", "λ [x, ..rest] => x"),
        ("λ(x: T) (y: U) => x", "λ (x: T) (y: U) => x"),
        ("λ(x: T)(y: U) => x", "λ (x: T) (y: U) => x"),
        ("λ n (h: P(n)) => h", "λ n (h: P(n)) => h"),
        ("λ n(h: P(n)) => h", "λ n (h: P(n)) => h"),
        ("λ(x: T) ⟨a, b⟩ => x", "λ (x: T) ⟨a, b⟩ => x"),
        ("λ ⟨a, b⟩ (x: T) => x", "λ ⟨a, b⟩ (x: T) => x"),
        ("λ(x: T) y => x", "λ (x: T) y => x"),
        ("λ(x: T) => λ(y: U) => x", "λ (x: T) => λ (y: U) => x"),
        ("f(λ(b: Bool) => b)", "f(λ (b: Bool) => b)"),
        ("g::<λ(a: A) => G(a)>(x)", "g::<λ (a: A) => G(a)>(x)"),
        ("fun(x: T) => x", "fun (x: T) => x"),
        ("λ(a, b)", "λ(a, b)"),
        ("f((<- a), b)", "f((<- a), b)"),
        ("Option<(x: A) → B>", "Option<(x: A) → B>"),
        ("Decidable(<)", "Decidable(<)"),
        ("f((h: P) (k: Q) ⊢ h)", "f((h: P) (k: Q) ⊢ h)"),
        ("f((h: P)(k: Q) ⊢ h)", "f((h: P) (k: Q) ⊢ h)"),
        ("f(x y ⊢ x)", "f(x y ⊢ x)"),
    ] {
        let src = format!("fn f → T {{ {written} }}\n");
        let want = format!("fn f → T {{ {expected} }}\n");
        let once = format_source(&src).unwrap_or_else(|e| panic!("{written}: {e:?}"));
        assert_eq!(once, want, "{written}");
        assert_eq!(format_source(&once).unwrap(), once, "idempotency: {written}");
        assert_eq!(normalized(&parse_file(&src)), normalized(&parse_file(&once)), "round-trip: {written}");
    }
}

#[test]
fn single_statement_blocks_stay_inline() {
    for (src, expected) in [
        ("theorem t(h: a = b): P(b) { rw(h); e }\n", "theorem t(h: a = b): P(b) { rw(h); e }\n"),
        ("theorem t(a, b: x = y): P { rw(a, b); Refl() }\n", "theorem t(a, b: x = y): P { rw(a, b); Refl() }\n"),
        ("theorem t(h: a = b, q: P(a)): P(b) { rw(h) in q; q }\n", "theorem t(h: a = b, q: P(a)): P(b) { rw(h) in q; q }\n"),
        ("fn f(x: Nat) → Nat { let y := x; y }\n", "fn f(x: Nat) → Nat { let y := x; y }\n"),
        // Short multi-line `{ rw(...); expr }` collapses cleanly when it fits within 120 chars.
        ("theorem t(h: a = b): P(b) {\n    rw(-h);\n    e\n}\n", "theorem t(h: a = b): P(b) { rw(-h); e }\n"),
        ("theorem t(h: a = b, q: P(a)): P(b) {\n    rw(h) in q;\n    q\n}\n", "theorem t(h: a = b, q: P(a)): P(b) { rw(h) in q; q }\n"),
        // Comments, multi-statement blocks, and multi-line `let` blocks stay multi-line.
        ("theorem t(h: a = b): P(b) {\n    // step\n    rw(-h);\n    e\n}\n", "theorem t(h: a = b): P(b) {\n    // step\n    rw(-h);\n    e\n}\n"),
        ("theorem t(h, g: a = b): P { rw(h); rw(g); e }\n", "theorem t(h, g: a = b): P {\n    rw(h);\n    rw(g);\n    e\n}\n"),
        ("fn f(x: Nat) → Nat {\n    let y := x;\n    y\n}\n", "fn f(x: Nat) → Nat {\n    let y := x;\n    y\n}\n"),
        // A broken head still opens its `{ rw(h); e }` body.
        (
            "theorem t(\n    // comment\n    h: a = b,\n): P(b) { rw(h); e }\n",
            "theorem t(\n    // comment\n    h: a = b,\n): P(b) {\n    rw(h);\n    e\n}\n",
        ),
    ] {
        let once = format_source(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(once, expected, "input:\n{src}");
        assert_eq!(format_source(&once).unwrap(), once, "idempotent:\n{once}");
        assert_eq!(normalized(&parse_file(src)), normalized(&parse_file(&once)), "AST:\n{src}");
    }
}

#[test]
fn legacy_pipe_lambdas_and_theorem_eq_are_refused() {
    for bad in [
        "fn f → T { |x: Nat| x + 1 }\n",
        "fn f → T { |x| x + 1 }\n",
        "fn f → T { |x, y| x + y }\n",
        "fn f → T { |x: A, y: B| f(x, y) }\n",
        "theorem t(x: Nat): x = x = Refl();\n",
        "theorem t(x: Nat): x < x + 1 = by omega;\n",
        "theorem t: a = b := calc { a = b := h };\n",
        "fn f() -> Nat = 0;\n",
    ] {
        assert!(format_source(bad).is_err(), "expected refusal for:\n{bad}");
    }
    // Pipe operators, absolute values, and λ in generic arguments still format cleanly.
    for kept in [
        "instance Bind<λ (A: Type) => Result<A, E>> { bind := λ x f => x }\n",
        "fn f(x: ℕ) → ℕ { any((|), x, 3) }\n",
        "axiom q<K: OrderedRing>(x, e: K, h: |x - 1| <= e): |x| <= e + 1;\n",
    ] {
        assert_eq!(format_source(kept).unwrap(), kept);
    }
}

#[test]
fn canonicalize_connectives_and_pairs() {
    for (input, output) in [
        // Bare and turbofish spellings, plus trailing commas.
        ("And<P, Q>", "P ∧ Q"),
        ("And::<P, Q>", "P ∧ Q"),
        ("And<P, Q,>", "P ∧ Q"),
        ("Or<P, Q>", "P ∨ Q"),
        ("Or::<P, Q>", "P ∨ Q"),
        ("Iff<P, Q>", "P ↔ Q"),
        ("Iff::<P, Q>", "P ↔ Q"),
        ("Pair<A, B>", "A × B"),
        ("Pair::<A, B>", "A × B"),
        // Associativity: ∧, ∨, × are right-associative; ↔ is left-associative.
        ("And<P, And<Q, R>>", "P ∧ Q ∧ R"),
        ("And<And<P, Q>, R>", "(P ∧ Q) ∧ R"),
        ("Or<P, Or<Q, R>>", "P ∨ Q ∨ R"),
        ("Or<Or<P, Q>, R>", "(P ∨ Q) ∨ R"),
        ("Iff<Iff<P, Q>, R>", "P ↔ Q ↔ R"),
        ("Iff<P, Iff<Q, R>>", "P ↔ (Q ↔ R)"),
        ("Iff<Iff<P, R>, Iff<Q, S>>", "P ↔ R ↔ (Q ↔ S)"),
        ("Pair<A, Pair<B, C>>", "A × B × C"),
        ("Pair<Pair<A, B>, C>", "(A × B) × C"),
        // Precedence with arrows, connectives, negation, comparisons, arithmetic.
        ("Pair<A, B> → C", "A × B → C"),
        ("A → Pair<B, C>", "A → B × C"),
        ("Pair<A → B, C>", "(A → B) × C"),
        ("Pair<A, B → C>", "A × (B → C)"),
        ("And<P, Q> → R", "P ∧ Q → R"),
        ("P → And<Q, R>", "P → Q ∧ R"),
        ("And<P → Q, R>", "(P → Q) ∧ R"),
        ("And<P, Q → R>", "P ∧ (Q → R)"),
        ("And<P, Or<Q, R>>", "P ∧ (Q ∨ R)"),
        ("Or<And<P, Q>, R>", "P ∧ Q ∨ R"),
        ("Iff<Or<P, Q>, And<R, S>>", "P ∨ Q ↔ R ∧ S"),
        ("And<Iff<P, Q>, R>", "(P ↔ Q) ∧ R"),
        ("¬And<P, Q>", "¬(P ∧ Q)"),
        ("Not(And<P, Q>)", "¬(P ∧ Q)"),
        ("And<¬P, ¬Q>", "¬P ∧ ¬Q"),
        ("And<Not(P), Not(Q)>", "¬P ∧ ¬Q"),
        ("Not(Pair<A, B>)", "¬A × B"),
        ("Pair<¬A, B>", "(¬A) × B"),
        ("Pair<Not(A), B>", "(¬A) × B"),
        ("And<a == b, c == d>", "a == b ∧ c == d"),
        ("Pair<a == b, c == d>", "(a == b) × (c == d)"),
        ("Pair<a + b, c + d>", "(a + b) × (c + d)"),
        ("Pair<a * b, c * d>", "a * b × c * d"),
        // Binders and borrows.
        ("And<∀ x: A, P(x), Q>", "(∀ x: A, P(x)) ∧ Q"),
        ("And<P, ∀ x: A, Q(x)>", "P ∧ ∀ x: A, Q(x)"),
        ("And<P, ∀ x: A, Q(x)> → R", "P ∧ (∀ x: A, Q(x)) → R"),
        ("And<∃ x: A, P(x), Q>", "(∃ x: A, P(x)) ∧ Q"),
        ("And<Exists<A>(λ (x: A) => P(x)), Q>", "(∃ x: A, P(x)) ∧ Q"),
        ("Pair<(x: A) → B, C>", "((x: A) → B) × C"),
        ("&mut Pair<A, B>", "&mut A × B"),
        ("&mut And<P, Q>", "&mut (P ∧ Q)"),
        ("Pair::<&mut A, B>", "(&mut A) × B"),
        // Inside generics, calls (including named-argument guard), and tuples.
        ("Option<Pair<A, B>>", "Option<A × B>"),
        ("List<Option<Pair<A, List<B>>>>", "List<Option<A × List<B>>>"),
        ("f(And<P, Q>)", "f(P ∧ Q)"),
        ("f(And<a = b, c>)", "f((a = b ∧ c))"),
        ("f(And<a == b, c>)", "f(a == b ∧ c)"),
        ("f(x = And<a = b, c>)", "f(x = a = b ∧ c)"),
        ("Iff::mk<Or<P, R>, Or<Q, S>>(mp, mpr)", "Iff::mk<P ∨ R, Q ∨ S>(mp, mpr)"),
        // Non-rewrites: Nil/Cons, qualified paths, constructors, wrong arity, record literals.
        ("Nil", "Nil"),
        ("Cons(x, Nil)", "Cons(x, Nil)"),
        ("std::core::logic::And<P, Q>", "std::core::logic::And<P, Q>"),
        ("N::Or<P, Q>", "N::Or<P, Q>"),
        ("N::Pair<A, B>", "N::Pair<A, B>"),
        ("And::mk<P, Q>(p, q)", "And::mk<P, Q>(p, q)"),
        ("Or::Inl<P, Q>(p)", "Or::Inl<P, Q>(p)"),
        ("Pair::mk<A, B>(a, b)", "Pair::mk<A, B>(a, b)"),
        ("And<P>", "And<P>"),
        ("And<P, Q, R>", "And<P, Q, R>"),
        ("Pair<A>", "Pair<A>"),
        ("Pair<A, B, C>", "Pair<A, B, C>"),
        ("And<P, Q> { left: p, right: q }", "And<P, Q> { left: p, right: q }"),
        ("Pair<A, B> { fst: a, snd: b }", "Pair<A, B> { fst: a, snd: b }"),
    ] {
        let src = format!("fn f → Sort {{ {input} }}\n");
        let want = format!("fn f → Sort {{ {output} }}\n");
        let once = format_source(&src).unwrap_or_else(|e| panic!("{input}: {e:?}"));
        assert_eq!(once, want, "input: {input}");
        assert_eq!(format_source(&once).unwrap(), once, "idempotent: {input}");
        let (a, b) = (parse_file(&src), parse_file(&once));
        assert!(b.errors.is_empty(), "{once}: {:?}", b.errors);
        assert_eq!(normalized_connectives(&a), normalized_connectives(&b), "AST mismatch: {input} -> {output}");
    }

    // Declaration headers and uses before/inside a definition stay intact; uses after rewrite.
    let defining = "\
fn before<P, Q>(h: And<P, Q>) → And<P, Q> { h }

prop struct And<P, Q> {
    left: P,
    right: Q,
}

theorem and_swap<P, Q>(h: And<P, Q>): And<Q, P> { And::mk(left = h.right, right = h.left) }

prop inductive Or<P, Q> {
    Inl(p: P),
    Inr(q: Q),
}

theorem or_swap<P, Q>(h: Or<P, Q>): Or<Q, P> { h }

prop struct Iff<P, Q> {
    mp: P → Q,
    mpr: Q → P,
}

theorem iff_refl<P>(): Iff<P, P> { Iff::mk(mp = λ p => p, mpr = λ p => p) }

struct Pair<A, B> {
    fst: A,
    snd: B,
}

fn Pair::swap<A, B>(p: Pair<A, B>) → Pair<B, A> { Pair::mk(p.snd, p.fst) }
";
    let expected = "\
fn before<P, Q>(h: And<P, Q>) → And<P, Q> { h }

prop struct And<P, Q> {
    left: P,
    right: Q,
}

theorem and_swap<P, Q>(h: P ∧ Q): Q ∧ P { And::mk(left = h.right, right = h.left) }

prop inductive Or<P, Q> {
    Inl(p: P),
    Inr(q: Q),
}

theorem or_swap<P, Q>(h: P ∨ Q): Q ∨ P { h }

prop struct Iff<P, Q> {
    mp: P → Q,
    mpr: Q → P,
}

theorem iff_refl<P>(): P ↔ P { Iff::mk(mp = λ p => p, mpr = λ p => p) }

struct Pair<A, B> {
    fst: A,
    snd: B,
}

fn Pair::swap<A, B>(p: A × B) → B × A { Pair::mk(p.snd, p.fst) }
";
    let formatted = format_source(defining).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);

    // Shadowed declaration inside a named namespace does not rewrite inside that namespace.
    let shadowed = "\
namespace Local {
    struct Pair<A, B> {
        a: A,
        b: B,
    }

    fn first<A, B>(p: Pair<A, B>) → A { p.a }
}

section<A, B>(p: Pair<A, B>) {
    fn out() → Pair<A, B> { p }
}
";
    let shadowed_expected = "\
namespace Local {
    struct Pair<A, B> {
        a: A,
        b: B,
    }

    fn first<A, B>(p: Pair<A, B>) → A { p.a }
}

section<A, B>(p: A × B) {
    fn out() → A × B { p }
}
";
    assert_eq!(format_source(shadowed).unwrap(), shadowed_expected);
    assert_eq!(format_source(shadowed_expected).unwrap(), shadowed_expected);

    // Named tuples and comments survive intact.
    let named = "fn split<A, B>(x: (left: Pair<A, B>, right: Pair<B, A>)) → Pair<A, B> { x.left }\n";
    assert_eq!(
        format_source(named).unwrap(),
        "fn split<A, B>(x: (left: A × B, right: B × A)) → A × B { x.left }\n",
    );
    let commented = "fn f → Sort {\n    And< // left\n        P, // mid\n        Q\n    >\n}\n";
    let commented_out = format_source(commented).unwrap();
    assert!(commented_out.contains("// left") && commented_out.contains("// mid") && commented_out.contains("∧"), "{commented_out}");
    assert_eq!(format_source(&commented_out).unwrap(), commented_out);

    // Rule toggle via Rules::named and connectives: false.
    let sample = "fn f(p: Pair<A, B>) → And<P, Q> { p }\n";
    let only = Rules::named("connectives").unwrap();
    assert_eq!(format_by(sample, &only).unwrap(), "fn f(p: A × B) → P ∧ Q { p }\n");
    let without = Rules { connectives: false, ..Rules::ALL };
    assert_eq!(format_by(sample, &without).unwrap(), sample);
}
