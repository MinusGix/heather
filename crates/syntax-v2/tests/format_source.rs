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
        assert_eq!(a.tokens.len(), b.tokens.len(), "{path:?}");
        for (left, right) in a.tokens.iter().zip(&b.tokens) {
            assert_eq!(left.kind, right.kind, "{path:?}");
            let spelling = if left.kind == Kind::Arrow { "→" } else { &source.as_str()[left.span] };
            assert_eq!(spelling, &formatted.as_str()[right.span], "{path:?}");
        }
        assert_eq!(a.roots, b.roots, "{path:?}");
        assert_eq!(a.symbols, b.symbols, "{path:?}");
        assert_eq!(format_ast(&a), format_ast(&b), "{path:?}");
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
fn gaps_and_literals() {
    for (src, expected) in [
        ("fn f<T>()->F<T>{g(| x:T |x-1)}", "fn f<T>() → F<T> { g(|x: T| x - 1) }\n"),
        (" // only  \r\n// last", "// only\n// last\n"),
        ("def s=\"// ->\";// ->", "def s = \"// ->\"; // ->\n"),
        ("fn f( // arg\nx:T)->T{x}", "fn f( // arg\n    x: T\n) → T { x }\n"),
    ] {
        assert_eq!(format_source(src).unwrap(), expected);
        assert_eq!(format_source(expected).unwrap(), expected);
    }
    assert!(format_source("// keep\nfn oops {").is_err());
}
