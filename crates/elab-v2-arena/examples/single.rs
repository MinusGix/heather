#![forbid(unsafe_code)]
use heather_elab_v2::Module as Old;
use heather_elab_v2_arena::Module as New;
use std::{fmt::Write, hint::black_box, time::Instant};

// Keep byte-for-byte in sync with k1-bench/src/mathlib.rs::single.
fn source(n: usize) -> String {
    let mut src = String::from(
        "fn ident(implicit A: Sort, x: A) -> A { x }
        axiom merge(x: Nat, y: Nat): Nat;
        fn step0(x: Nat) -> Nat { ident(x) }
        theorem law0(x: Nat): step0(x) == x = Refl();\n",
    );
    for i in 1..n / 2 - 1 {
        let prev = i - 1;
        let parent = i / 2;
        writeln!(
            src,
            "fn step{i}(x: Nat) -> Nat {{
            match x {{ Zero => 0, Succ(k) => ident(merge(step{prev}(k), step{parent}(k))) }}
        }}
        theorem law{i}(x: Nat): ident(step{i}(x)) == step{i}(x) = Refl();"
        )
        .unwrap();
    }
    src
}
fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().expect("old | new | verify");
    let n: usize = args.next().unwrap().parse().unwrap();
    let src = source(n);
    let ast = heather_syntax_v2::parse_file(&src);
    if mode == "verify" {
        let mut decls = Vec::with_capacity(n);
        Old::default().extend_with(&ast, |d| decls.push(d)).unwrap();
        let mut i = 0;
        New::default()
            .extend_with(&ast, |d| {
                assert_eq!(decls[i], d, "declaration {i}");
                i += 1;
            })
            .unwrap();
        assert_eq!((decls.len(), i), (n, n));
        println!("matched {i}");
        return;
    }
    macro_rules! measure {
        ($module:ty) => {{
            let start = Instant::now();
            let mut decls = Vec::with_capacity(n);
            let mut module = <$module>::default();
            module.extend_with(&ast, |d| decls.push(d)).unwrap();
            let seconds = start.elapsed().as_secs_f64();
            let status = std::fs::read_to_string("/proc/self/status").unwrap();
            let kib = |key: &str| {
                status
                    .lines()
                    .find_map(|l| l.strip_prefix(key))
                    .unwrap()
                    .split_whitespace()
                    .next()
                    .unwrap()
            };
            assert_eq!((module.env().len(), decls.len()), (n, n));
            println!(
                "{mode} {n} {:.3} {:.0} {} {}",
                seconds * 1000.,
                n as f64 / seconds,
                kib("VmHWM:"),
                kib("VmRSS:")
            );
            black_box((&src, &ast, &module, &decls));
        }};
    }
    match mode.as_str() {
        "old" => measure!(Old),
        "new" => measure!(New),
        _ => panic!("expected old, new or verify"),
    }
}
