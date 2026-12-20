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
    let mode = args.next().expect("old | new | verify | rollback | old-rollback | shared | diamond");
    let n: usize = args.next().unwrap().parse().unwrap();
    if matches!(mode.as_str(), "shared" | "diamond") {
        return queries(n, mode == "diamond");
    }
    let src = source(n);
    let ast = heather_syntax_v2::parse_file(&src);
    macro_rules! rollback {
        ($module:ty, $len:expr, $check:expr) => {{
            let mut module = <$module>::default();
            module.extend_with(&ast, drop).unwrap();
            let bad = heather_syntax_v2::parse_file("theorem bad: 123 == 456 = Refl();");
            let mut samples = [0; 11];
            for ns in &mut samples {
                let start = Instant::now();
                let result = module.extend_with(&bad, |_| panic!("published bad"));
                *ns = start.elapsed().as_nanos();
                ($check)(result.unwrap_err());
                assert_eq!(($len)(&module), n);
            }
            samples.sort_unstable();
            println!("{mode} {n} median {} ns", samples[5]);
            return;
        }};
    }
    if mode == "rollback" {
        rollback!(New, New::len, |e: heather_elab_v2_arena::Error| assert_eq!(e.message, "K1 rejected declaration"));
    }
    if mode == "old-rollback" {
        rollback!(Old, |m: &Old| m.env().len(), drop);
    }
    if mode == "verify" {
        let mut decls = Vec::with_capacity(n);
        Old::default().extend_with(&ast, |d| decls.push(d)).unwrap();
        let mut i = 0;
        let mut direct = New::default();
        let mut results = Vec::new();
        direct.extend_with(&ast, |d| results.push(d)).unwrap();
        for d in results {
            let heather_elab_v2_arena::Checked::Term(d) = d else {
                panic!()
            };
            assert_eq!(decls[i], direct.reference(d), "declaration {i}");
            i += 1;
        }
        assert_eq!((decls.len(), i), (n, n));
        println!("matched {i}");
        return;
    }
    macro_rules! measure {
        ($module:ty,$len:expr) => {{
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
            assert_eq!((($len)(&module), decls.len()), (n, n));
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
        "old" => measure!(Old, |m: &Old| m.env().len()),
        "new" => measure!(New, New::len),
        _ => panic!("expected old, new, verify, rollback, shared or diamond"),
    }
}

// Build the index once. Time fresh query declarations, including kernel
// checking. In the diamond both premises need the same leaf instance.
fn queries(n: usize, diamond: bool) {
    let mut setup = String::from("axiom Leaf(a: Nat, b: Nat): Sort;");
    for i in 0..n {
        writeln!(setup, "inst axiom leaf{i}: Leaf(0,{i});").unwrap();
    }
    let class = if diamond {
        setup.push_str(
            "axiom Left(i: Nat): Sort;
            axiom Right(i: Nat): Sort;
            axiom Top(i: Nat): Sort;
            inst axiom left(implicit i: Nat, inst l: Leaf(0,i)): Left(i);
            inst axiom right(implicit i: Nat, inst l: Leaf(0,i)): Right(i);
            inst axiom top(implicit i: Nat, inst a: Left(i), inst b: Right(i)): Top(i);",
        );
        "Top(i)"
    } else {
        "Leaf(0,i)"
    };
    writeln!(setup, "axiom read(i: Nat, inst d: {class}): Nat;").unwrap();
    let mut module = New::default();
    module
        .extend_with(&heather_syntax_v2::parse_file(&setup), drop)
        .unwrap();
    let mut src = String::new();
    for i in 0..n {
        writeln!(src, "fn query{i} -> Nat {{ read({i}) }}").unwrap()
    }
    let ast = heather_syntax_v2::parse_file(&src);
    let start = Instant::now();
    let before = module.len();
    module.extend_with(&ast, drop).unwrap();
    let seconds = start.elapsed().as_secs_f64();
    assert_eq!(module.len() - before, n);
    println!(
        "{class} {n} {:.3} ms {:.0} queries/s",
        seconds * 1000.,
        n as f64 / seconds
    );
}
