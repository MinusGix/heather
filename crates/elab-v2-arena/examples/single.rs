#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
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
    let mode = args.next().expect("new | verify | rollback | shared | diamond");
    let n: usize = args.next().unwrap().parse().unwrap();
    if matches!(mode.as_str(), "shared" | "diamond") {
        return queries(n, mode == "diamond");
    }
    let src = source(n);
    let ast = heather_syntax_v2::parse_file(&src);
    if mode == "rollback" {
        let mut module = Module::default();
        module.extend_with(&ast, drop).unwrap();
        let bad = heather_syntax_v2::parse_file("theorem bad: 123 == 456 = Refl();");
        let mut samples = [0; 11];
        for ns in &mut samples {
            let start = Instant::now();
            let result = module.extend_with(&bad, |_| panic!("published bad"));
            *ns = start.elapsed().as_nanos();
            assert_eq!(result.unwrap_err().message, "K1 rejected declaration");
            assert_eq!(module.len(), n);
        }
        samples.sort_unstable();
        println!("{mode} {n} median {} ns", samples[5]);
        return;
    }
    if mode == "verify" {
        use heather_k1::{wire, Decl, Node::{Const, Lam, Nat, Pi, Var}};
        let mut module = Module::default();
        let mut results = Vec::with_capacity(n);
        module.extend_with(&ast, |d| results.push(d)).unwrap();
        let decls = module.reference_batch(0, &results).unwrap();
        assert_eq!((decls.len(), module.len()), (n, n));
        // source declares ident at slot 0 and step0 at slot 2. Check the
        // elaborated step0 against the source, including the implicit Nat.
        let ident_x = Const(0, vec![]).expr().apps([Nat.expr(), Var(0).expr()]);
        assert_eq!(decls[2], Decl::Def {
            univ_params: 0,
            ty: Pi(Nat.expr(), Nat.expr()).expr(),
            body: Lam(Nat.expr(), ident_x).expr(),
            reducible: true,
        }, "step0");
        // Both exports use reference_input. This checks API consistency only.
        for (i, d) in results.into_iter().enumerate() {
            let heather_elab_v2_arena::Checked::Term(d) = d else { panic!() };
            assert_eq!(decls[i], module.reference(d), "declaration {i}");
        }
        let bytes = wire::encode(&decls).unwrap();
        let limits = wire::Limits { nodes: 4_000_000, elements: 8_000_000, ..Default::default() };
        assert_eq!(wire::replay(&bytes, limits).unwrap().len(), n);
        println!("verified step0, export consistency and K1 replay for {n} declarations");
        return;
    }
    assert_eq!(mode, "new", "expected new, verify, rollback, shared or diamond");
    let start = Instant::now();
    let mut decls = Vec::with_capacity(n);
    let mut module = Module::default();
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
    assert_eq!((module.len(), decls.len()), (n, n));
    println!(
        "{mode} {n} {:.3} {:.0} {} {}",
        seconds * 1000.,
        n as f64 / seconds,
        kib("VmHWM:"),
        kib("VmRSS:")
    );
    black_box((&src, &ast, &module, &decls));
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
    let mut module = Module::default();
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
