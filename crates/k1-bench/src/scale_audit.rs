#![forbid(unsafe_code)]
//! Run via bash crates/k1-bench/scale-audit.sh.
use heather_elab_v2_arena::{Module, registry::*};
use heather_k1::{Node::*, wire};
use heather_syntax_v2::parse_file;
use std::{hint::black_box, process::Command, time::Instant};

fn median<T>(mut f: impl FnMut() -> T) -> f64 {
    let batch = |f: &mut dyn FnMut() -> T, n| {
        let start = Instant::now();
        for _ in 0..n {
            black_box(f());
        }
        start.elapsed().as_secs_f64() * 1e6 / n as f64
    };
    let mut n = 1;
    while batch(&mut f, n) * (n as f64) < 2000. {
        n *= 2;
    }
    let mut samples = [0.; 5];
    for s in &mut samples {
        *s = batch(&mut f, n);
    }
    samples.sort_by(f64::total_cmp);
    samples[2]
}

fn registry(n: u32) {
    let mut d = RegistryDelta::default();
    for i in 0..n {
        let head = format!("H{i}");
        let priority = (i % 13) as i32;
        if i % 2 == 0 {
            d.instances.push(InstanceRow {
                class_sym: format!("C{}", i / 2 % 128),
                heads: vec![head],
                decl_id: i,
                priority,
                specificity: 1,
            });
        } else {
            d.entries.push(RegistryRow {
                table: format!("T{}", i / 2 % 128),
                head,
                decl_id: i,
                priority,
                payload_hash: [i as u8; 32],
            });
        }
    }
    let bytes = d.encode().unwrap();
    assert_eq!(RegistryDelta::decode(&bytes).unwrap(), d);
    let a = median(|| d.encode().unwrap());
    let b = median(|| RegistryDelta::decode(&bytes).unwrap());
    let c = median(|| d.class_hashes());
    let t = median(|| d.table_hashes());
    let merge = |k| {
        let size = d.instances.len() / k;
        let parts: Vec<_> = (0..k)
            .map(|i| RegistryDelta {
                instances: d.instances[i * size..(i + 1) * size].to_vec(),
                entries: d.entries[i * size..(i + 1) * size].to_vec(),
                ..Default::default()
            })
            .collect();
        let refs: Vec<_> = parts.iter().collect();
        let v = RegistryView::merge(&refs);
        assert!(
            v.instances("C0")
                .windows(2)
                .all(|p| p[0].priority >= p[1].priority)
        );
        median(|| RegistryView::merge(&refs))
    };
    let x = merge(10);
    let y = merge(50);
    let (ch, th) = (d.class_hashes(), d.table_hashes());
    let (ch2, th2) = (ch.clone(), th.clone());
    let lookup = |k| {
        let mut r = RegistryReads::default();
        for i in 0..k {
            r.record_class(format!("C{i}"));
            r.record_table(format!("T{i}"));
        }
        median(|| black_box(&r).matches_hashes(&ch, &ch2, &th, &th2)) * 1000.
    };
    println!(
        "{n} {} {a:.2} {b:.2} {c:.2} {t:.2} {x:.2} {y:.2} {:.2} {:.2}",
        bytes.len(),
        lookup(1),
        lookup(128)
    );
}

fn diamond(depth: usize, width: usize) {
    let mut src = String::new();
    for i in 0..=depth {
        src += &format!("axiom C{i}(A: Sort): Sort; ");
    }

    for i in 0..depth {
        for j in 0..width {
            src += &format!(
                "inst axiom edge{i}x{j}(inst d: C{}(Nat)): C{i}(Nat); ",
                i + 1
            );
        }
    }
    // Insert the generic last. A pure recency order would skip every dead end.
    src += "inst axiom fallback(implicit A: Sort): C0(A); axiom read(inst d: C0(Nat)): Nat;";
    let goal = parse_file("fn answer -> Nat { read() }");
    // Use fresh modules so the successful declaration never collides.
    let setup = parse_file(&src);
    let mut samples = vec![];
    for i in 0..6 {
        let mut m = Module::default();
        m.extend(&setup).unwrap();
        m.take_registry();
        let start = Instant::now();
        m.extend(&goal).unwrap();
        let us = start.elapsed().as_secs_f64() * 1e6;
        assert_eq!(m.registry_reads().classes.len(), depth + 1);
        if i > 0 {
            samples.push(us);
        }
    }
    samples.sort_by(f64::total_cmp);
    println!("diamond {depth} {width} {:.2}", samples[2]);
}

fn probe() {
    for bad in ["", "inst axiom bad(inst d: D(Box(0))): Goal;"] {
        let mut m = Module::default();
        m.extend(&parse_file(&format!(
            "axiom Box(i: Nat): Sort; axiom D(A: Sort): Sort; axiom Goal: Sort;
 inst axiom hit: D(Box(1)); inst axiom good(inst d: D(Box(1))): Goal; {bad}
 axiom read(inst d: Goal): Nat;"
        )))
        .unwrap();
        println!(
            "bad={} {:?}",
            !bad.is_empty(),
            m.extend(&parse_file("fn result -> Nat { read() }"))
        );
    }
}

fn main() {
    probe();
    gm_probes();
    hash_probe();
    println!(
        "rows bytes encode_us decode_us classes_us tables_us merge10_us merge50_us pair_ns all_ns"
    );
    for n in [1000, 10000, 50000, 100000] {
        registry(n);
    }
    println!("diamond depth width query_us");
    for (d, w) in [(4, 4), (12, 16), (22, 64)] {
        diamond(d, w);
    }
    println!("function elab_us replay_us bytes");
    println!(
        "function n stock_ns raised_ns kernel_result kernel_us strict_result strict_us without_equation"
    );
    decreases();
    println!(
        "{}",
        std::fs::read_to_string("/proc/self/status")
            .unwrap()
            .lines()
            .find(|s| s.starts_with("VmHWM"))
            .unwrap()
    );
}

fn c_time(source: &str, expected: u64, limit: u32) -> String {
    assert!(source.contains("unsigned depth = 128;"));
    let mut c = source.replace(
        "unsigned depth = 128;",
        &format!("unsigned depth = {limit};"),
    );
    c += r#"
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    uint64_t expected = strtoull(argv[1], NULL, 10);
    for(int j=0;j<6;j++){
        clock_t start=clock();
        for(int i=0;i<2000;i++){
            Slot slots[1];
            Arena a={slots,1,OK};
            Value v=k1_run(&a);
            if(a.fault==DEPTH_LIMIT) return 2;
            if(a.fault || v.kind!=NAT || v.number!=expected) return 3;
        }
        if(j) printf("%.2f\n",1e9*(clock()-start)/CLOCKS_PER_SEC/2000);
    }
    return 0;
}"#;
    std::fs::write("run.c", c).unwrap();
    assert!(
        Command::new("gcc")
            .args(["-std=c99", "-O2", "-fno-inline", "run.c", "-o", "bench"])
            .status()
            .unwrap()
            .success()
    );
    let out = Command::new("./bench")
        .arg(expected.to_string())
        .output()
        .unwrap();
    if out.status.code() == Some(2) {
        return "Depth".into();
    }
    assert!(out.status.success(), "{:?}", out.status);
    let mut times: Vec<f64> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|x| x.parse().unwrap())
        .collect();
    times.sort_by(f64::total_cmp);
    format!("{:.2}", times[2])
}

fn decreases() {
    for (name, body) in [
        ("halve", "0 => 0, 1 => 0, Succ(Succ(k)) => Succ(halve(k))"),
        ("countdown", "Zero => 0, Succ(k) => countdown(k)"),
    ] {
        let src = format!("fn {name}(n: Nat) -> Nat decreases n {{ match n {{ {body} }} }}");
        let ast = parse_file(&src);
        let elaborate = || {
            let mut m = Module::default();
            let mut batch = vec![];
            m.extend_with(&ast, |d| batch.push(d)).unwrap();
            (m, batch)
        };
        let el = median(elaborate);
        let (m, batch) = elaborate();
        let decls = m.reference_batch(0, &batch).unwrap();
        let bytes = wire::encode(&decls).unwrap();
        let replay = || wire::replay(&bytes, wire::Limits::default()).unwrap();
        let re = median(replay);
        let env = replay();
        assert_eq!(env.len(), m.len());
        println!("{name} {:.2} {:.2} {}", el, re, bytes.len());
        for n in [100, 1000, 10000] {
            let expected = if name == "halve" { n / 2 } else { 0 };
            let id = m.lookup(name).unwrap();
            let root = Const(id, vec![]).expr().app(NatLit(n).expr());
            let p = heather_k1_codegen::erase_decls(&decls, &root).unwrap();
            let c = p.c99();
            let eval = || p.run(20_000_000);
            let ir = match eval() {
                Ok(heather_k1_codegen::Value::Nat(x)) if x == expected => {
                    format!("OK {:.2}", median(eval))
                }
                Err(heather_k1_codegen::Error::DepthLimit) => "Depth -".to_string(),
                other => panic!("unexpected strict result {other:?}"),
            };
            assert!(c.contains(&format!("fn_global_{id}(a, &arg_")));
            let stock = c_time(&c, expected, 128);
            let raised = c_time(&c, expected, 20000);
            let full = || env.def_eq(0, &root, &NatLit(expected).expr(), 20_000_000);
            let result = full();
            assert_eq!(result, Ok(true));
            assert_ne!(raised, "Depth");
            let kernel = median(full);
            let strict = match heather_k1_codegen::erase_decls(&decls[..decls.len() - 1], &root) {
                Ok(p) => format!(
                    "{:?} {:.2}",
                    p.run(20_000_000),
                    median(|| p.run(20_000_000))
                ),
                Err(e) => format!("{e:?}"),
            };
            println!("{name} {n} {stock} {raised} {result:?} {kernel:.2} {ir} {strict}");
        }
    }
}

fn gm_probes() {
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(
        &parse_file(
            "
        fn again(n: Nat, cb: Nat -> Nat -> Nat) -> Nat { cb(n,0) }
        fn countdown(n: Nat) -> Nat decreases n {
            match n { Zero => 0, Succ(k) => countdown(k) }
        }",
        ),
        |d| batch.push(d),
    )
    .unwrap();
    let mut ds = m.reference_batch(0, &batch).unwrap();
    let f = Const(m.lookup("countdown").unwrap(), vec![]).expr();
    let lhs = f.app(Var(0).expr());
    let cb = Lam(Nat.expr(), Lam(Nat.expr(), f.app(Var(1).expr())).expr()).expr();
    let rhs = Const(m.lookup("again").unwrap(), vec![])
        .expr()
        .app(Var(0).expr())
        .app(cb);
    *ds.last_mut().unwrap() = heather_k1::Decl::Def {
        univ_params: 0,
        reducible: false,
        ty: Pi(Nat.expr(), Id(Nat.expr(), lhs.clone(), rhs).expr()).expr(),
        body: Lam(Nat.expr(), Refl(Nat.expr(), lhs).expr()).expr(),
    };
    let env = wire::replay(&wire::encode(&ds).unwrap(), wire::Limits::default()).unwrap();
    let root = f.app(NatLit(3).expr());
    assert!(env.def_eq(0, &root, &Zero.expr(), 2_000_000).unwrap());
    println!(
        "adjacent equation {:?}",
        heather_k1_codegen::erase_decls(&ds, &root).map(|p| format!("{:?}", p.run(10000)))
    );
    let mut m = Module::default();
    let src = "class Pick(A: Sort) { pick: A -> A -> A }
        inst fn left -> Pick(Nat) { MkPick(|x: Nat, y: Nat| x) }
        designation < := Pick::pick;
        fn guard(n: Nat) -> Nat { 0 < n }
        fn drain(mut x: Nat) -> Nat {
            while 0 < x decreasing x { x = x - 1; }
            x
        }
        theorem off: guard(3) == 0 = Refl();
        theorem drained: drain(3) == 0 = Refl();";
    println!("guard {:?}", m.extend(&parse_file(src)));
    let mut m = Module::default();
    m.extend(&parse_file(
        "axiom D(A: Sort): Sort; axiom read(inst d: D(Nat)): Nat;",
    ))
    .unwrap();
    m.take_registry();
    let before = m.len();
    let err = m
        .extend_with(
            &parse_file("fn bad(x: Nat) -> Nat decreases x { read() }"),
            |_| panic!("partial commit"),
        )
        .unwrap_err();
    assert_eq!(m.len(), before);
    for name in ["bad", "bad_eq", "bad#step"] {
        assert!(m.lookup(name).is_none());
    }
    assert!(m.registry_delta().is_empty());
    println!("rollback {} reads {:?}", err.message, m.registry_reads());
    m.extend(&parse_file("fn bad(x: Nat) -> Nat decreases x { x }"))
        .unwrap();
}

// Change one structural dimension at a time. Constructor names never enter K1.
fn hash_probe() {
    use heather_k1::{CtorDecl, FieldDecl::Plain, IndBlock, IndDecl, LevelExpr as L};
    use heather_k1_derive::target_type_hash;
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let base = IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            sort: L::zero(),
            indices: vec![],
            ctors: vec![ctor(vec![]), ctor(vec![Plain(Nat.expr())])],
        }],
    };
    let mut order = base.clone();
    order.members[0].ctors.reverse();
    let mut level = base.clone();
    level.members[0].sort = L::constant(1);
    let mut poly = base.clone();
    poly.univ_params = 1;
    let mut param = base.clone();
    param.params.push(Sort(L::zero()).expr());
    let mut hashes = std::collections::BTreeSet::new();
    for b in [base, order, level, poly, param] {
        assert!(hashes.insert(target_type_hash(&b).unwrap()));
    }
    println!("GN distinct shape keys {}", hashes.len());
}
