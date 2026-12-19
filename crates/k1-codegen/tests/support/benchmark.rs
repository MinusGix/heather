//! cargo test --release -p heather-k1-codegen --test wave2_codegen -- --ignored --nocapture
use super::{CASES, Case, load, root, support::FUEL, transparent};
use heather_k1::{Env, Expr, Node};
use heather_k1_codegen::{Value, erase};
use std::{fs, hint::black_box, path::Path, process::Command, time::Instant};

const LOOKUP: Case = Case {
    name: "certified_lookup",
    calls: "fn valid(k: Unit, v: Nat) -> Sort { v == v }
            fn equal(x, y: Unit) -> Or::<x == y, x == y → Empty> { Inl(Refl(x)) }
            fn row -> CertifiedEntry<Unit, Nat>(valid) { MkCertifiedEntry(Triv, 5, Refl(5)) }
            fn hit -> Option<Nat> { lookup(valid, equal, Triv, Cons(row, Cons(row, Nil))) }
            fn answer -> Nat { lookup_option_payload(9, hit) }",
    expected: "5",
};

// Force the whole Nat on each call, without formatting or timing elaboration.
fn kernel(env: &Env, root: &Expr) -> u64 {
    let mut e = root.clone();
    let mut n = 0;
    loop {
        match &*env.whnf(0, &e, FUEL).unwrap() {
            Node::Zero => return n,
            Node::NatLit(i) => return n + i,
            Node::Succ(pred) => {
                n += 1;
                e = pred.clone();
            }
            _ => panic!("expected Nat"),
        }
    }
}

fn median(mut samples: [f64; 5]) -> f64 {
    samples.sort_by(f64::total_cmp);
    samples[2]
}

fn micros(expected: u64, mut run: impl FnMut() -> u64) -> f64 {
    assert_eq!(run(), expected);
    median(std::array::from_fn(|_| {
        let start = Instant::now();
        for _ in 0..1000 {
            assert_eq!(black_box(run()), expected);
        }
        start.elapsed().as_secs_f64() * 1000.0
    }))
}

// Separate translation units, no LTO. Time only the loop, with a fresh arena
// and a checked Nat result on every iteration.
const DRIVER: &str = r#"
#define _POSIX_C_SOURCE 200809L
#include "runtime.h"
#include <stdio.h>
#include <time.h>
Value k1_run(Arena *);
int main(void) {
    static Slot slots[8192];
    const int runs = 100000;
    for (int i = 0; i < 5; ++i) {
        struct timespec start, end;
        if (clock_gettime(CLOCK_MONOTONIC, &start)) return 2;
        for (int j = 0; j < runs; ++j) {
            Arena a = {slots, 8192, OK};
            Value v = k1_run(&a);
            if (a.fault || v.kind != NAT || v.number != EXPECTED) return 1;
        }
        if (clock_gettime(CLOCK_MONOTONIC, &end)) return 2;
        printf("%.9f\n", ((end.tv_sec - start.tv_sec) * 1e6 +
                          (end.tv_nsec - start.tv_nsec) / 1e3) / runs);
    }
    return 0;
}
"#;

fn command(dir: &Path, name: &str, args: &[&str]) -> String {
    let out = Command::new(name)
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn measure(case: &Case, dir: &Path) {
    let compile = || {
        let start = Instant::now();
        let (m, decls) = load(case);
        let e = root(&m, "answer");
        let replay = (case.name == "parser_combinators").then(|| transparent(decls, &m));
        let p = erase(replay.as_ref().unwrap_or(m.env()), &e).unwrap();
        let src = p.c99();
        (start.elapsed().as_secs_f64() * 1000.0, m, e, p, src)
    };
    let (ms, m, e, p, src) = compile();
    let times = std::array::from_fn(|i| if i == 0 { ms } else { compile().0 });
    let expected = case.expected.parse().unwrap();
    let k = micros(expected, || kernel(m.env(), &e));
    let ir = micros(expected, || match p.run(FUEL).unwrap() {
        Value::Nat(n) => n,
        _ => panic!("expected Nat"),
    });
    fs::write(dir.join("program.c"), &src).unwrap();
    command(
        dir,
        "gcc",
        &[
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-ffreestanding",
            "-fno-builtin",
            "-c",
            "program.c",
        ],
    );
    let bytes = fs::metadata(dir.join("program.o")).unwrap().len();
    let size = command(dir, "size", &["-A", "program.o"]);
    let text: u64 = size
        .lines()
        .filter_map(|line| {
            let mut cols = line.split_whitespace();
            cols.next()?
                .starts_with(".text")
                .then(|| cols.next().unwrap().parse::<u64>().unwrap())
        })
        .sum();
    assert!(text > 0);
    command(
        dir,
        "gcc",
        &[
            "-std=c99",
            "-O2",
            "driver.c",
            "program.o",
            &format!("-DEXPECTED={expected}"),
            "-o",
            "bench",
        ],
    );
    let samples: Vec<f64> = command(dir, "./bench", &[])
        .lines()
        .map(|s| s.parse().unwrap())
        .collect();
    let c = median(samples.try_into().unwrap());
    println!(
        "{} {:.3} {} {text} {bytes} {k:.6} {ir:.6} {c:.6} {:.2} {:.2} {:.2}",
        case.name,
        median(times),
        src.len(),
        k / ir,
        k / c,
        ir / c
    );
}

#[test]
#[ignore = "release timing requires gcc and GNU size"]
fn release() {
    if cfg!(debug_assertions) {
        panic!("use --release");
    }
    let dir = std::env::temp_dir().join(format!("k1-wave2-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("runtime.h"), include_str!("../../src/runtime.h")).unwrap();
    fs::write(dir.join("driver.c"), DRIVER).unwrap();
    println!("module compile_ms C_bytes text_bytes object_bytes k1_us IR_us C_us k1/IR k1/C IR/C");
    measure(&LOOKUP, &dir);
    for name in ["list", "tree", "parser_combinators", "nat"] {
        measure(CASES.iter().find(|c| c.name == name).unwrap(), &dir);
    }
    fs::remove_dir_all(dir).unwrap();
}
