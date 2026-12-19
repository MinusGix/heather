use super::support::FUEL;
use heather_k1::{Env, Expr, Node};
use heather_k1_codegen::{Program, Value};
use std::{fs, hint::black_box, path::Path, process::Command, time::Instant};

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

pub fn median(mut samples: [f64; 5]) -> f64 {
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

pub fn runtime(
    dir: &Path,
    env: &Env,
    e: &Expr,
    p: &Program,
    src: &str,
    expected: u64,
) -> (u64, u64, f64, f64, f64) {
    fs::write(dir.join("runtime.h"), include_str!("../../src/runtime.h")).unwrap();
    fs::write(dir.join("driver.c"), DRIVER).unwrap();
    let k = micros(expected, || kernel(env, e));
    let ir = micros(expected, || match p.run(FUEL).unwrap() {
        Value::Nat(n) => n,
        _ => panic!("expected Nat"),
    });
    fs::write(dir.join("program.c"), src).unwrap();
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
    (text, bytes, k, ir, c)
}
