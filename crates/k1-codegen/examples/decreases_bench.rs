#![forbid(unsafe_code)]
//! Linux/GCC benchmark. See README.md for the measurement protocol.
use heather_elab_v2_arena::Module;
use heather_k1::Node::{Const, NatLit};
use heather_k1_codegen::erase_decls;
use heather_syntax_v2::parse_file;
use std::{fs, path::Path, process::Command};

const SOURCE: &str = "
    fn halve(n: Nat) -> Nat decreases n {
        match n { 0 => 0, 1 => 0, Succ(Succ(k)) => Succ(halve(k)) }
    }
    fn countdown(n: Nat) -> Nat decreases n {
        match n { Zero => 0, Succ(k) => countdown(k) }
    }
";

const DRIVER: &str = r#"
#define _POSIX_C_SOURCE 200809L
#include "runtime.h"
#include <stdio.h>
#include <time.h>
#include <stdlib.h>
#ifdef STOCK
Value k1_run(Arena *);
#else
uint64_t reference(uint64_t);
#endif

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(void) {
    for (int batch = 0; batch <= 5; ++batch) {
        uint64_t start = now();
        for (int i = 0; i < CALLS; ++i) {
#ifdef STOCK
            Slot slot;
            Arena a = {&slot, 1, OK};
            Value v = k1_run(&a);
            if (a.fault || v.kind != NAT || v.number != EXPECTED) abort();
#else
            if (reference(INPUT) != EXPECTED) abort();
#endif
        }
        uint64_t elapsed = now() - start;
        if (batch) printf("%llu ", (unsigned long long)elapsed);
    }
    FILE *status = fopen("/proc/self/status", "r");
    char line[256];
    unsigned long rss;
    if (!status) return 1;
    while (fgets(line, sizeof line, status)) {
        if (sscanf(line, "VmHWM: %lu", &rss) == 1) {
            printf("%lu\n", rss);
            return 0;
        }
    }
    return 2;
}
"#;

fn run(dir: &Path, cmd: &str, args: &[&str]) -> String {
    let out = Command::new(cmd)
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{cmd} {args:?}: {} {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn measure(dir: &Path, code: &str, stock: bool, n: u64, expected: u64) -> String {
    fs::write(dir.join("function.c"), code).unwrap();
    run(dir, "gcc", &["-std=c99", "-O2", "-c", "function.c"]);
    let size = run(dir, "size", &["-A", "function.o"]);
    let bytes = size
        .lines()
        .map(str::split_whitespace)
        .find(|fields| fields.clone().next() == Some(".text"))
        .unwrap()
        .nth(1)
        .unwrap();
    // GCC eliminates both reference loops and the stock countdown.
    // Keep those batches long enough to resolve sub-10 ns calls.
    let calls = if stock && expected != 0 {
        (100_000_000 / n).max(2_000)
    } else {
        2_000_000
    };
    run(
        dir,
        "gcc",
        &[
            "-std=c99",
            "-O2",
            if stock { "-DSTOCK" } else { "-USTOCK" },
            &format!("-DCALLS={calls}"),
            &format!("-DINPUT={n}"),
            &format!("-DEXPECTED={expected}"),
            "driver.c",
            "function.o",
            "-o",
            "bench",
        ],
    );
    let output = run(dir, "prlimit", &["--stack=65536", "--", "./bench"]);
    let mut samples: Vec<u64> = output
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    let rss = samples.pop().unwrap();
    assert_eq!(samples.len(), 5);
    samples.sort_unstable();
    format!("{:.2} | {bytes} | {rss}", samples[2] as f64 / calls as f64)
}

fn main() {
    let dir = std::env::temp_dir().join(format!("k1-decreases-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("runtime.h"), include_str!("../src/runtime.h")).unwrap();
    fs::write(dir.join("driver.c"), DRIVER).unwrap();
    let mut module = Module::default();
    let mut batch = vec![];
    module
        .extend_with(&parse_file(SOURCE), |d| batch.push(d))
        .unwrap();
    let decls = module.reference_batch(0, &batch).unwrap();
    println!("| Function | n | Stock ns | B | KiB | Hand ns | B | KiB |");
    println!("|---|---:|---:|---:|---:|---:|---:|---:|");
    for (name, body) in [
        (
            "halve",
            "uint64_t k = 0; while (n >= 2) { n -= 2; ++k; } return k;",
        ),
        ("countdown", "while (n) --n; return n;"),
    ] {
        let hand = format!("#include <stdint.h>\nuint64_t reference(uint64_t n) {{ {body} }}");
        let id = module.lookup(name).unwrap();
        for n in [100, 1_000, 10_000, 100_000] {
            let root = Const(id, vec![]).expr().app(NatLit(n).expr());
            let stock = erase_decls(&decls, &root).unwrap().c99();
            let expected = if name == "halve" { n / 2 } else { 0 };
            let a = measure(&dir, &stock, true, n, expected);
            let b = measure(&dir, &hand, false, n, expected);
            println!("| {name} | {n} | {a} | {b} |");
        }
    }
    fs::remove_dir_all(dir).unwrap();
}
