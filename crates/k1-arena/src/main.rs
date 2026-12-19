#![forbid(unsafe_code)]
mod bench;
use k1::{Decl, Expr, Node as K, wire};
use k1_arena::{Arena, Node, Tag};
use std::{env, hint::black_box, process::Command, time::Instant};

fn rss() -> Option<u64> {
    std::fs::read_to_string("/proc/self/status")
        .ok()?
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))?
        .split_whitespace()
        .next()?
        .parse()
        .ok()
}
fn chain<T>(build: impl FnOnce() -> T) {
    let start = Instant::now();
    let x = black_box(build());
    let build = start.elapsed();
    let mem = rss();
    let start = Instant::now();
    drop(x);
    println!(
        "build {:?}, drop {:?}, RSS KiB {:?}",
        build,
        start.elapsed(),
        mem
    );
}
fn measure(reps: u32, mut f: impl FnMut() -> usize) {
    let start = Instant::now();
    let mut size = 0;
    for _ in 0..reps {
        size = black_box(f());
    }
    print!("{:?}/op", start.elapsed() / reps);
    if size > 0 {
        print!(", {size} bytes");
    }
    println!();
}
fn diamond() -> Expr {
    let mut e = K::Zero.expr();
    for _ in 0..16 {
        e = K::App(e.clone(), e).expr();
    }
    e
}
fn compare(mode: &str) {
    let (a, b) = (diamond(), diamond());
    let mut layer: Vec<_> = (0..32768).map(|i| K::NatLit(i).expr()).collect();
    while layer.len() > 1 {
        layer = layer
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| K::App(p[0].clone(), p[1].clone()).expr())
            .collect();
    }
    let tree = layer.pop().unwrap();
    print!("{mode} diamond equality ");
    if mode == "arc" {
        measure(100, || {
            assert!(black_box(&a) == black_box(&b));
            0
        });
        let ds = [Decl::Axiom {
            univ_params: 0,
            ty: tree,
        }];
        print!("{mode} wire ");
        measure(10, || {
            let bytes = wire::encode(&ds).unwrap();
            black_box(wire::decode(&bytes).unwrap());
            bytes.len()
        });
    } else {
        let mut db = Arena::new(mode == "intern");
        let (x, y) = (db.import(&a).unwrap(), db.import(&b).unwrap());
        measure(100_000, || {
            assert!(db.equal(black_box(x), black_box(y)));
            0
        });
        let mut db = Arena::new(mode == "intern");
        let root = db.import(&tree).unwrap();
        print!("{mode} wire ");
        measure(10, || {
            let bytes = db.encode(root).unwrap();
            black_box(Arena::decode(&bytes).unwrap());
            bytes.len()
        });
    }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    if args.get(1).is_some_and(|s| s == "--bench") {
        println!(
            "K1 Node {} + 16 metadata + two Arc counts, Expr handle {}, flat Node {} + 8 hash",
            size_of::<K>(),
            size_of::<Expr>(),
            size_of::<Node>()
        );
        bench::replay("linked-100000");
        bench::replay("nominal-10000");
        for case in bench::CASES {
            bench::replay(case);
            for mode in ["k1", "arena"] {
                assert!(
                    Command::new(env::current_exe().unwrap())
                        .args([mode, case])
                        .status()
                        .unwrap()
                        .success()
                );
            }
        }
        for mode in ["arc", "flat", "intern"] {
            for case in ["100000", "1000000", "compare"] {
                assert!(
                    Command::new(env::current_exe().unwrap())
                        .args([mode, case])
                        .status()
                        .unwrap()
                        .success()
                );
            }
        }
    } else if let [_, mode, case] = args.as_slice() {
        if mode == "sample" {
            return bench::sample(case == "intern");
        }
        if mode == "replay" && matches!(case.as_str(), "linked-100000" | "nominal-10000") {
            return bench::replay(case);
        }
        if bench::CASES.contains(&case.as_str()) {
            if mode == "replay" {
                return bench::replay(case);
            }
            return bench::run(mode, case);
        }
        if case == "compare" {
            return compare(mode);
        }
        let count: usize = case.parse().unwrap();
        print!("{mode} {count} ");
        if mode == "arc" {
            chain(|| (1..count).fold(K::Zero.expr(), |e, _| K::Succ(e).expr()));
        } else {
            chain(|| {
                let mut db = Arena::new(mode == "intern");
                let mut id = db.make(Tag::Zero, &[]).unwrap();
                for _ in 1..count {
                    id = db.make(Tag::Succ, &[id]).unwrap();
                }
                (db, id)
            });
        }
    } else {
        eprintln!("use --bench");
    }
}
