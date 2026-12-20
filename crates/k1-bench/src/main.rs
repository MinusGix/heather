#![forbid(unsafe_code)]
//! Run with cargo run --release -p heather-k1-bench -- --full [--json].
//! Quick adds a 10k project. Mathlib runs both project sizes in isolation.
//! Use a quiet machine and compare like profiles. RSS is process-wide.
mod eval;
mod frontend;
mod kernel;
mod mathlib;
mod scale;
mod unified;

#[rustfmt::skip]
#[allow(dead_code)]
#[path = "../../k1-modules/src/lib.rs"]
mod modules;

use std::hint::black_box;
use std::time::{Duration, Instant};

#[derive(Default)]
struct Row {
    name: &'static str,
    size: usize,
    us: f64,
    bytes: usize,
    decls: usize,
    nodes: usize,
    rss_kib: Option<usize>,
    peak_kib: Option<usize>,
}

impl Row {
    fn rates(&self) -> [f64; 3] {
        [
            self.bytes as f64 / self.us,
            self.decls as f64 * 1e6 / self.us,
            self.nodes as f64 * 1e6 / self.us,
        ]
    }
}

struct Suite {
    samples: usize,
    million: bool,
    rows: Vec<Row>,
}

impl Suite {
    // Calibrate once, then use the median batch mean. Black-box results
    // before dropping them. The smoke run executes each closure just once.
    fn bench<T>(&mut self, name: &'static str, size: usize, mut op: impl FnMut() -> T) -> &mut Row {
        let mut times = Vec::new();
        let mut reps = 1;
        if self.samples > 1 {
            loop {
                let start = Instant::now();
                for _ in 0..reps {
                    black_box(op());
                }
                if start.elapsed() >= Duration::from_millis(3) {
                    break;
                }
                reps *= 2;
            }
        }
        for _ in 0..self.samples {
            let start = Instant::now();
            for _ in 0..reps {
                black_box(op());
            }
            times.push(start.elapsed());
        }
        times.sort_unstable();
        let us = times[self.samples / 2].as_secs_f64() * 1e6 / reps as f64;
        self.rows.push(Row {
            name,
            size,
            us,
            ..Row::default()
        });
        self.rows.last_mut().unwrap()
    }

    fn run(samples: usize, million: bool) -> Vec<Row> {
        let mut suite = Self {
            samples,
            million,
            rows: vec![],
        };
        frontend::run(&mut suite);
        kernel::run(&mut suite);
        suite.rows
    }
}

fn report(rows: &[Row], json: bool) {
    if json {
        println!("[");
    } else {
        println!(
            "{:<22} {:>8} {:>12} {:>9} {:>11} {:>12} {:>10} {:>9} {:>9}",
            "case", "size", "us/op", "MB/s", "decls/s", "nodes/s", "ms/1k", "RSS MiB", "Peak MiB"
        );
    }
    for (i, row) in rows.iter().enumerate() {
        let Row {
            name,
            size,
            us,
            rss_kib,
            ..
        } = *row;
        let [mb, decls, nodes] = row.rates();
        let batch = (name == "append").then_some(us / 1000.);
        if json {
            // Case names are fixed ASCII identifiers.
            let rss = rss_kib.map_or("null".into(), |v| v.to_string());
            let ms = batch.map_or("null".into(), |v| v.to_string());
            let peak = row.peak_kib.map_or("null".into(), |v| v.to_string());
            let sep = if i + 1 == rows.len() { "" } else { "," };
            println!(
                r#"  {{"case":"{name}","size":{size},"us_per_op":{us},"mb_s":{mb},"decls_s":{decls},"nodes_s":{nodes},"ms_per_1k":{ms},"rss_kib":{rss},"peak_kib":{peak}}}{sep}"#
            );
        } else {
            let rate = |x: f64| {
                if x > 0. {
                    format!("{x:.0}")
                } else {
                    String::new()
                }
            };
            let ms = batch.map_or(String::new(), |v| format!("{v:.3}"));
            let rss = rss_kib.map_or(String::new(), |v| format!("{:.1}", v as f64 / 1024.));
            let peak = row
                .peak_kib
                .map_or(String::new(), |v| format!("{:.1}", v as f64 / 1024.));
            println!(
                "{name:<22} {size:>8} {us:>12.3} {:>9} {:>11} {:>12} {ms:>10} {rss:>9} {peak:>9}",
                rate(mb),
                rate(decls),
                rate(nodes)
            );
        }
    }
    if json {
        println!("]");
    }
}

fn main() {
    if scale::dispatch() {
        return;
    }
    if std::env::args().skip(1).eq(["--eval"]) {
        return eval::run();
    }
    if std::env::args().skip(1).eq(["--scale-audit"]) {
        let status = std::process::Command::new("bash")
            .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/scale-audit.sh"))
            .status()
            .expect("launch scale audit");
        std::process::exit(status.code().unwrap_or(1));
    }
    let mut mode = None;
    let mut json = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--quick" | "--full" | "--million" | "--mathlib" | "--unified" if mode.is_none() => {
                mode = Some(arg)
            }
            "--json" => json = true,
            _ => {
                eprintln!("usage: heather-k1-bench [--quick|--full|--million|--mathlib] [--json] or --unified or --scale-audit or --scale-suite [--scale-full] [--json]");
                std::process::exit(if arg == "--help" { 0 } else { 2 });
            }
        }
    }
    if mode.as_deref() == Some("--unified") {
        if json {
            eprintln!("--unified produces Markdown only");
            std::process::exit(2);
        }
        return unified::run();
    }
    let million = mode.as_deref() == Some("--million");
    let samples = if matches!(mode.as_deref(), None | Some("--quick")) {
        3
    } else {
        11
    };
    let large = mode.as_deref() == Some("--mathlib");
    let mut rows = if large {
        vec![]
    } else {
        Suite::run(samples, million)
    };
    if large || samples == 3 {
        mathlib::run(&mut rows, 10_000, 256);
        if large {
            mathlib::run(&mut rows, 100_000, 2560);
        }
    }
    report(&rows, json);
}

#[test]
fn smoke() {
    let rows = Suite::run(1, false);
    assert_eq!(rows.len(), 34);
    assert_eq!(rows.last().unwrap().size, 100_000);
    assert!(rows.iter().all(|r| r.us.is_finite() && r.us > 0.));
}
