//! Each size gets its own process (VmHWM cannot be reset portably).
mod cases;
mod live;
mod replay;
use super::{kernel, mathlib::Cache};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

#[derive(Default, Debug, Clone, Copy)]
struct Point {
    n: usize,
    ns: u64,
    kib: usize,
    decls: usize,
    bytes: usize,
    registry: usize,
    fuel: u64,
    checked: usize,
    limit: usize,
    snapshot_nodes: usize,
}
fn timed<T>(f: impl FnOnce() -> T) -> (u64, T) {
    let start = Instant::now();
    let answer = std::hint::black_box(f());
    (start.elapsed().as_nanos().max(1) as u64, answer)
}
fn median(mut f: impl FnMut() -> Point) -> Point {
    // Discard first touch. Setup can be repeated outside the timer.
    let warmup = f();
    let count = if warmup.ns >= 50_000_000 { 3 } else { 5 };
    let mut samples: Vec<_> = (0..count).map(|_| f()).collect();
    samples.sort_by_key(|p| p.ns);
    samples[count / 2]
}
fn scratch() -> Cache {
    let dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(".scale-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    Cache(dir)
}
fn worker(name: &str, n: usize, dir: &Path) {
    let mut p = if let Some(f) = name.strip_prefix("prepare.") {
        Point {
            n: replay::prepare(f, n, dir),
            ..Point::default()
        }
    } else if name.starts_with("live.") {
        live::run(name, n)
    } else if name.contains('/') {
        replay::run(name, n, dir)
    } else if name.starts_with("project.") {
        cases::project(name, n)
    } else {
        cases::source(name, n)
    };
    p.kib = kernel::memory_kib("VmHWM:").expect("Linux /proc/self/status required");
    println!(
        "{} {} {} {} {} {} {} {} {} {}",
        if p.n == 0 { n } else { p.n },
        p.ns,
        p.kib,
        p.decls,
        p.bytes,
        p.registry,
        p.fuel,
        p.checked,
        p.limit,
        p.snapshot_nodes
    );
}
fn child(name: &str, n: usize, dir: &Path) -> Point {
    let out = Command::new(std::env::current_exe().unwrap())
        .arg("--scale-point")
        .arg(name)
        .arg(n.to_string())
        .arg(dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{name} N={n}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let s = String::from_utf8(out.stdout).unwrap();
    let mut v = s.split_whitespace();
    let mut next = || v.next().unwrap().parse::<usize>().unwrap();
    Point {
        n: next(),
        ns: next() as u64,
        kib: next(),
        decls: next(),
        bytes: next(),
        registry: next(),
        fuel: next() as u64,
        checked: next(),
        limit: next(),
        snapshot_nodes: next(),
    }
}
// Ordinary least squares in log space, including non-geometric depth grids.
fn slope(points: &[Point], y: impl Fn(&Point) -> usize) -> f64 {
    let avg = points.iter().map(|p| (p.n as f64).ln()).sum::<f64>() / points.len() as f64;
    let (mut num, mut den) = (0., 0.);
    for p in points {
        let dx = (p.n as f64).ln() - avg;
        num += dx * (y(p).max(1) as f64).ln();
        den += dx * dx;
    }
    num / den
}
fn report(name: &str, ps: [Point; 4], json: bool) {
    let p = slope(&ps, |x| x.ns as usize);
    let limited = ps.iter().any(|x| x.limit != 0);
    let rss = slope(&ps, |x| x.kib);
    let disk = slope(&ps, |x| x.bytes + x.registry);
    let mut flags = vec![];
    if limited {
        flags.push("LIMIT")
    } else if p > 1.25 {
        flags.push("TIME")
    }
    if rss > 1.25
        || ps.iter().any(|x| x.kib >= 1_048_576)
        || ps.windows(2).any(|w| w[1].kib > 3 * w[0].kib)
    {
        flags.push("RSS")
    }
    if disk > 1.25 {
        flags.push("BYTES")
    }
    let flag = flags.join("+");
    if json {
        let p = if limited {
            "null".to_owned()
        } else {
            p.to_string()
        };
        print!(
            r#"{{"case":"{name}","p":{p},"rss_p":{rss},"bytes_p":{disk},"flags":"{flag}","points":["#
        );
        for (i, x) in ps.iter().enumerate() {
            if i > 0 {
                print!(",")
            }
            print!(
                r#"{{"n":{},"ns":{},"peak_kib":{},"decls":{},"bytes":{},"registry_bytes":{},"fuel":{},"checked_modules":{},"limit":{},"snapshot_nodes":{}"#,
                x.n,
                x.ns,
                x.kib,
                x.decls,
                x.bytes,
                x.registry,
                x.fuel,
                x.checked,
                x.limit,
                x.snapshot_nodes
            );
            if x.decls > 0 {
                let d = x.decls as f64;
                print!(
                    r#","ns_per_decl":{},"bytes_per_decl":{},"rss_bytes_per_decl":{},"fuel_per_decl":{}"#,
                    x.ns as f64 / d,
                    (x.bytes + x.registry) as f64 / d,
                    (x.kib * 1024) as f64 / d,
                    x.fuel as f64 / d
                );
            }
            print!("}}");
        }
        print!("]}}");
    } else {
        print!("{name:<23}");
        for x in ps {
            let mark = if x.limit == 0 { " " } else { "!" };
            print!(" {mark}{:>5}:{:9.3}/{:6}", x.n, x.ns as f64 / 1e6, x.kib);
        }
        let p = if limited {
            "   --".to_owned()
        } else {
            format!("{p:5.2}")
        };
        println!(" {p} {rss:5.2} {disk:5.2} {flag}");
    }
}
pub(super) fn dispatch() -> bool {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--scale-point") {
        let name = args[1].clone();
        let n = args[2].parse().unwrap();
        let path = PathBuf::from(&args[3]);
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || worker(&name, n, &path))
            .unwrap()
            .join()
            .unwrap();
        return true;
    }
    let has = |s: &str| args.iter().any(|a| a == s);
    let full = has("--scale-full");
    if !full && !has("--scale-suite") {
        return false;
    }
    assert!(
        args.iter()
            .all(|s| matches!(s.as_str(), "--scale-suite" | "--scale-full" | "--json")),
        "unknown scale flag"
    );
    let json = has("--json");
    let dir = scratch();
    if json {
        print!("[")
    } else {
        println!(
            "{:<23} {:^92}     p   RSS bytes flags",
            "case", "N : median ms / peak KiB"
        )
    }
    let mut curves = vec![];
    let mut curve = |name: &str, sizes: [usize; 4]| {
        let ps = sizes.map(|n| child(name, n, &dir.0));
        curves.push((name.to_owned(), ps));
    };
    for &(name, base) in cases::CASES {
        let b = if full
            && (name.starts_with("project.")
                || name.starts_with("search.")
                || name == "live.prefix")
        {
            base * 2
        } else {
            base
        };
        curve(
            name,
            if base == 0 {
                [4, 8, 12, 16]
            } else {
                [b, 2 * b, 4 * b, 8 * b]
            },
        );
    }
    for family in ["dag", "literal", "c0", "num", "data", "core", "tactic"] {
        let requested = match family {
            "dag" | "literal" => {
                if full {
                    32768
                } else {
                    4096
                }
            }
            _ => 1,
        };
        let count = child(&format!("prepare.{family}"), requested, &dir.0).n;
        let b = count / 8;
        for op in ["encode", "k1", "arena", "retain", "store"] {
            if op == "store" && !matches!(family, "dag" | "literal") {
                continue;
            }
            let sizes = [b, 2 * b, 4 * b, count];
            curve(&format!("{family}/{op}"), sizes);
        }
    }
    // Calibrate in isolated processes after all wall measurements, largest jobs first.
    if !json {
        eprintln!("Timing complete. Measuring replay fuel budgets…");
    }
    let mut jobs = vec![];
    for (name, ps) in &mut curves {
        if matches!(name.split_once('/'), Some((_, "k1" | "arena" | "retain"))) {
            for p in ps {
                jobs.push((name.as_str(), p));
            }
        }
    }
    jobs.sort_by_key(|(_, p)| p.ns);
    let jobs = std::sync::Mutex::new(jobs);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                loop {
                    let Some((name, p)) = jobs.lock().unwrap().pop() else {
                        break;
                    };
                    p.fuel = child(&format!("fuel.{name}"), p.n, &dir.0).fuel;
                }
            });
        }
    });
    for (i, (name, ps)) in curves.iter().enumerate() {
        if json && i > 0 {
            println!(",")
        }
        report(name, *ps, json);
    }
    if json {
        println!("]")
    } else {
        println!("! = checker limit. RSS and bytes columns show exponents. Largest points follow.");
        println!(
            "{:<23} {:>7} {:>10} {:>11} {:>11} {:>12} {:>12} {:>10} {:>8}",
            "case",
            "decls",
            "ns/decl",
            "fuel/decl",
            "B/decl",
            "RSS B/decl",
            "wire/seg B",
            "k1r B",
            "checked"
        );
        for (name, ps) in curves {
            let x = ps[3];
            if x.decls == 0 {
                continue;
            }
            let d = x.decls as f64;
            println!(
                "{name:<23} {:7} {:10.1} {:11.2} {:11.2} {:12.1} {:12} {:10} {:8}",
                x.decls,
                x.ns as f64 / d,
                x.fuel as f64 / d,
                (x.bytes + x.registry) as f64 / d,
                x.kib as f64 * 1024. / d,
                x.bytes,
                x.registry,
                x.checked
            );
        }
    }
    true
}
#[test]
fn exponents() {
    for power in [0, 1, 2, 3] {
        let ps = [4usize, 8, 12, 16].map(|n| Point {
            n,
            bytes: n.pow(power),
            ..Point::default()
        });
        assert!((slope(&ps, |p| p.bytes) - power as f64).abs() < 1e-10);
    }
}
