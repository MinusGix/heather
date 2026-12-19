//! Each row runs in its own process so VmHWM is local to that workload.
use super::{kernel, modules};
use heather_k1::{Env, Node::*, wire};
use heather_syntax_v2::parse_file;
use std::{
    env, fs, io,
    path::Path,
    process,
    time::{Duration, Instant},
};

const SAMPLES: usize = 3;

fn median(mut sample: impl FnMut() -> (Duration, Duration)) -> (Duration, Duration) {
    sample();
    let mut times = [Duration::ZERO; SAMPLES];
    let mut extra = times;
    for i in 0..SAMPLES {
        (times[i], extra[i]) = sample();
    }
    times.sort_unstable();
    extra.sort_unstable();
    (times[SAMPLES / 2], extra[SAMPLES / 2])
}

fn row(name: &str, workload: &str, time: Duration, rate: String, detail: &str) {
    let peak = kernel::memory_kib("VmHWM:")
        .map_or_else(|| "—".into(), |kb| format!("{:.1}", kb as f64 / 1024.));
    println!(
        "| {name} | {workload} | {:.3} | {rate} | {peak} | {detail} |",
        time.as_secs_f64() * 1000.
    );
}

fn rate(n: usize, time: Duration) -> String {
    format!("{:.0} decls/s", n as f64 / time.as_secs_f64())
}

fn replay(name: &str, n: usize) {
    let (count, inputs) = if n == 0 {
        kernel::corpus()
    } else {
        // The parent encodes the chain so its temporary allocations don't
        // set the high-water mark for either kernel.
        let mut bytes = Vec::new();
        io::Read::read_to_end(&mut io::stdin().lock(), &mut bytes).unwrap();
        (n, vec![(bytes, n)])
    };
    replay_inputs(name, n, count, &inputs);
}

fn replay_inputs(name: &str, n: usize, count: usize, inputs: &[(Vec<u8>, usize)]) {
    let (time, _) = median(|| {
        let start = Instant::now();
        for (bytes, expected) in inputs {
            let limits = wire::Limits::default();
            let entries = if name == "k1-arena" {
                k1_arena::replay(bytes, limits).unwrap().0
            } else {
                wire::replay(bytes, limits).unwrap().len()
            };
            assert_eq!(entries, *expected);
        }
        (start.elapsed(), Duration::ZERO)
    });
    let workload = if n == 0 {
        format!("Corpus ({count} decls)")
    } else {
        format!("{n} defs")
    };
    row(name, &workload, time, rate(count, time), "—");
}

fn source(n: usize) -> String {
    (0..n)
        .map(|i| format!("fn f{i}(x: Nat) -> Nat {{ Succ(x) }}\n"))
        .collect()
}

fn syntax(n: usize) {
    let mut sources = vec![];
    let label = if n == 0 {
        for wave in ["wave1", "wave2"] {
            let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../k1-corpus")
                .join(wave);
            let mut paths: Vec<_> = fs::read_dir(dir)
                .unwrap()
                .map(|e| e.unwrap().path())
                .filter(|p| p.extension().is_some_and(|ext| ext == "hthr"))
                .collect();
            paths.sort();
            assert!(!paths.is_empty());
            sources.extend(paths.into_iter().map(|p| fs::read_to_string(p).unwrap()));
        }
        format!("Wave 1+2 ({} files)", sources.len())
    } else {
        sources.push(source(n));
        format!("{n} functions")
    };
    let bytes: usize = sources.iter().map(String::len).sum();
    let (time, _) = median(|| {
        let start = Instant::now();
        for src in &sources {
            let ast = parse_file(src);
            assert!(ast.errors.is_empty(), "{:?}", ast.errors.first());
            assert!(!ast.roots.is_empty());
        }
        (start.elapsed(), Duration::ZERO)
    });
    row(
        "syntax-v2",
        &label,
        time,
        format!("{:.2} MB/s", bytes as f64 / 1e6 / time.as_secs_f64()),
        "—",
    );
}

fn elaborate(name: &str, n: usize) {
    let src: String = (0..n)
        .map(|i| format!("fn f{i} -> Nat {{ 0 }}\n"))
        .collect();
    let ast = parse_file(&src);
    let bad = parse_file("theorem bad: 123 == 456 = Refl();");
    assert!(ast.errors.is_empty() && bad.errors.is_empty());
    macro_rules! measure {
        ($ty:ty, $len:expr) => {{
            let mut module = <$ty>::default();
            let start = Instant::now();
            module.extend_with(&ast, drop).unwrap();
            let elapsed = start.elapsed();
            assert_eq!(($len)(&module), n);
            let start = Instant::now();
            let result = module.extend_with(&bad, |_| panic!("published invalid theorem"));
            let rollback = start.elapsed();
            result.unwrap_err();
            assert_eq!(($len)(&module), n);
            (elapsed, rollback)
        }};
    }
    let (time, rollback) = median(|| {
        if name == "elab-v2" {
            measure!(heather_elab_v2::Module, |m: &heather_elab_v2::Module| m
                .env()
                .len())
        } else {
            measure!(
                heather_elab_v2_arena::Module,
                heather_elab_v2_arena::Module::len
            )
        }
    });
    row(
        name,
        &format!("{n} functions"),
        time,
        rate(n, time),
        &format!("Rollback {} ns", rollback.as_nanos()),
    );
}

const BASE: &str = "fn step(x: Nat) -> Nat { x }
    theorem witness: 1 == 1 = Refl(1);";

fn generate(root: &Path, files: usize) -> io::Result<()> {
    fs::write(root.join("base.hthr"), BASE)?;
    let mut app = String::new();
    for i in 0..files - 2 {
        app.push_str(&format!("import arm{i};\n"));
        fs::write(
            root.join(format!("arm{i}.hthr")),
            format!(
                "import base;
             fn pass{i}(x: Nat) -> Nat {{ step(x) }}
             theorem use{i}: pass{i}(1) == 1 = witness;"
            ),
        )?;
    }
    app.push_str(&format!(
        "fn main -> Nat {{ pass0(pass{}(1)) }}
        theorem result: main == 1 = witness;",
        files - 3
    ));
    fs::write(root.join("app.hthr"), app)
}

fn diamond(phase: &str, files: usize) {
    let mut rebuilt = 0;
    let (time, _) = median(|| {
        let root = env::temp_dir().join(format!("k1-unified-{}", process::id()));
        fs::create_dir(&root).unwrap();
        let _cleanup = super::mathlib::Cache(root.clone());
        generate(&root, files).unwrap();
        let build = || {
            modules::build_file(&root.join("cache"), &root.join("app.hthr"), Some(&root)).unwrap()
        };
        if phase != "cold" {
            assert_eq!(build().checked.len(), files);
        }
        if phase == "opaque edit" {
            fs::write(
                root.join("base.hthr"),
                BASE.replace("Refl(1)", "Refl(step(1))"),
            )
            .unwrap();
        }
        let start = Instant::now();
        let project = build();
        let elapsed = start.elapsed();
        project.verify_project_k1(10_000_000).unwrap();
        rebuilt = project.checked.len();
        match phase {
            "cold" => assert_eq!(rebuilt, files),
            "warm" => assert_eq!(rebuilt, 0),
            "opaque edit" => assert!(rebuilt == 1 && project.checked.contains("base")),
            _ => unreachable!(),
        }
        (elapsed, Duration::ZERO)
    });
    row(
        "k1-modules",
        &format!("{files} files, {phase}"),
        time,
        "—".into(),
        &format!("{rebuilt} rebuilt"),
    );
}

// The weighted bounds from k1-omega's benchmark_100, with de Bruijn
// indices adjusted for the two hypotheses in the goal.
fn omega(n: usize) {
    let (solve, check) = median(|| {
        let mut env = Env::default();
        let laws = heather_k1_omega::NatArithLemmas::install(&mut env).unwrap();
        let op = |id, x, y| Const(id, vec![]).expr().apps([x, y]);
        let lit = |i| NatLit(i).expr();
        let var = |i| Var(i).expr();
        let mut solve = Duration::ZERO;
        let mut check = Duration::ZERO;
        for i in 0..n as u64 {
            let (k, a, b) = (i % 4 + 1, i / 4 % 5, i / 20);
            let ctx = [
                Nat.expr(),
                Nat.expr(),
                op(laws.le, lit(a), var(0)),
                op(laws.le, lit(b), var(2)),
            ];
            let rhs = op(laws.add, op(laws.mul, lit(k), var(2)), var(3));
            let goal = op(laws.le, lit(k * a + b), rhs);
            let start = Instant::now();
            let decl = laws.prove(&ctx, &goal, 5_000_000).unwrap();
            solve += start.elapsed();
            let start = Instant::now();
            env.add(&decl, 5_000_000).unwrap();
            check += start.elapsed();
        }
        (solve, check)
    });
    row(
        "k1-omega",
        &format!("{n} solve + emit"),
        solve,
        "—".into(),
        &format!("Kernel check {:.3} ms", check.as_secs_f64() * 1000.),
    );
}

const CASES: &[(&str, usize)] = &[
    ("k1", 10000),
    ("k1-arena", 10000),
    ("k1", 100000),
    ("k1-arena", 100000),
    ("k1", 0),
    ("k1-arena", 0),
    ("syntax-v2", 10000),
    ("syntax-v2", 0),
    ("elab-v2", 10000),
    ("elab-v2-arena", 10000),
    ("elab-v2", 100000),
    ("elab-v2-arena", 100000),
    ("cold", 100),
    ("warm", 100),
    ("opaque edit", 100),
    ("k1-omega", 100),
];

fn measure(name: &str, n: usize) {
    match name {
        "k1" | "k1-arena" => replay(name, n),
        "syntax-v2" => syntax(n),
        "elab-v2" | "elab-v2-arena" => elaborate(name, n),
        "k1-omega" => omega(n),
        _ => diamond(name, n),
    }
}

pub(super) fn run() {
    const WORKER: &str = "K1_BENCH_UNIFIED_ROW";
    if let Ok(index) = env::var(WORKER) {
        let (name, n) = CASES[index.parse::<usize>().unwrap()];
        return measure(name, n);
    }
    let cpu = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let model = cpu
        .lines()
        .find_map(|line| {
            line.strip_prefix("model name")?
                .split_once(':')
                .map(|(_, s)| s.trim())
        })
        .unwrap_or(env::consts::ARCH);
    let rustc = process::Command::new("rustc")
        .arg("-V")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map_or_else(
            || "rustc unavailable".into(),
            |o| String::from_utf8_lossy(&o.stdout).trim().to_owned(),
        );
    println!("**K1 unified** · {model} · {rustc} · 1 warmup, median of {SAMPLES}\n");
    println!(
        "| Component | Workload | Time (ms) | Throughput | Peak RSS (MiB) | Additional measurement |"
    );
    println!("|---|---|---:|---:|---:|---|");
    for (i, &(name, n)) in CASES.iter().enumerate() {
        let mut child = process::Command::new(env::current_exe().unwrap())
            .arg("--unified")
            .env(WORKER, i.to_string())
            .stdin(process::Stdio::piped())
            .spawn()
            .unwrap();
        if matches!(name, "k1" | "k1-arena") && n > 0 {
            let bytes = wire::encode(&kernel::definitions(n)).unwrap();
            io::Write::write_all(&mut child.stdin.take().unwrap(), &bytes).unwrap();
        }
        let status = child.wait().unwrap();
        assert!(status.success(), "failed {:?}: {status}", CASES[i]);
    }
}

#[test]
fn smoke() {
    for name in [
        "syntax-v2",
        "elab-v2",
        "elab-v2-arena",
        "cold",
        "warm",
        "opaque edit",
    ] {
        measure(name, 4);
    }
    let inputs = [(wire::encode(&kernel::definitions(4)).unwrap(), 4)];
    for name in ["k1", "k1-arena"] {
        replay_inputs(name, 4, 4, &inputs);
    }
    syntax(0);
    omega(1);
}
