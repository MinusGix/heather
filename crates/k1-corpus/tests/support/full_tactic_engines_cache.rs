#![forbid(unsafe_code)]

use heather_k1::{Kind, wire};
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

const EDITS: &[(&str, &str, &str)] = &[
    (
        "cutsat_cert",
        "== false = Refl()",
        "== false = sym(false, false, Refl())",
    ),
    (
        "simp_laws",
        "== [t] = Refl()",
        "== [t] = sym([t], [t], Refl())",
    ),
    (
        "simp",
        "== seen = Refl()",
        "== seen = sym(seen, seen, Refl())",
    ),
    (
        "cutsat_diag",
        "== true = Refl()",
        "== true = sym(true, true, Refl())",
    ),
    (
        "ring",
        "== PTerm(OfNat(1), basis(i), PZero) = Refl()",
        "== PTerm(OfNat(1), basis(i), PZero) = sym(norm(RAtom(i)), norm(RAtom(i)), Refl())",
    ),
    (
        "cutsat_solver",
        "== None = Refl()",
        "== None = sym(find_const_clash(Nil), find_const_clash(Nil), Refl())",
    ),
    ("hgrind_core", "== x = Refl()", "== x = sym(x, x, Refl())"),
];

fn edit(dir: &Path, (name, before, after): (&str, &str, &str)) {
    let path = dir.join(format!("{name}.hthr"));
    let src = fs::read_to_string(&path).unwrap();
    assert_eq!(src.matches(before).count(), 1, "{name}");
    fs::write(path, src.replace(before, after)).unwrap();
}

fn build(dir: &Path) -> Build {
    build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap()
}

fn check(b: &Build) {
    b.verify_project_k1(100_000_000).unwrap();
    b.verify_project_arena(100_000_000).unwrap();
    for m in b.modules.values() {
        assert_eq!(m.load_registry().unwrap(), m.registry_delta);
    }
}

fn verify_edits(dir: &Path) {
    let mut prior = build(dir);
    assert!(prior.checked.is_empty());
    // The first body is cached in both forms. Use a third proof for this check.
    for (i, &(name, before, after)) in EDITS.iter().enumerate() {
        edit(
            dir,
            if i == 0 {
                (
                    name,
                    after,
                    "== false = trans(false, false, false, Refl(), Refl())",
                )
            } else {
                (name, before, after)
            },
        );
        let changed = build(dir);
        check(&changed);
        assert_eq!(changed.checked, [name.to_owned()].into());
        let old = &prior.modules[name];
        let new = &changed.modules[name];
        assert_eq!(old.interface(), new.interface());
        assert!(
            old.declarations()
                .iter()
                .zip(new.declarations())
                .any(|(a, b)| a.proof != b.proof)
        );
        eprintln!("verified opaque edit in {name}");
        prior = changed;
    }
}

fn peak() -> u128 {
    fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn segments(dir: &Path) -> u128 {
    let Ok(entries) = fs::read_dir(heather_k1_modules::folder(&dir.join("cache")).join("segments")) else {
        return 0;
    };
    entries
        .map(Result::unwrap)
        .filter(|f| {
            matches!(
                f.path().extension().and_then(|s| s.to_str()),
                Some("k1s" | "k1r")
            )
        })
        .map(|f| u128::from(f.metadata().unwrap().len()))
        .sum()
}

// Sample VmHWM before project verification in a fresh process for each phase.
fn worker(phase: &str, dir: &Path) {
    if phase == "replay" {
        let bytes = fs::read(dir.parent().unwrap().join("entry.k1w")).unwrap();
        let start = Instant::now();
        let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
        let ns = start.elapsed().as_nanos();
        println!("{ns} {} {} {}", peak(), bytes.len(), env.len());
        assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
        return;
    }
    let before = segments(dir);
    let start = Instant::now();
    let b = build(dir);
    let ns = start.elapsed().as_nanos();
    let rss = peak();
    let slots: usize = b.modules.values().map(|m| m.declarations().len()).sum();
    let delta = segments(dir) - before;
    println!("{ns} {rss} {delta} {slots}");
    assert_eq!(b.modules.len(), 10);
    match phase {
        "cold" => assert_eq!(b.checked.len(), b.modules.len()),
        "warm" => assert!(b.checked.is_empty()),
        "edit" => assert_eq!(b.checked, [EDITS[0].0.to_owned()].into()),
        _ => unreachable!(),
    }
    check(&b);
}

const PHASES: [&str; 4] = ["cold", "warm", "edit", "replay"];
fn sample(root: &Path, dir: &Path) -> [[u128; 3]; 4] {
    fs::create_dir(dir).unwrap();
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_some_and(|s| s == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
        }
    }
    let mut slots = None;
    PHASES.map(|phase| {
        if phase == "edit" {
            edit(dir, EDITS[0]);
        }
        let out = Command::new(env::current_exe().unwrap())
            .args(["worker", phase])
            .arg(dir)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{phase}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let row = String::from_utf8(out.stdout).unwrap();
        let vals: Vec<u128> = row.split_whitespace().map(|s| s.parse().unwrap()).collect();
        assert_eq!(vals.len(), 4);
        assert_eq!(*slots.get_or_insert(vals[3]), vals[3]);
        assert_eq!(vals[2] == 0, phase == "warm");
        [vals[0], vals[1], vals[2]]
    })
}

fn run() {
    let args: Vec<_> = env::args_os().collect();
    if args[1] == "worker" {
        return worker(args[2].to_str().unwrap(), Path::new(&args[3]));
    }
    let root = Path::new(&args[1]);
    let work = Path::new(&args[2]);
    let warmup = work.join("warmup");
    sample(root, &warmup);
    verify_edits(&warmup);
    if args[3] == "bench" {
        let rows = [1, 2, 3, 4, 5].map(|i| sample(root, &work.join(i.to_string())));
        for (i, phase) in PHASES.iter().enumerate() {
            let [ns, rss, bytes] = [0, 1, 2].map(|j| {
                let mut column = rows.map(|r| r[i][j]);
                column.sort_unstable();
                column[2]
            });
            eprintln!(
                "{phase} median {:.6} ms {rss} KiB {bytes} bytes",
                ns as f64 / 1e6
            );
        }
    }
}
fn main() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
