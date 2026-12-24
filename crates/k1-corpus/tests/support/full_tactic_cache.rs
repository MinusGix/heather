#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn measure(dir: &Path) -> (Build, u128) {
    let start = Instant::now();
    let b = build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap();
    let ns = start.elapsed().as_nanos();
    b.verify_project_k1(100_000_000).unwrap();
    b.verify_project_arena(100_000_000).unwrap();
    for m in b.modules.values() {
        assert_eq!(m.load_registry().unwrap(), m.registry_delta);
    }
    (b, ns)
}

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let ns = start.elapsed().as_nanos();
    let status = fs::read_to_string("/proc/self/status").unwrap();
    let peak = status
        .lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap();
    println!("{} {ns} {peak}", env.len());
}

fn sample(root: &Path, dir: &Path, all: bool) -> ([u128; 5], [u64; 2]) {
    fs::create_dir(dir).unwrap();
    let mut count = 0;
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_some_and(|s| s == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
            count += 1;
        }
    }
    let (cold, c) = measure(dir);
    assert_eq!(cold.modules.len(), count);
    assert_eq!(cold.checked.len(), count);
    let mut bytes = [0; 2];
    for item in fs::read_dir(heather_k1_modules::folder(&dir.join("cache")).join("segments")).unwrap() {
        let file = item.unwrap();
        let idx = match file.path().extension().and_then(|s| s.to_str()) {
            Some("k1s") => 0,
            Some("k1r") => 1,
            _ => continue,
        };
        bytes[idx] += file.metadata().unwrap().len();
    }
    assert!(bytes.iter().all(|b| *b > 0));
    let (warm, w) = measure(dir);
    assert!(warm.checked.is_empty());
    let mut edit = 0;
    for (name, before, after) in [
        (
            "lrat",
            "reaches_true(): true == true = Refl()",
            "reaches_true(): true == true = sym(true, true, Refl())",
        ),
        (
            "cdcl_watch",
            "== CDQuiet = Refl()",
            "== CDQuiet = sym(CDQuiet, CDQuiet, Refl())",
        ),
        (
            "cdcl_uip",
            "== Some(q) = Refl()",
            "== Some(q) = sym(Some(q), Some(q), Refl())",
        ),
        (
            "cdcl",
            "== s.log = Refl()",
            "== s.log = sym(s.log, s.log, Refl())",
        ),
        (
            "cdcl_bool",
            "refuted(cs, steps, ok)",
            "|v: Nat -> Bool| refuted(cs, steps, ok, v)",
        ),
        ("reflect_kit", "== x = Refl()", "== x = sym(x, x, Refl())"),
        (
            "bool_taut",
            "bool_check_sound(n, bool_env(xs), l, r, h)",
            "sym(denote(r, xs), denote(l, xs), sym(denote(l, xs), denote(r, xs), bool_check_sound(n, bool_env(xs), l, r, h)))",
        ),
        (
            "proof_context",
            "== Pure(x) = Refl()",
            "== Pure(x) = sym(Pure(x), Pure(x), Refl())",
        ),
        (
            "quotation",
            "== Accepted(Some(Captures::mk(Nil))) = Refl()",
            "== Accepted(Some(Captures::mk(Nil))) = sym(Accepted(Some(Captures::mk(Nil))), Accepted(Some(Captures::mk(Nil))), Refl())",
        ),
        (
            "tactic_same",
            "Pure(a) => Refl()",
            "Pure(a) => sym(Pure(a), Pure(a), Refl())",
        ),
    ] {
        let path = dir.join(format!("{name}.hthr"));
        let src = fs::read_to_string(&path).unwrap();
        assert_eq!(src.matches(before).count(), 1);
        fs::write(path, src.replace(before, after)).unwrap();
        let (changed, p) = measure(dir);
        assert_eq!(changed.checked, [name.to_owned()].into());
        let old = &cold.modules[name];
        let new = &changed.modules[name];
        assert_eq!(old.interface(), new.interface());
        assert!(
            old.declarations()
                .iter()
                .zip(new.declarations())
                .any(|(a, b)| a.proof != b.proof)
        );
        if name == "lrat" {
            edit = p;
        }
        if all {
            eprintln!("verified opaque edit in {name}");
        }
        if !all {
            break;
        }
    }
    let out = Command::new(env::current_exe().unwrap())
        .arg("--replay")
        .arg(dir.parent().unwrap().join("entry.k1w"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let row = String::from_utf8(out.stdout).unwrap();
    let vals: Vec<u128> = row.split_whitespace().map(|s| s.parse().unwrap()).collect();
    let slots: usize = cold.modules.values().map(|m| m.declarations().len()).sum();
    assert_eq!(slots as u128, vals[0]);
    eprintln!(
        "slots {slots} wire globals {} bytes {bytes:?} cold/warm/edit/replay ns {c}/{w}/{edit}/{} peak KiB {}",
        vals[0], vals[1], vals[2]
    );
    ([c, w, edit, vals[1], vals[2]], bytes)
}

fn run() {
    let args: Vec<_> = env::args_os().collect();
    if args[1] == "--replay" {
        return replay(Path::new(&args[2]));
    }
    let root = Path::new(&args[1]);
    let work = Path::new(&args[2]);
    let (_, bytes) = sample(root, &work.join("warmup"), true);
    if args[3] == "bench" {
        let mut columns: [Vec<u128>; 5] = std::array::from_fn(|_| vec![]);
        for i in 1..=5 {
            let (row, sizes) = sample(root, &work.join(i.to_string()), false);
            assert_eq!(sizes, bytes);
            for (col, x) in columns.iter_mut().zip(row) {
                col.push(x)
            }
        }
        let medians = columns.map(|mut v| {
            v.sort_unstable();
            v[2]
        });
        eprintln!("median cold/warm/edit/replay ns and peak KiB {medians:?}");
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
