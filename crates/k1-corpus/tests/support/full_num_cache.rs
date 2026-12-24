#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn build(dir: &Path) -> Build {
    build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap()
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

fn verify(b: &Build) {
    b.verify_project_k1(100_000_000).unwrap();
    b.verify_project_arena(100_000_000).unwrap();
    for m in b.modules.values() {
        assert_eq!(m.load_registry().unwrap(), m.registry_delta);
    }
}

// Each timed phase gets a fresh process. Capture VmHWM before verification.
fn phase(dir: &Path, mode: &str) {
    if mode == "replay" {
        let bytes = fs::read(dir.parent().unwrap().join("entry.k1w")).unwrap();
        let start = Instant::now();
        let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
        let ns = start.elapsed().as_nanos();
        println!("{ns} {} {}", peak(), env.len());
        assert!(
            (0..env.len() as u32)
                .all(|i| !matches!(env.decl(i).unwrap().kind, heather_k1::Kind::Axiom))
        );
        return;
    }
    let start = Instant::now();
    let b = build(dir);
    let ns = start.elapsed().as_nanos();
    let rss = peak();
    match mode {
        "cold" => assert_eq!(b.checked.len(), b.modules.len()),
        "warm" => assert!(b.checked.is_empty()),
        "edit" => assert_eq!(b.checked, ["nat".to_owned()].into()),
        _ => panic!("unknown phase"),
    }
    let slots: usize = b.modules.values().map(|m| m.declarations().len()).sum();
    println!("{ns} {rss} {slots}");
    verify(&b);
}

fn measure(dir: &Path, mode: &str) -> [u128; 3] {
    let out = Command::new(env::current_exe().unwrap())
        .arg("--phase")
        .arg(dir)
        .arg(mode)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{mode}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect::<Vec<_>>()
        .try_into()
        .unwrap()
}

fn segment_bytes(dir: &Path) -> [u64; 2] {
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
    bytes
}

fn sample(root: &Path, dir: &Path, all: bool) -> ([u128; 8], [u64; 4]) {
    fs::create_dir(dir).unwrap();
    let mut count = 0;
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_some_and(|s| s == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
            count += 1;
        }
    }

    let [c, cr, slots] = measure(dir, "cold");
    let bytes = segment_bytes(dir);
    assert!(bytes[0] > 0); // No registrations are required.

    let [w, wr, warm_slots] = measure(dir, "warm");
    assert_eq!(warm_slots, slots);
    assert_eq!(segment_bytes(dir), bytes);
    let mut edit_bytes = 0;
    let cold = build(dir);
    assert_eq!(cold.modules.len(), count);
    assert!(cold.checked.is_empty());
    let mut edit = [0; 3];
    for (name, before, after) in [
        (
            "nat",
            "sub(n, 0) == n = Refl()",
            "sub(n, 0) == n = sym(n, n, Refl())",
        ),
        (
            "sub_repr",
            "r.inj(r.of_model(f(x), ok), x, r.section(f(x), ok))",
            "sym(x, r.of_model(f(x), ok), sym(r.of_model(f(x), ok), x, r.inj(r.of_model(f(x), ok), x, r.section(f(x), ok))))",
        ),
        (
            "int",
            "toNat(OfNat(n)) == n = Refl()",
            "toNat(OfNat(n)) == n = sym(n, n, Refl())",
        ),
        (
            "rat",
            "rSame(x, x) = Refl()",
            "rSame(x, x) = sym(cross(x, x), cross(x, x), Refl())",
        ),
        (
            "bounded",
            "d.repr.section(0, Squash::mk(d.origin))",
            "sym(0, f(zero(f, F, d)), sym(f(zero(f, F, d)), 0, d.repr.section(0, Squash::mk(d.origin))))",
        ),
        (
            "bounded_int",
            "d.repr.section(z, h)",
            "sym(z, f(from_int(f, F, d, z, h)), sym(f(from_int(f, F, d, z, h)), z, d.repr.section(z, h)))",
        ),
        (
            "creal_lipschitz",
            "nonneg(mul(real_bound(x), 1))",
            "le_trans(0, 0, mul(real_bound(x), 1), le_refl(0), nonneg(mul(real_bound(x), 1)))",
        ),
        ("entry", "== 6 = Refl()", "== 6 = sym(6, 6, Refl())"),
    ] {
        let path = dir.join(format!("{name}.hthr"));
        let src = fs::read_to_string(&path).unwrap();
        assert_eq!(src.matches(before).count(), 1, "{name}");
        fs::write(path, src.replace(before, after)).unwrap();
        if name == "nat" {
            edit = measure(dir, "edit");
            assert_eq!(edit[2], slots);
            edit_bytes = segment_bytes(dir)[0] - bytes[0];
        }
        let changed = build(dir);
        if name == "nat" {
            assert!(changed.checked.is_empty());
        } else {
            assert_eq!(changed.checked, [name.to_owned()].into());
            verify(&changed);
        }
        let old = &cold.modules[name];
        let new = &changed.modules[name];
        assert_eq!(old.interface(), new.interface());
        assert!(
            old.declarations()
                .iter()
                .zip(new.declarations())
                .any(|(a, b)| a.proof != b.proof)
        );

        if !all {
            break;
        }
        eprintln!("verified opaque edit in {name}");
    }
    let [r, rr, replay_slots] = measure(dir, "replay");
    assert_eq!(slots, replay_slots);
    let row = [c, w, edit[0], r, cr, wr, edit[1], rr];
    eprintln!("slots {slots} segment/registry bytes {bytes:?}, ns and peak KiB {row:?}");
    let wire_bytes = fs::metadata(dir.parent().unwrap().join("entry.k1w"))
        .unwrap()
        .len();
    (row, [bytes[0] + bytes[1], 0, edit_bytes, wire_bytes])
}
fn run() {
    let args: Vec<_> = env::args_os().collect();
    if args[1] == "--phase" {
        return phase(Path::new(&args[2]), args[3].to_str().unwrap());
    }
    let root = Path::new(&args[1]);
    let work = Path::new(&args[2]);
    let (_, bytes) = sample(root, &work.join("warmup"), true);
    if args[3] == "bench" {
        let mut columns: [Vec<u128>; 8] = std::array::from_fn(|_| vec![]);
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
        for (i, label) in ["cold", "warm", "edit", "replay"].iter().enumerate() {
            eprintln!(
                "{label} median {:.6} ms, VmHWM {} KiB, {} bytes",
                medians[i] as f64 / 1e6,
                medians[i + 4],
                bytes[i]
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
