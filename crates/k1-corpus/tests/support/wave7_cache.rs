#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let elapsed = start.elapsed();
    assert_eq!(env.len(), 226);
    let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
    let peak = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .and_then(|s| s.split_whitespace().next())
        .unwrap_or("0");
    println!("{} {peak}", elapsed.as_nanos());
}

fn measure(dir: &Path) -> (Build, u128) {
    let start = Instant::now();
    let build = build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap();
    let ns = start.elapsed().as_nanos();
    assert_eq!(build.modules.len(), 21);
    build.verify_project_k1(100_000_000).unwrap();
    build.verify_project_arena(100_000_000).unwrap();
    for seg in build.modules.values() {
        assert_eq!(seg.load_registry().unwrap(), seg.registry_delta);
    }
    assert!(
        build.modules["entry"]
            .registry_reads
            .classes
            .contains("Difference")
    );
    (build, ns)
}

fn proof(build: &Build) -> [u8; 32] {
    build.modules["bitvec_concat"]
        .declarations()
        .iter()
        .find(|d| d.name == "doubled_once")
        .unwrap()
        .proof
        .unwrap()
}

fn sample(root: &Path, dir: &Path) -> ([u128; 6], [u64; 2]) {
    fs::create_dir(dir).unwrap();
    for path in fs::read_dir(root).unwrap() {
        let path = path.unwrap().path();
        if path.extension().is_some_and(|v| v == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
        }
    }
    let (cold, c) = measure(dir);
    assert_eq!(cold.checked.len(), 21);
    let mut bytes = [0; 2];
    for file in fs::read_dir(heather_k1_modules::folder(&dir.join("cache")).join("segments")).unwrap() {
        let file = file.unwrap();
        let i = match file.path().extension().unwrap().to_str().unwrap() {
            "k1s" => 0,
            "k1r" => 1,
            _ => continue,
        };
        bytes[i] += file.metadata().unwrap().len();
    }
    assert!(bytes[1] > 0);
    assert_eq!(
        cold.modules["bitvec_concat"].registry_delta.entries.len(),
        1
    );
    assert_eq!(cold.modules["bitset"].registry_delta.designations.len(), 1);
    let (warm, w) = measure(dir);
    assert!(warm.checked.is_empty());
    let path = dir.join("bitvec_concat.hthr");
    let original = fs::read_to_string(&path).unwrap();
    let edited = original.replace("apply(doubled_succ, x, 0)", "Refl()");
    fs::write(&path, &edited).unwrap();
    let (changed, p) = measure(dir);
    assert_eq!(changed.checked, ["bitvec_concat".to_owned()].into());
    assert_ne!(proof(&cold), proof(&changed));
    assert_eq!(
        cold.modules["bitvec_concat"].interface(),
        changed.modules["bitvec_concat"].interface()
    );
    fs::write(&path, edited + "register grind doubled_once;\n").unwrap();
    let (registry, r) = measure(dir);
    assert_eq!(
        registry.modules["bitvec_concat"]
            .registry_delta
            .entries
            .len(),
        2
    );
    assert_eq!(registry.checked, ["bitvec_concat".to_owned()].into());
    let output = Command::new(env::current_exe().unwrap())
        .arg("--replay")
        .arg(dir.parent().unwrap().join("entry.k1w"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let line = String::from_utf8(output.stdout).unwrap();
    let (ns, kib) = line.trim().split_once(' ').unwrap();
    let slots: usize = cold.modules.values().map(|m| m.declarations().len()).sum();
    println!("slots={slots} bytes={bytes:?} ns={c}/{w}/{p}/{r}/{ns} replay_KiB={kib}");
    (
        [c, w, p, r, ns.parse().unwrap(), kib.parse().unwrap()],
        bytes,
    )
}

fn main() {
    let mut args = env::args_os().skip(1);
    let root = args.next().unwrap();
    let work = args.next().unwrap();
    if root == "--replay" {
        return replay(Path::new(&work));
    }
    let mut samples: [Vec<u128>; 6] = std::array::from_fn(|_| Vec::new());
    let work = Path::new(&work);
    let root = Path::new(&root);
    let (_, [segments, sidecars]) = sample(root, &work.join("warmup"));
    for round in 1..=5 {
        let (row, sizes) = sample(root, &work.join(round.to_string()));
        assert_eq!(sizes, [segments, sidecars]);
        for (col, n) in samples.iter_mut().zip(row) {
            col.push(n);
        }
    }
    // Probe the merged module itself after all timed samples.
    let dir = work.join("5");
    let (before, _) = measure(&dir);
    assert!(before.checked.is_empty());
    let path = dir.join("termination.hthr");
    let source = fs::read_to_string(&path).unwrap();
    fs::write(&path, source.replacen("= Refl();", "= order_refl(x);", 1)).unwrap();
    let (after, _) = measure(&dir);
    assert_eq!(after.checked, ["termination".to_owned()].into());
    let digest = |b: &Build| {
        b.modules["termination"]
            .declarations()
            .iter()
            .find(|d| d.name == "loop_empty")
            .unwrap()
            .proof
            .unwrap()
    };
    assert_ne!(digest(&before), digest(&after));
    assert_eq!(
        before.modules["termination"].interface(),
        after.modules["termination"].interface()
    );
    let (reload, _) = measure(&dir);
    assert!(reload.checked.is_empty());
    assert_eq!(digest(&after), digest(&reload));
    let [cold, warm, proof, register, replay, peak] = samples.map(|mut col| {
        col.sort_unstable();
        col[2]
    });
    let ms = |ns: u128| ns as f64 / 1e6;
    let rate = 213e9 / cold as f64;
    let rss = if peak == 0 {
        "n/a".to_owned()
    } else {
        peak.to_string()
    };
    println!("| Phase | Wall ms | Rebuilt | Decls/s | .k1s bytes | .k1r bytes | Peak KiB |");
    println!("|---|---:|---:|---:|---:|---:|---:|");
    println!(
        "| Cold | {:.3} | 21 | {rate:.1} | {segments} | {sidecars} | — |",
        ms(cold)
    );
    println!("| Warm | {:.3} | 0 | — | — | — | — |", ms(warm));
    println!(
        "| Opaque proof edit | {:.3} | 1 | — | — | — | — |",
        ms(proof)
    );
    println!(
        "| Unrelated register edit | {:.3} | 1 | — | — | — | — |",
        ms(register)
    );
    println!(
        "| Independent replay | {:.3} | — | — | — | — | {rss} |",
        ms(replay)
    );
}
