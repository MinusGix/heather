#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let elapsed = start.elapsed();
    assert_eq!(env.len(), 297);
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
    assert_eq!(build.modules.len(), 32);
    build.verify_project_k1(100_000_000).unwrap();
    build.verify_project_arena(100_000_000).unwrap();
    for seg in build.modules.values() {
        assert_eq!(seg.load_registry().unwrap(), seg.registry_delta);
    }
    assert!(
        build.modules["entry"]
            .registry_reads
            .classes
            .contains("Multiply")
    );
    (build, ns)
}

fn proof(build: &Build) -> [u8; 32] {
    build.modules["dyadic"]
        .declarations()
        .iter()
        .find(|d| d.name == "scale_once")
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
    assert_eq!(cold.checked.len(), 32);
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
    assert!(bytes.iter().all(|size| *size > 0));
    assert_eq!(cold.modules["dyadic"].registry_delta.entries.len(), 1);
    assert_eq!(cold.modules["frame"].registry_delta.designations.len(), 1);
    let (warm, w) = measure(dir);
    assert!(warm.checked.is_empty());
    let path = dir.join("dyadic.hthr");
    let original = fs::read_to_string(&path).unwrap();
    let edited = original.replacen("apply(scale_step, 0)", "Refl()", 1);
    fs::write(&path, &edited).unwrap();
    let (changed, p) = measure(dir);
    assert_eq!(changed.checked, ["dyadic".to_owned()].into());
    assert_ne!(proof(&cold), proof(&changed));
    assert_eq!(
        cold.modules["dyadic"].interface(),
        changed.modules["dyadic"].interface()
    );
    fs::write(&path, edited + "register grind scale_once;\n").unwrap();
    let (registry, r) = measure(dir);
    assert_eq!(registry.modules["dyadic"].registry_delta.entries.len(), 2);
    assert_eq!(proof(&changed), proof(&registry));
    assert_eq!(registry.checked, ["dyadic".to_owned()].into());
    let (reload, _) = measure(dir);
    assert!(reload.checked.is_empty());
    assert_eq!(proof(&reload), proof(&changed));
    assert_eq!(
        reload.modules["dyadic"].registry_delta,
        registry.modules["dyadic"].registry_delta
    );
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
    let [cold, warm, proof, register, replay, peak] = samples.map(|mut col| {
        col.sort_unstable();
        col[2]
    });
    let ms = |ns: u128| ns as f64 / 1e6;
    let rss = if peak == 0 {
        "n/a".to_owned()
    } else {
        peak.to_string()
    };
    println!("| Phase | Wall ms | Rebuilt | .k1s bytes | .k1r bytes | Peak KiB |");
    println!("|---|---:|---:|---:|---:|---:|");
    println!(
        "| Cold | {:.6} | 32 | {segments} | {sidecars} | — |",
        ms(cold)
    );
    println!("| Warm | {:.6} | 0 | — | — | — |", ms(warm));
    println!("| Opaque proof edit | {:.6} | 1 | — | — | — |", ms(proof));
    println!(
        "| Unrelated register edit | {:.6} | 1 | — | — | — |",
        ms(register)
    );
    println!(
        "| Independent replay | {:.6} | — | — | — | {rss} |",
        ms(replay)
    );
}
