#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let elapsed = start.elapsed();
    assert!(!env.is_empty());
    assert!(
        (0..env.len() as u32)
            .all(|i| !matches!(env.decl(i).unwrap().kind, heather_k1::Kind::Axiom))
    );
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
    let build = build_file(&dir.join("cache"), &dir.join("when.hthr"), Some(dir)).unwrap();
    let ns = start.elapsed().as_nanos();
    assert_eq!(build.modules.len(), 12);
    build.verify_project_k1(100_000_000).unwrap();
    build.verify_project_arena(100_000_000).unwrap();
    for seg in build.modules.values() {
        assert_eq!(seg.load_registry().unwrap(), seg.registry_delta);
    }
    assert_eq!(
        build
            .modules
            .values()
            .map(|m| m.registry_delta.instances.len())
            .sum::<usize>(),
        38
    );
    assert_eq!(build.modules["when"].registry_delta.entries.len(), 11);
    (build, ns)
}

fn proof(build: &Build) -> [u8; 32] {
    build.modules["logic"]
        .declarations()
        .iter()
        .find(|d| d.name == "eq_rfl")
        .unwrap()
        .proof
        .unwrap()
}

fn sample(root: &Path, dir: &Path) {
    fs::create_dir(dir).unwrap();
    for path in fs::read_dir(root).unwrap() {
        let path = path.unwrap().path();
        if path.extension().is_some_and(|v| v == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
        }
    }
    let (cold, c) = measure(dir);
    assert_eq!(cold.checked.len(), 12);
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
    let (warm, w) = measure(dir);
    assert!(warm.checked.is_empty());
    let path = dir.join("logic.hthr");
    let original = fs::read_to_string(&path).unwrap();
    let old = "theorem eq_rfl<A>({x: A}): x = x { Refl() }";
    assert_eq!(original.matches(old).count(), 1);
    let edited = original.replace(old, &old.replace("Refl()", "eq_defn(x, x, Refl())"));
    fs::write(&path, &edited).unwrap();
    let (changed, p) = measure(dir);
    assert_eq!(changed.checked, ["logic".to_owned()].into());
    assert_ne!(proof(&cold), proof(&changed));
    assert_eq!(
        cold.modules["logic"].interface(),
        changed.modules["logic"].interface()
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
    println!("slots={slots} bytes={bytes:?} ns={c}/{w}/{p}/{ns} replay_KiB={kib}");
    println!(
        "cold={:.2} replay={:.2} globals/s",
        slots as f64 * 1e9 / c as f64,
        slots as f64 * 1e9 / ns.parse::<f64>().unwrap()
    );
}

fn main() {
    let mut args = env::args_os().skip(1);
    let root = args.next().unwrap();
    let work = args.next().unwrap();
    if root == "--replay" {
        return replay(Path::new(&work));
    }
    sample(Path::new(&root), &Path::new(&work).join("check"));
}
