//! cargo run --release -p heather-k1-modules --example hydration -- 10000
use heather_k1_modules::{build, build_file, files, open, open_files};
use std::{fs, path::Path, time::Instant};

fn main() {
    let size = std::env::args().nth(1).expect("declaration count or std");
    let dir = std::env::temp_dir().join(format!("hydration-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib").canonicalize().unwrap();
    let entry = dir.join("client.hthr");
    let n = if size == "std" { 0 } else { size.parse::<usize>().unwrap() };
    let facade: String = (0..n).map(|i| format!("fn unused{i} -> Nat {{ 0 }}\n")).collect();
    let run = |i| {
        if size == "std" {
            fs::write(&entry, format!("import std::std; fn client{i} -> Bool {{ True }}")).unwrap();
            build_file(&dir, &entry, Some(&root)).unwrap()
        } else {
            let src = format!("import facade; fn client{i} -> Nat {{ unused0 }}");
            build(&dir, &[("facade", &facade), ("client", &src)]).unwrap()
        }
    };
    let rss = || fs::read_to_string("/proc/self/status").unwrap_or_default().lines()
        .find(|s| s.starts_with("VmRSS")).unwrap_or("RSS unavailable").to_owned();
    let cold = run(0);

    let name = cold.checked.iter().find(|n| n.ends_with("client")).unwrap().clone();
    let imported = cold.modules[&name].id(&name, "client0").unwrap();
    drop(cold);
    for i in 1..=3 {
        let start = Instant::now();
        let edited = run(i);
        let elapsed = start.elapsed();
        assert_eq!(edited.checked.len(), 1);
        let hydrated = edited.modules.values().map(|s| s.hydrated).sum::<usize>();
        assert!(hydrated < 100);
        println!("{size} imports={imported} hydrated={hydrated} edit={elapsed:?} {}", rss());
    }
    // Measure the pinned session last, so its index allocations cannot
    // affect the RSS samples for the publish-on-edit path.
    let last = "import facade; fn client3 -> Nat { unused0 }";
    let sources = if size == "std" { files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap() } else { vec![] };
    let warm = if size == "std" { open_files(&dir, &sources) } else { open(&dir, &[("facade", &facade), ("client", last)]) }.unwrap();
    assert!(warm.checked.is_empty());
    warm.with_client(&name, |client| {
        let mut samples = vec![];
        for i in 4..=34 {
            let src = if size == "std" { format!("import std::std; fn client{i} -> Bool {{ True }}") }
                else { format!("import facade; fn client{i} -> Nat {{ unused0 }}") };
            let start = Instant::now();
            let hydrated = client.check(&src)?;
            samples.push(start.elapsed());
            assert!(hydrated < 100);
        }
        samples.sort();
        println!("{size} imports={imported} indexed median={:?} {}", samples[15], rss());
        Ok(())
    }).unwrap();
    drop(warm);
    fs::remove_dir_all(dir).unwrap();
}
