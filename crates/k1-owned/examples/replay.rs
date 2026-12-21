//! Measure construction and dual replay with an already built release CLI.
#![forbid(unsafe_code)]
use heather_k1_owned::ALL;
use std::{env, fs, process::Command, time::Instant};

fn main() {
    let mut args = env::args().skip(1);
    let cli = args.next().expect("path to heather");
    let filter = args.collect::<Vec<_>>();
    let mut totals = [std::time::Duration::ZERO; 2];
    for k in ALL {
        if !filter.is_empty() && !filter.iter().any(|s| s == k.name()) {
            continue;
        }
        let start = Instant::now();
        let cert = k.rebuild().unwrap().1;
        let path = env::temp_dir().join(format!("owned-{}-{}.k1w", std::process::id(), k.name()));
        let mut file = fs::File::create_new(&path).unwrap();
        std::io::Write::write_all(&mut file, &cert.declaration_wire).unwrap();
        println!(
            "{} {} nodes {} bytes build {:?}",
            k.name(),
            cert.nodes(),
            cert.declaration_wire.len(),
            start.elapsed()
        );
        for (i, mode) in ["k1", "k1-arena"].into_iter().enumerate() {
            let start = Instant::now();
            let result = Command::new(&cli)
                .arg("replay")
                .arg(&path)
                .arg("--json")
                .args((mode == "k1-arena").then_some("--arena"))
                .output()
                .unwrap();
            let elapsed = start.elapsed();
            totals[i] += elapsed;
            println!(
                "{mode} {:?} {}",
                elapsed,
                String::from_utf8_lossy(&result.stdout).trim()
            );
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert!(String::from_utf8_lossy(&result.stdout).contains(r#""axioms":0"#));
        }
        fs::remove_file(path).unwrap();
    }
    println!("total k1 {:?}, k1-arena {:?}", totals[0], totals[1]);
}
