//! cargo run --release -p heather-k1-modules --example multi_file
//! Set K1_NOMINAL=1 to include nominal blocks and verify with arena replay.
//! A fresh process per measurement isolates Linux VmHWM. Only the segment
//! directory persists between runs. Generation and process startup are untimed.
use heather_k1_modules::build_file;
use std::{env, fs, io, path::Path, process, time::Instant};

const BASE: &str = "fn step(x: Nat) -> Nat { x }
    theorem witness: 1 == 1 { Refl(1) }";

fn nominal() -> bool {
    env::var_os("K1_NOMINAL").is_some()
}

fn generate(root: &Path, files: usize) -> io::Result<()> {
    fs::create_dir(root)?;
    fs::write(root.join("base.hthr"), BASE)?;
    let mut app = String::new();
    for i in 0..files - 2 {
        app.push_str(&format!("import arm{i};\n"));
        let types = if nominal() {
            format!("inductive List{i}(A: Sort) {{ Nil{i}, Cons{i}(x: A, xs: List{i}(A)) }}
                coinductive Stream{i}(A: Sort) {{ head: A, tail: Stream{i}(A) }}")
        } else {
            String::new()
        };
        fs::write(
            root.join(format!("arm{i}.hthr")),
            format!(
                "import base; {types}
             fn pass{i}(x: Nat) -> Nat {{ step(x) }}
             theorem use{i}: pass{i}(1) == 1 {{ witness }}"
            ),
        )?;
    }
    app.push_str(&format!(
        "fn main -> Nat {{ pass0(pass{}(1)) }}
        theorem result: main == 1 {{ witness }}",
        files - 3
    ));
    fs::write(root.join("app.hthr"), app)
}

fn measure(root: &Path, phase: &str, files: usize) -> io::Result<()> {
    let start = Instant::now();
    let build = build_file(&root.join("cache"), &root.join("app.hthr"), Some(root))?;
    let built = start.elapsed();
    if nominal() {
        build.verify_project_arena(10_000_000)?;
    } else {
        build.verify_project_k1(10_000_000)?;
    }
    let total = start.elapsed().as_secs_f64();
    let count: usize = build.modules.values().map(|s| s.declarations().len()).sum();
    assert_eq!(count, 2 * files + if nominal() { 8 * (files - 2) } else { 0 });
    assert_eq!(
        build.checked.len(),
        match phase {
            "cold" => files,
            "warm" => 0,
            "edit" => {
                assert!(build.checked.contains("base"));
                1
            }
            _ => unreachable!(),
        }
    );
    let status = fs::read_to_string("/proc/self/status")?;
    let peak = status
        .lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .unwrap()
        .trim();
    println!(
        "{files} {phase} {} {:.3} {:.3} {:.0} {peak}",
        build.checked.len(),
        built.as_secs_f64() * 1000.,
        total * 1000.,
        count as f64 / total
    );
    Ok(())
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    if let [root, phase, files] = args.as_slice() {
        return measure(Path::new(root), phase, files.parse().unwrap());
    }
    println!("files phase misses build_ms total_ms decls/s peak_RSS");
    for files in [100, 500] {
        let root = env::temp_dir().join(format!("k1-diamond-{}-{files}", process::id()));
        generate(&root, files)?;
        for phase in ["cold", "warm", "edit"] {
            if phase == "edit" {
                fs::write(
                    root.join("base.hthr"),
                    BASE.replace("Refl(1)", "Refl(step(1))"),
                )?;
            }
            let status = process::Command::new(env::current_exe()?)
                .arg(&root)
                .arg(phase)
                .arg(files.to_string())
                .status()?;
            if !status.success() {
                return Err(io::Error::other(format!("{phase} failed: {status}")));
            }
        }
        fs::remove_dir_all(root)?;
    }
    Ok(())
}
