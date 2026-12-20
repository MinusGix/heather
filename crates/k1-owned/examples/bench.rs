#![forbid(unsafe_code)]
use heather_k1_codegen::Value;
use heather_k1_owned::*;
use std::{fs, hint::black_box, process::Command, time::Instant};
fn run(cmd: &str, args: &[&str]) -> String {
    let o = Command::new(cmd).args(args).output().unwrap();
    assert!(o.status.success(), "{cmd} {args:?}: {o:?}");
    String::from_utf8(o.stdout).unwrap()
}
fn main() {
    println!(
        "{}",
        fs::read_to_string("/proc/cpuinfo")
            .unwrap()
            .lines()
            .find(|s| s.starts_with("model name"))
            .unwrap()
    );
    for cmd in ["rustc", "gcc"] {
        println!("{}", run(cmd, &["--version"]).lines().next().unwrap())
    }
    println!("{}; driver -std=c99 -O2", FLAGS.join(" "));
    let dir = std::env::temp_dir().join(format!("k1-bench-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let cwd = std::env::current_dir().unwrap();
    std::env::set_current_dir(&dir).unwrap();
    for k in ALL {
        let (m, cert) = k.compile().unwrap();
        cert.verify().unwrap();
        let boxed = k.boxed();
        fs::write("owned.o", cert.object).unwrap();
        fs::write("owned.h", m.header).unwrap();
        fs::write("boxed.h", boxed.header).unwrap();
        fs::write("boxed.c", boxed.implementation).unwrap();
        let hand = match k {
            Kernel::Sum => {
                "uint64_t hand(const uint64_t *x,size_t n,uint64_t a){while(n){uint64_t v=x[--n];if(v>UINT64_MAX-a)__builtin_trap();a+=v;}return a;}"
            }
            Kernel::CountZero => {
                "uint64_t hand(const uint64_t *x,size_t n){uint64_t a=0;for(size_t i=0;i<n;i++)a+=x[i]==0;return a;}"
            }
            Kernel::FindZero => {
                "uint64_t hand(const uint64_t *x,size_t n){for(size_t i=0;i<n;i++)if(!x[i])return i;return n;}"
            }
        };
        let hand=hand.replacen('{',"{if(n && (!x || n>PTRDIFF_MAX/sizeof(*x) || (uintptr_t)x>UINTPTR_MAX-n*sizeof(*x))) __builtin_trap();",1);
        fs::write(
            "hand.c",
            format!("#include <stdint.h>\n#include <stddef.h>\n{hand}"),
        )
        .unwrap();
        for file in ["hand.c", "boxed.c"] {
            run("gcc", &[FLAGS, &["-c", file]].concat());
        }
        println!("{} .text bytes (including cold sections)", k.name());
        for file in ["boxed.o", "owned.o", "hand.o"] {
            let size: usize = run("size", &["-A", file])
                .lines()
                .filter(|l| l.starts_with(".text"))
                .map(|l| {
                    l.split_whitespace()
                        .nth(1)
                        .unwrap()
                        .parse::<usize>()
                        .unwrap()
                })
                .sum();
            println!("{file} {size}");
        }
        fs::write(
            "main.c",
            include_str!("driver.c")
                .replace("KERNEL", k.name())
                .replace("SEED", if k == Kernel::Sum { ",0" } else { "" })
                .replace("PROTOTYPE", hand.split('{').next().unwrap()),
        )
        .unwrap();
        run(
            "gcc",
            &[
                "-std=c99", "-O2", "main.c", "hand.o", "owned.o", "boxed.o", "-o", "bench",
            ],
        );
        for n in [64, 1024, 16384] {
            let p = k.benchmark(n);
            let eval = || {
                let v = p.run(100000000).unwrap();
                let Value::Nat(x) = &v else { panic!() };
                *x
            };
            let expected = if k == Kernel::CountZero {
                1
            } else {
                n as u64 - 1
            };
            assert_eq!(eval(), expected);
            let reps = 131072 / n;
            let mut samples = [0.0; 5];
            for sample in &mut samples {
                let t = Instant::now();
                for _ in 0..reps {
                    assert_eq!(black_box(eval()), expected)
                }
                *sample = t.elapsed().as_secs_f64() * 1e9 / reps as f64;
            }
            samples.sort_by(f64::total_cmp);
            let ns = samples[2];
            print!(
                "{n} strict {ns:.2} {:.5} {}",
                8.0 * n as f64 / ns,
                run("./bench", &[&n.to_string(), &expected.to_string()])
            );
        }
    }
    std::env::set_current_dir(cwd).unwrap();
    fs::remove_dir_all(dir).unwrap();
}
