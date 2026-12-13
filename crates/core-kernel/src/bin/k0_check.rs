//! Minimal standalone `.k0` checker CLI (zero dependencies outside `std`).
//!
//! Usage:
//!   k0-check [--fuel N] [--subst-limit N] [--max-level N] [--allow-axioms] [--strict] [--print-verified] <file.k0>

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process;

use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env_with_subst_limit};
use heather_core_kernel::wire::{decode, encode_bin};

fn main() {
    let mut args = env::args().skip(1);
    let mut fuel: u64 = 5_000_000;
    let mut subst_limit = heather_core_kernel::reduce::MAX_SUBST_FUEL;
    let mut max_level: Option<u64> = None;
    let mut allow_axioms = false;
    let mut strict = false;
    let mut print_verified = false;
    let mut print_slow: Option<usize> = None;
    let mut emit_bin: Option<String> = None;
    let mut path: Option<String> = None;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--fuel" => {
                let v = args.next().unwrap_or_else(|| die("expected value after --fuel"));
                fuel = v.parse().unwrap_or_else(|_| die("invalid integer for --fuel"));
            }
            "--subst-limit" => {
                let v = args.next().unwrap_or_else(|| die("expected value after --subst-limit"));
                subst_limit = v.parse().unwrap_or_else(|_| die("invalid integer for --subst-limit"));
            }
            "--max-level" => {
                let v = args.next().unwrap_or_else(|| die("expected value after --max-level"));
                let n: u64 = v.parse().unwrap_or_else(|_| die("invalid integer for --max-level"));
                max_level = Some(n);
            }
            "--allow-axioms" => allow_axioms = true,
            "--strict" => strict = true,
            "--print-verified" => print_verified = true,
            "--print-slow" => {
                let v = args.next().unwrap_or_else(|| die("expected count after --print-slow"));
                let n: usize = v.parse().unwrap_or_else(|_| die("invalid integer for --print-slow"));
                print_slow = Some(n);
            }
            "--emit-bin" => {
                let p = args.next().unwrap_or_else(|| die("expected path after --emit-bin"));
                emit_bin = Some(p);
            }
            "-h" | "--help" => {
                eprintln!(
                    "usage: k0-check [--fuel N] [--subst-limit N] [--max-level N] [--allow-axioms] [--strict] [--print-verified] [--print-slow N] [--emit-bin <file.k0b>] <file.k0>"
                );
                return;
            }
            other if other.starts_with('-') => die(&format!("unknown flag `{other}`")),
            other => {
                if path.is_some() {
                    die("expected a single .k0 file path");
                }
                path = Some(other.to_string());
            }
        }
    }

    let path = path.unwrap_or_else(|| die("missing <file.k0> argument"));
    let text = fs::read_to_string(&path).unwrap_or_else(|e| die(&format!("read `{path}`: {e}")));
    let decls = decode(&text).unwrap_or_else(|e| die(&format!("decode `{path}`: {e}")));

    if let Some(bin_path) = emit_bin {
        let bytes = encode_bin(&decls, fuel, allow_axioms);
        fs::write(&bin_path, &bytes).unwrap_or_else(|e| die(&format!("write `{bin_path}`: {e}")));
        eprintln!("k0-check: wrote {} bytes to `{bin_path}`", bytes.len());
        return;
    }

    let report = check_env_with_subst_limit(
        &decls,
        CheckConfig {
            fuel_per_decl: fuel,
            allow_axioms,
            max_level,
        },
        subst_limit,
    );

    let axioms = report
        .statuses
        .iter()
        .filter(|s| matches!(s, DeclStatus::Axiom))
        .count();

    if print_verified {
        for (i, st) in report.statuses.iter().enumerate() {
            if matches!(st, DeclStatus::Verified) {
                println!("ok\t{i}\t{}", decls[i].name);
            }
        }
    }
    for (i, st) in report.statuses.iter().enumerate() {
        match st {
            DeclStatus::Rejected(err) => {
                eprintln!("rejected\t{i}\t{}\t{err}", decls[i].name);
            }
            DeclStatus::SkippedFuel => {
                eprintln!(
                    "skipped-fuel\t{i}\t{}\t(steps={} subst={})",
                    decls[i].name, report.fuel_used[i], report.subst_used[i]
                );
            }
            _ => {}
        }
    }
    if let Some(top_n) = print_slow {
        let mut ranked: Vec<(u64, u64, usize)> = report
            .fuel_used
            .iter()
            .copied()
            .zip(report.elapsed_us.iter().copied())
            .enumerate()
            .filter(|(_, (f, us))| *f > 0 || *us > 0)
            .map(|(i, (f, us))| (us, f, i))
            .collect();
        ranked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
        for (us, used, i) in ranked.into_iter().take(top_n) {
            let su = report.subst_used[i];
            eprintln!("slow\t{:.1}ms\tfuel={used}\tsubst={su}\t{i}\t{}", (us as f64) / 1000.0, decls[i].name);
        }
    }

    println!(
        "k0-check {path}: {} decls, {} verified, {} axioms, {} skipped-fuel, {} skipped-dep, {} rejected",
        decls.len(),
        report.verified_count(),
        axioms,
        report.skipped_fuel_count(),
        report.skipped_dep_count(),
        report.rejected_count(),
    );

    let ok = if strict {
        report.verified_count() == decls.len()
    } else {
        report.rejected_count() == 0
    };
    if !ok {
        process::exit(1);
    }
}

fn die(msg: &str) -> ! {
    eprintln!("k0-check: {msg}");
    process::exit(2);
}
