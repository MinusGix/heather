//! Minimal standalone `.k0` checker CLI (zero dependencies outside `std`).
//!
//! Usage:
//!   k0-check [--fuel N] [--subst-limit N] [--max-level N] [--allow-axioms] [--lenient]
//!            [--parallel] [--jobs N] [--progress] [--print-verified] [--print-slow N]
//!            [--print-roots N] [--print-statement NAME]... [--verdicts]
//!            [--emit-bin <file.k0b>] <file.k0>
//!
//! Exit status 0 means every declaration in the file was verified: none
//! rejected, none skipped for fuel or for a skipped dependency, and none
//! admitted without a body unless `--allow-axioms` was given. A file with no
//! declarations is an error. `--lenient` restores the older rule, under which
//! only a rejection fails the run; `--strict` is accepted and changes nothing.
//!
//! Exit status 1: a declaration was not verified. 2: the file or the command
//! line was not understood.
//!
//! `--verdicts` prints one `verdict\t<index>\t<class>\t<name>` line per
//! declaration on stdout, `<class>` being `verified`, `axiom`, `skipped-fuel`,
//! `skipped-dep` or `rejected`; `k0_lean --verdicts` prints the same lines, so
//! the two checkers can be compared declaration by declaration.
//! `--print-roots N` is a preview: it prints the last `N` declarations with
//! their types cut to a bounded depth and width, not the full statements.
//! `--print-statement NAME` prints the whole type of the declaration `NAME`
//! as the certificate states it, with its verdict. The exporter that wrote
//! the certificate is not verified, so this is how a reader confirms that
//! the statement the checker accepted is the one they meant. Shared subterms
//! are written out wherever they occur; output past 16 MiB is cut, and the
//! line says so.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process;

use heather_core_kernel::check::{
    CheckConfig, DeclStatus, check_env_with_subst_limit, check_wire_parallel,
};
use heather_core_kernel::wire::{decode_wire, encode_bin};

fn main() {
    let mut args = env::args().skip(1);
    let mut fuel: u64 = 5_000_000;
    let mut subst_limit = heather_core_kernel::reduce::MAX_SUBST_FUEL;
    let mut max_level: Option<u64> = None;
    let mut allow_axioms = false;
    let mut lenient = false;
    let mut parallel = false;
    let mut jobs: usize = 4;
    let mut progress = false;
    let mut print_verified = false;
    let mut print_slow: Option<usize> = None;
    let mut print_roots: Option<usize> = None;
    let mut print_statements: Vec<String> = Vec::new();
    let mut verdicts = false;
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
            "--strict" => {}
            "--lenient" => lenient = true,
            "--parallel" => parallel = true,
            "--jobs" => {
                let v = args.next().unwrap_or_else(|| die("expected value after --jobs"));
                let n: usize = v.parse().unwrap_or_else(|_| die("invalid integer for --jobs"));
                if n == 0 {
                    die("--jobs must be >= 1");
                }
                jobs = n;
            }
            "--progress" => progress = true,
            "--print-verified" => print_verified = true,
            "--print-slow" => {
                let v = args.next().unwrap_or_else(|| die("expected count after --print-slow"));
                let n: usize = v.parse().unwrap_or_else(|_| die("invalid integer for --print-slow"));
                print_slow = Some(n);
            }
            "--print-statement" => {
                print_statements.push(args.next().unwrap_or_else(|| die("expected a declaration name after --print-statement")));
            }
            "--print-roots" => {
                let v = args.next().unwrap_or_else(|| die("expected count after --print-roots"));
                let n: usize = v.parse().unwrap_or_else(|_| die("invalid integer for --print-roots"));
                print_roots = Some(n);
            }
            "--verdicts" => verdicts = true,
            "--emit-bin" => {
                let p = args.next().unwrap_or_else(|| die("expected path after --emit-bin"));
                emit_bin = Some(p);
            }
            "-h" | "--help" => {
                eprintln!(
                    "usage: k0-check [--fuel N] [--subst-limit N] [--max-level N] [--allow-axioms] [--lenient] [--parallel] [--jobs N] [--progress] [--print-verified] [--print-slow N] [--print-roots N] [--print-statement NAME]... [--verdicts] [--emit-bin <file.k0b>] <file.k0>\n\nexit 0: every declaration verified (with --allow-axioms, bodyless ones are admitted);\nexit 1: a declaration was rejected or skipped; exit 2: unreadable input.\n--lenient: only a rejection fails the run."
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
    let prog = decode_wire(&text).unwrap_or_else(|e| die(&format!("decode `{path}`: {e}")));
    if prog.decls.is_empty() {
        die(&format!("`{path}` declares nothing; an empty certificate verifies nothing"));
    }
    let statement_ids: Vec<usize> = print_statements
        .iter()
        .map(|name| {
            prog.decls
                .iter()
                .position(|d| d.name == *name)
                .unwrap_or_else(|| die(&format!("`{path}` has no declaration named `{name}`")))
        })
        .collect();

    if let Some(bin_path) = emit_bin {
        let decls = prog.materialize();
        let bytes = encode_bin(&decls, fuel, allow_axioms);
        fs::write(&bin_path, &bytes).unwrap_or_else(|e| die(&format!("write `{bin_path}`: {e}")));
        eprintln!("k0-check: wrote {} bytes to `{bin_path}`", bytes.len());
        return;
    }

    let cfg = CheckConfig {
        fuel_per_decl: fuel,
        allow_axioms,
        max_level,
    };
    let report = if parallel || progress {
        let j = if parallel { jobs } else { 1 };
        check_wire_parallel(&prog, cfg, subst_limit, j, progress)
    } else {
        let decls = prog.materialize();
        check_env_with_subst_limit(&decls, cfg, subst_limit)
    };

    let axioms = report
        .statuses
        .iter()
        .filter(|s| matches!(s, DeclStatus::Axiom))
        .count();

    if verdicts {
        for (i, st) in report.statuses.iter().enumerate() {
            println!("verdict\t{i}\t{}\t{}", status_class(st), prog.decls[i].name);
        }
    }
    if print_verified {
        for (i, st) in report.statuses.iter().enumerate() {
            if matches!(st, DeclStatus::Verified) {
                println!("ok\t{i}\t{}", prog.decls[i].name);
            }
        }
    }
    if let Some(root_n) = print_roots {
        let total = prog.decls.len();
        let start = total.saturating_sub(root_n);
        for i in start..total {
            let status_tag = status_class(&report.statuses[i]);
            let ty_str = prog.format_decl_type(i, 12, 240);
            println!("root\t{i}\t{status_tag}\t{}\t: {ty_str}", prog.decls[i].name);
        }
    }
    for &i in &statement_ids {
        const STATEMENT_CAP: usize = 16 << 20;
        let ty = prog.format_decl_type(i, usize::MAX, STATEMENT_CAP);
        let cut = if ty.len() >= STATEMENT_CAP { "\tcut at 16 MiB" } else { "" };
        println!("statement\t{i}\t{}\t{}{cut}", status_class(&report.statuses[i]), prog.decls[i].name);
        println!("{ty}");
    }
    for (i, st) in report.statuses.iter().enumerate() {
        match st {
            DeclStatus::Rejected(err) => {
                eprintln!("rejected\t{i}\t{}\t{err}", prog.decls[i].name);
            }
            DeclStatus::SkippedFuel => {
                eprintln!(
                    "skipped-fuel\t{i}\t{}\t(steps={} subst={})",
                    prog.decls[i].name, report.fuel_used[i], report.subst_used[i]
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
            eprintln!(
                "slow\t{:.1}ms\tfuel={used}\tsubst={su}\t{i}\t{}",
                (us as f64) / 1000.0,
                prog.decls[i].name
            );
        }
    }

    println!(
        "k0-check {path}: {} decls, {} verified, {} axioms, {} skipped-fuel, {} skipped-dep, {} rejected",
        prog.decls.len(),
        report.verified_count(),
        axioms,
        report.skipped_fuel_count(),
        report.skipped_dep_count(),
        report.rejected_count(),
    );

    let ok = if lenient {
        report.rejected_count() == 0
    } else {
        // `Axiom` is reported only when `--allow-axioms` admitted it; without
        // the flag a bodyless declaration is a rejection.
        report.verified_count() + axioms == prog.decls.len()
    };
    if !ok {
        process::exit(1);
    }
}

fn status_class(st: &DeclStatus) -> &'static str {
    match st {
        DeclStatus::Verified => "verified",
        DeclStatus::Axiom => "axiom",
        DeclStatus::SkippedFuel => "skipped-fuel",
        DeclStatus::SkippedDependsOn(_) => "skipped-dep",
        DeclStatus::Rejected(_) => "rejected",
    }
}

fn die(msg: &str) -> ! {
    eprintln!("k0-check: {msg}");
    process::exit(2);
}
