#![forbid(unsafe_code)]
//! Time programs of growing size.
//!
//! Default mode (no `--suite` / `--table`) writes JSON for `scripts/perf`,
//! timing `CASES` and `PROJECTS`.
//!
//! Fast scaling & cost-per-unit mode:
//!   heather-k1-bench --suite micro,scale,projects --table [--limit MS] [--only PAT] [--cache DIR]
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Error, hash::HashMap, wire};
use heather_k1_bench::{
    CASES, Case,
    library::{LIMITS, load, statements},
    micro::{self, MicroSeries},
    scale::{self, Phases, ProjectSeries, ScaleSeries},
};
use heather_k1_modules::{Build, build_files, files};
use heather_syntax_v2::parse_file;
use heather_trace as trace;
use std::{
    fmt::Write,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

/// Doublings of the first size. A size of thousands says enough about most.
const SIZES: u32 = 14;
/// Steps for one declaration in the small kernel.
const SMALL: u64 = 20_000_000;
/// Files in the largest project.
const FILES: usize = 512;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let after = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1));
    let has = |flag: &str| args.iter().any(|a| a == flag);

    let suite_arg = after("--suite").map(String::as_str);
    let table = has("--table");
    let only = after("--only").map_or("", String::as_str);
    let cache = after("--cache").map_or_else(scale::default_cache_dir, PathBuf::from);
    let default_limit = if suite_arg.is_some() || table { 150 } else { 100 };
    let limit = after("--limit").map_or(default_limit, |x| x.parse().expect("milliseconds")) * 1_000_000;

    trace::start();

    if suite_arg.is_none() && !table {
        // Legacy `scripts/perf` mode: exact JSON schema for `CASES` and `PROJECTS`.
        let out = heather_k1::nesting::deep(|| run_legacy_json(only, limit));
        print!("{out}");
        return;
    }

    let selected = parse_suites(suite_arg.unwrap_or("micro,scale,projects"));
    let out = heather_k1::nesting::deep(|| {
        let micro_res = if selected.micro { micro::run_all(only, limit) } else { vec![] };
        let scale_res = if selected.scale {
            scale::run_cases(only, limit, &cache).unwrap_or_else(|e| panic!("scale suite failed: {e}"))
        } else {
            vec![]
        };
        let proj_res = if selected.projects {
            scale::run_projects(only, limit).unwrap_or_else(|e| panic!("projects suite failed: {e}"))
        } else {
            vec![]
        };
        let legacy_json = if selected.core { Some(run_legacy_json(only, limit)) } else { None };
        if table {
            format_tables(&micro_res, &scale_res, &proj_res)
        } else {
            format_suite_json(&micro_res, &scale_res, &proj_res, legacy_json.as_deref())
        }
    });
    print!("{out}");
}

struct Suites {
    micro: bool,
    scale: bool,
    projects: bool,
    core: bool,
}

fn parse_suites(spec: &str) -> Suites {
    let mut s = Suites { micro: false, scale: false, projects: false, core: false };
    for part in spec.split(',').map(str::trim).filter(|p| !p.is_empty()) {
        match part {
            "micro" => s.micro = true,
            "scale" => s.scale = true,
            "projects" => s.projects = true,
            "core" => s.core = true,
            "all" => {
                s.micro = true;
                s.scale = true;
                s.projects = true;
                s.core = true;
            }
            other => panic!("unknown --suite `{other}` (expected micro, scale, projects, core, all)"),
        }
    }
    s
}

fn run_legacy_json(only: &str, limit: u64) -> String {
    // Loading the library is most of the work of some cases, so share it.
    let mut libraries: HashMap<&str, (Vec<Decl>, Vec<u8>)> = HashMap::default();
    let mut cases = vec![];
    for case in CASES.iter().filter(|c| c.name.contains(only)) {
        if !case.import.is_empty() && !libraries.contains_key(case.import) {
            let decls = load(case.import).1;
            let known = statements(&decls);
            libraries.insert(case.import, (decls, known));
        }
        cases.push(slope(case, libraries.get(case.import).map(|l| l.1.as_slice()), limit));
    }
    let projects: Vec<_> = PROJECTS.iter().filter(|p| p.0.contains(only)).map(|p| project(p, limit)).collect();
    format!("{{\"cases\":[\n{}\n],\"projects\":[\n{}\n]}}\n", cases.join(",\n"), projects.join(",\n"))
}

fn fmt_time(ns: u64) -> String {
    if ns >= 1_000_000_000 {
        format!("{:.2} s", ns as f64 / 1e9)
    } else if ns >= 1_000_000 {
        format!("{:.1} ms", ns as f64 / 1e6)
    } else if ns >= 1_000 {
        format!("{:.1} us", ns as f64 / 1e3)
    } else {
        format!("{ns} ns")
    }
}

fn fmt_opt(v: Option<f64>, prec: usize) -> String {
    match v {
        Some(x) => format!("{x:.prec$}"),
        None => "-".into(),
    }
}

fn format_tables(micros: &[MicroSeries], scales: &[ScaleSeries], projects: &[ProjectSeries]) -> String {
    let mut out = String::new();
    if !micros.is_empty() {
        writeln!(out, "=== SUBSYSTEM MICROBENCHMARKS (pure Rust, zero stdlib startup) ===").unwrap();
        writeln!(
            out,
            "{:<32} {:>6} {:>9} {:>10} {:>8} {:>8} {:>6}  flags",
            "benchmark", "max_n", "time", "us/unit", "B/unit", "MB/s", "slope"
        )
        .unwrap();
        writeln!(out, "{}", "-".repeat(98)).unwrap();
        for s in micros {
            let (max_n, time) = s
                .points
                .last()
                .map_or((0, "-".into()), |p| (p.n, fmt_time(p.best_ns)));
            writeln!(
                out,
                "{:<32} {:>6} {:>9} {:>10} {:>8} {:>8} {:>6}  {}",
                s.name,
                max_n,
                time,
                fmt_opt(s.us_per_unit(), 2),
                fmt_opt(s.bytes_per_unit(), 0),
                fmt_opt(s.throughput_mb_s(), 1),
                fmt_opt(s.slope(), 2),
                s.flags().join(","),
            )
            .unwrap();
            if let Some((n, why)) = &s.stopped {
                let brief = why.lines().next().unwrap_or(why);
                writeln!(out, "  stopped at n={n}: {brief}").unwrap();
            }
        }
        writeln!(out).unwrap();
    }

    if !scales.is_empty() {
        writeln!(out, "=== END-TO-END SCALING & COST-PER-UNIT ===").unwrap();
        writeln!(
            out,
            "{:<32} {:>5} {:>8} {:>7} {:>8} {:>8} {:>6} {:>12} {:>6}  flags",
            "case", "max_n", "work", "imp_ms", "us/n", "steps/n", "B/n", "top_phase", "slope"
        )
        .unwrap();
        writeln!(out, "{}", "-".repeat(114)).unwrap();
        for s in scales {
            if let Some(p) = s.points.last() {
                let (top_name, top_pct) = p.phases.top_work_phase();
                let top = format!("{top_name} {top_pct:.0}%");
                writeln!(
                    out,
                    "{:<32} {:>5} {:>8} {:>7.1} {:>8} {:>8} {:>6} {:>12} {:>6}  {}",
                    s.name,
                    p.n,
                    fmt_time(p.work_ns),
                    p.import_ns as f64 / 1e6,
                    fmt_opt(s.us_per_unit(), 1),
                    fmt_opt(s.steps_per_unit(), 0),
                    fmt_opt(s.bytes_per_unit(), 0),
                    top,
                    fmt_opt(s.slope(), 2),
                    s.flags().join(","),
                )
                .unwrap();
            } else {
                writeln!(
                    out,
                    "{:<32} {:>5} {:>8} {:>7} {:>8} {:>8} {:>6} {:>12} {:>6}  {}",
                    s.name, "-", "-", "-", "-", "-", "-", "-", "-", s.flags().join(",")
                )
                .unwrap();
            }
            if let Some((n, why)) = &s.stopped {
                let brief = why.lines().next().unwrap_or(why);
                writeln!(out, "  stopped at n={n}: {brief}").unwrap();
            }
        }
        writeln!(out).unwrap();
    }

    if !projects.is_empty() {
        writeln!(out, "=== MULTI-MODULE ARCHITECTURE & CACHE SCALING ===").unwrap();
        writeln!(
            out,
            "{:<30} {:>5} {:>8} {:>8} {:>8} {:>6} {:>6} {:>6} {:>7} {:>6}  flags",
            "project", "max_M", "cold", "warm", "root_ed", "plan%", "load%", "wrt%", "KB/M", "slope"
        )
        .unwrap();
        writeln!(out, "{}", "-".repeat(108)).unwrap();
        for p in projects {
            if let Some(last) = p.points.last() {
                let cpu = last.phases.cpu_total().max(1) as f64;
                let plan_pct = 100.0 * (last.phases.plan_imports + last.phases.index_imports) as f64 / cpu;
                let load_pct = 100.0
                    * (last.phases.load_imports + last.phases.compare_imports + last.phases.kernel_imports) as f64
                    / cpu;
                let wrt_pct = 100.0 * last.phases.write_cache as f64 / cpu;
                let kb_per_m = (last.cache_bytes as f64 / 1024.0) / last.n.max(1) as f64;
                writeln!(
                    out,
                    "{:<30} {:>5} {:>8} {:>8} {:>8} {:>5.1}% {:>5.1}% {:>5.1}% {:>7.1} {:>6}  {}",
                    p.name,
                    last.n,
                    fmt_time(last.cold_ns),
                    fmt_time(last.warm_ns),
                    fmt_time(last.edit_root_ns),
                    plan_pct,
                    load_pct,
                    wrt_pct,
                    kb_per_m,
                    fmt_opt(p.cold_slope(), 2),
                    p.flags().join(","),
                )
                .unwrap();
            }
        }
        writeln!(out).unwrap();
    }
    out
}

fn json_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.4}"),
        _ => "null".into(),
    }
}

fn json_phases(p: &Phases) -> String {
    format!(
        "{{\"parse\":{},\"plan_imports\":{},\"load_imports\":{},\"index_imports\":{},\"compare_imports\":{},\"kernel_imports\":{},\"elaborate\":{},\"tactic\":{},\"copy_tactics\":{},\"export\":{},\"kernel_decls\":{},\"write_cache\":{},\"other\":{}}}",
        p.parse, p.plan_imports, p.load_imports, p.index_imports, p.compare_imports,
        p.kernel_imports, p.elaborate, p.tactic, p.copy_tactics, p.export, p.kernel_decls,
        p.write_cache, p.other
    )
}

fn format_suite_json(
    micros: &[MicroSeries],
    scales: &[ScaleSeries],
    projects: &[ProjectSeries],
    legacy: Option<&str>,
) -> String {
    let micro_rows: Vec<String> = micros
        .iter()
        .map(|s| {
            let pts: Vec<String> = s
                .points
                .iter()
                .map(|p| format!("{{\"n\":{},\"ns\":{},\"steps\":{},\"bytes\":{}}}", p.n, p.best_ns, p.steps, p.bytes))
                .collect();
            let stopped = s.stopped.as_ref().map_or("null".into(), |(n, why)| format!("[{n},{}]", text(why)));
            let flags: Vec<String> = s.flags().into_iter().map(text).collect();
            format!(
                "{{\"name\":{},\"bucket\":{},\"unit\":{},\"slope\":{},\"us_per_unit\":{},\"bytes_per_unit\":{},\"flags\":[{}],\"stopped\":{stopped},\"points\":[{}]}}",
                text(s.name), text(s.bucket), text(s.unit), json_opt_f64(s.slope()),
                json_opt_f64(s.us_per_unit()), json_opt_f64(s.bytes_per_unit()),
                flags.join(","), pts.join(",")
            )
        })
        .collect();
    let scale_rows: Vec<String> = scales
        .iter()
        .map(|s| {
            let pts: Vec<String> = s
                .points
                .iter()
                .map(|p| {
                    format!(
                        "{{\"n\":{},\"work_ns\":{},\"import_ns\":{},\"elab_steps\":{},\"kernel_steps\":{},\"source_bytes\":{},\"out_bytes\":{},\"phases\":{}}}",
                        p.n, p.work_ns, p.import_ns, p.elab_steps, p.kernel_steps, p.source_bytes, p.out_bytes, json_phases(&p.phases)
                    )
                })
                .collect();
            let stopped = s.stopped.as_ref().map_or("null".into(), |(n, why)| format!("[{n},{}]", text(why)));
            let flags: Vec<String> = s.flags().into_iter().map(text).collect();
            format!(
                "{{\"name\":{},\"bucket\":{},\"unit\":{},\"slope\":{},\"us_per_unit\":{},\"steps_per_unit\":{},\"bytes_per_unit\":{},\"flags\":[{}],\"stopped\":{stopped},\"points\":[{}]}}",
                text(s.name), text(s.bucket), text(s.unit), json_opt_f64(s.slope()),
                json_opt_f64(s.us_per_unit()), json_opt_f64(s.steps_per_unit()), json_opt_f64(s.bytes_per_unit()),
                flags.join(","), pts.join(",")
            )
        })
        .collect();
    let proj_rows: Vec<String> = projects
        .iter()
        .map(|s| {
            let pts: Vec<String> = s
                .points
                .iter()
                .map(|p| {
                    format!(
                        "{{\"n\":{},\"cold_ns\":{},\"warm_ns\":{},\"edit_leaf_ns\":{},\"edit_root_ns\":{},\"cache_bytes\":{},\"phases\":{}}}",
                        p.n, p.cold_ns, p.warm_ns, p.edit_leaf_ns, p.edit_root_ns, p.cache_bytes, json_phases(&p.phases)
                    )
                })
                .collect();
            let flags: Vec<String> = s.flags().into_iter().map(text).collect();
            format!(
                "{{\"name\":{},\"cold_slope\":{},\"flags\":[{}],\"points\":[{}]}}",
                text(s.name), json_opt_f64(s.cold_slope()), flags.join(","), pts.join(",")
            )
        })
        .collect();
    let core_field = legacy.map_or("null".into(), |j| j.trim().to_owned());
    format!(
        "{{\"micro\":[\n{}\n],\"scale\":[\n{}\n],\"projects\":[\n{}\n],\"core\":{core_field}}}\n",
        micro_rows.join(",\n"),
        scale_rows.join(",\n"),
        proj_rows.join(",\n"),
    )
}

fn text(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => { out.push('\\'); out.push(c) }
            c if c < ' ' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out + "\""
}

const PARTS: [&str; 6] = ["parse", "elaborate", "tactic", "kernel", "write", "small"];

fn slope(case: &Case, known: Option<&[u8]>, limit: u64) -> String {
    let mut env = known.map_or_else(Env::default, |bytes| wire::replay(bytes, LIMITS).unwrap());
    let mut module = if case.import.is_empty() { Module::with_interning(true) } else { load(case.import).0 };
    let mut points = vec![];
    let mut stopped = String::from("null");
    let mut serial = 0;
    'sizes: for k in 0..SIZES {
        let n = case.size << k;
        let (mut best, mut steps, mut sizes) = ([u64::MAX; 6], [0; 3], [0; 2]);
        let start = Instant::now();
        // The fastest of several runs is the one with the least noise.
        for run in 0.. {
            serial += 1;
            let source = format!("namespace Run{serial} {{\n{}\n}}", (case.source)(n));
            match measure(&mut module, &mut env, &source) {
                Err(why) => {
                    if run == 0 { stopped = format!("[{n},{}]", text(&why)) }
                    break 'sizes
                }
                Ok((times, counts, bytes)) => {
                    for (a, b) in best.iter_mut().zip(times) { *a = b.min(*a) }
                    (steps, sizes) = (counts, [source.len(), bytes]);
                }
            }
            if run >= 2 && start.elapsed().as_millis() >= 10 || start.elapsed().as_nanos() as u64 > 3 * limit { break }
        }
        points.push(format!("{{\"n\":{n},{},\"steps\":{steps:?},\"source\":{},\"bytes\":{}}}",
            PARTS.iter().zip(best).map(|(p, t)| match t { u64::MAX => format!("\"{p}\":null"), _ => format!("\"{p}\":{t}") }).collect::<Vec<_>>().join(","),
            sizes[0], sizes[1]));
        if best[..5].iter().sum::<u64>() > limit { break }
    }
    eprintln!("{}: {} sizes{}", case.name, points.len(), if stopped == "null" { "" } else { ", then refused" });
    format!("{{\"name\":{},\"issue\":{},\"stopped\":{stopped},\"points\":[{}]}}", text(case.name),
        case.issue.map_or("null".into(), |i| text(i.0)), points.join(","))
}

type Measured = ([u64; 6], [u64; 3], usize);
fn measure(module: &mut Module, env: &mut Env, source: &str) -> Result<Measured, String> {
    trace::take();
    let (before, first, mut batch) = (module.steps(), module.len(), vec![]);
    let decls = {
        let _job = trace::job("case", String::new);
        let parsing = trace::phase("parse");
        let ast = parse_file(source);
        drop(parsing);
        if let Some(e) = ast.errors.first() { return Err(e.describe(source)) }
        module.extend_with(&ast, |d| batch.push(d)).map_err(|e| e.message)?;
        let _writing = trace::phase("write");
        module.reference_batch(first, &batch).map_err(|e| format!("{e:?}"))?
    };
    let bytes = {
        let _job = trace::job("case", String::new);
        let _writing = trace::phase("write");
        wire::encode(&decls).map_err(|e| format!("the file format for declarations can't hold it ({e:?})"))?.len()
    };
    let mut times = [0; 6];
    for p in trace::take().iter().flat_map(|j| &j.phases) {
        let part = match p.name { "parse" => 0, "tactic" | "copy for tactics" => 2, trace::KERNEL => 3, "write" => 4, _ => 1 };
        times[part] += p.own;
    }
    let (mut small, mut fits) = (0, true);
    let start = Instant::now();
    for d in &decls {
        let mut left = SMALL;
        let checked = if fits { env.check_metered(d, &mut left).map(drop) } else { Err(Error::Fuel) };
        small += SMALL - left;
        match checked {
            Ok(()) => { env.add(d, SMALL).map_err(|e| format!("{e:?}"))?; }
            // What it can't finish is assumed, and has no time.
            Err(Error::Fuel | Error::Depth) => {
                fits = false;
                let assumed = match d {
                    Decl::Def { univ_params, ty, .. } => Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
                    d => d.clone(),
                };
                env.add(&assumed, u64::MAX).map_err(|e| format!("{e:?}"))?;
            }
            Err(e) => return Err(format!("in the small kernel: {e:?}")),
        }
    }
    // Checking and adding do the same work.
    times[5] = if fits { start.elapsed().as_nanos() as u64 / 2 } else { u64::MAX };
    let after = module.steps();
    Ok((times, [after.0 - before.0, after.1 - before.1, small], bytes))
}

/// A project of `n` files: the text of file `i`.
type Project = (&'static str, fn(usize, usize) -> String);
/// Three declarations, one of which uses those of the import `from`.
fn body(i: usize, from: Option<usize>) -> String {
    let inner = from.map_or("Succ(x)".into(), |j| format!("f{j}(Succ(x))"));
    format!("fn f{i}(x: Nat) → Nat {{ {inner} }}\nstruct R{i} {{ a: Nat, b: a == a }}\ntheorem t{i}(x: Nat): f{i}(x) == f{i}(x) {{ Refl() }}\n")
}
const PROJECTS: &[Project] = &[
    ("files in a chain", |i, _| match i {
        0 => body(0, None),
        _ => format!("import m{};\n{}", i - 1, body(i, Some(i - 1))),
    }),
    ("files side by side", |i, _| match i {
        0 => body(0, None),
        _ => format!("import m0;\n{}", body(i, Some(0))),
    }),
    ("a file that imports all", |i, n| match i {
        0 => body(0, None),
        _ if i + 1 == n => format!("{}{}", (1..i).map(|j| format!("import m{j};\n")).collect::<String>(), body(i, Some(i - 1))),
        _ => format!("import m0;\n{}", body(i, Some(0))),
    }),
];

/// Everything new, nothing new, and a new declaration at either end.
fn project((name, file): &Project, limit: u64) -> String {
    let dir = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/perf/projects")).join(std::process::id().to_string());
    let mut points = vec![];
    let mut n = 8;
    while n <= FILES {
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        for i in 0..n { fs::write(dir.join(format!("m{i}.hthr")), file(i, n)).unwrap() }
        let run = || -> (u64, Build) {
            let start = Instant::now();
            let all = every_file(&dir, n);
            let build = build_files(&dir.join("cache"), &all).unwrap();
            (start.elapsed().as_nanos() as u64, build)
        };
        let (cold, _) = run();
        let warm = run().0.min(run().0);
        let edit = |i: usize| {
            fs::write(dir.join(format!("m{i}.hthr")), file(i, n) + "fn extra(x: Nat) → Nat { x }\n").unwrap();
            let (time, build) = run();
            assert!(!build.checked.is_empty());
            time
        };
        let (leaf, root) = (edit(n - 1), edit(0));
        points.push(format!("{{\"n\":{n},\"cold\":{cold},\"warm\":{warm},\"edit the last\":{leaf},\"edit the first\":{root}}}"));
        if cold > 10 * limit { break }
        n *= 2;
    }
    let _ = fs::remove_dir_all(&dir);
    eprintln!("{name}: {} sizes", points.len());
    format!("{{\"name\":{},\"points\":[{}]}}", text(name), points.join(","))
}
/// What `heather check` on the directory reads. Files that nothing imports
/// are inputs too.
fn every_file(dir: &Path, n: usize) -> Vec<files::Source> {
    let paths: Vec<_> = (0..n).map(|i| dir.join(format!("m{i}.hthr"))).collect();
    files::discover_all(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>(), dir).unwrap()
}
