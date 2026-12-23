#![forbid(unsafe_code)]
//! Time programs of growing size. Writes JSON for `scripts/perf`, which
//! shows it. Each case doubles until it takes `--limit` milliseconds, or
//! until Heather refuses it.
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Error, hash::HashMap, wire};
use heather_k1_bench::{CASES, Case, library::{LIMITS, load, statements}};
use heather_k1_modules::{Build, build_files, files};
use heather_syntax_v2::parse_file;
use heather_trace as trace;
use std::{fmt::Write, fs, path::{Path, PathBuf}, time::Instant};

/// Doublings of the first size. A size of thousands says enough about most.
const SIZES: u32 = 14;
/// Steps for one declaration in the small kernel.
const SMALL: u64 = 20_000_000;
/// Files in the largest project.
const FILES: usize = 512;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let after = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1));
    let limit = after("--limit").map_or(100, |x| x.parse().expect("milliseconds")) * 1_000_000;
    let only = after("--only").map_or("", String::as_str);
    trace::start();
    let out = heather_k1::nesting::deep(|| {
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
    });
    print!("{out}");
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
