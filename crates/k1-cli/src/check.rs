use heather_k1::hash::HashSet;
use super::{Args, Failures, Workspace, check_output, files, ms, project::{self, Work}, publish_wire};
use heather_k1::wire;
use heather_trace as trace;
use std::{collections::BTreeMap, fs, path::Path, time::Instant};

/// Declarations, and the files they are in.
#[derive(Default)]
struct Count { declarations: usize, files: usize }

/// So many warnings are shown.
const WARNINGS: usize = 10;

fn number(n: usize, what: &str) -> String { format!("{n} {what}{}", if n == 1 { "" } else { "s" }) }

pub fn run(args: &Args, out: Option<&str>) -> Result<(), String> { measured(args, || check(args, out)) }

/// Do the work of a command, and say where the time went if `--timings` or `--profile` asks for it.
pub fn measured(args: &Args, work: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    let profile = args.get("--profile");
    if profile.is_some() || args.has("--timings") {
        trace::start()
    }
    let job = trace::job("main", String::new);
    let result = work();
    drop(job);
    let jobs = trace::take();
    if args.has("--timings") {
        phases(&jobs)
    }
    if let Some(path) = profile {
        fs::write(path, trace::json(&jobs)).map_err(|e| format!("{path}: {e}"))?
    }
    result
}

fn check(args: &Args, out: Option<&str>) -> Result<(), String> {
    let start = Instant::now();
    let work = project::work(args)?;
    let paths: Vec<_> = work.iter().flat_map(|work| &work.files).cloned().collect();
    if out.is_some() && paths.len() != 1 {
        return Err("--wire-out requires exactly one input file".into());
    }
    let cache = args.get("--cache").map(Path::new);
    // Shared by all files that are in no project.
    let workspace = Workspace::new(cache, None)?;
    let cached = cache.is_some() || work.iter().any(|work| work.project.is_some());
    let mut seen = HashSet::default();
    let mut axioms = Vec::new();
    let (mut own, mut library) = (Count::default(), Count::default());
    let (mut hits, mut misses) = (0, 0);
    let mut failed = Failures::default();
    let (mut warned, mut shown) = (0, Vec::new());
    let json = args.has("--json");
    // Within a project a file has one name, so its files are checked
    // together. Each list has imports before their users.
    let reading = trace::phase("read files");
    let mut graphs: Vec<(&Work, Vec<files::Source>)> = Vec::new();
    for work in &work { graphs.push((work, work.sources()?)) }
    drop(reading);
    if let Some(name) = args.get("--watch") {
        let [path] = &paths[..] else { return Err("--watch requires exactly one input file".into()) };
        let full = |path: &Path| path.canonicalize().map_err(|e| format!("{}: {e}", path.display()));
        let wanted = full(path.as_ref())?;
        let file = graphs.iter().flat_map(|g| &g.1).find(|f| full(&f.path).is_ok_and(|p| p == wanted))
            .ok_or("--watch: the input is not among the files read")?;
        if args.get("--profile").is_none() { return Err("--watch requires --profile".into()) }
        trace::watch(&file.name, name)
    }
    for (work, files) in graphs {
        // Only these have warnings, and not what they import.
        let named: Vec<_> = work.files.iter().filter_map(|file| Path::new(file).canonicalize().ok()).collect();
        let path = &work.files[0];
        let kept = work.cache().filter(|_| cache.is_none()).map(|dir| Workspace::new(None, Some(dir))).transpose()?;
        let workspace = kept.as_ref().unwrap_or(&workspace);
        if let Some(out) = out {
            check_output(out, files.iter().map(|f| f.path.as_path()))?
        }
        let building = trace::phase("build");
        // Only linking needs the declarations of files that did not change.
        let build = workspace.check(&files, out.is_some())?;
        drop(building);
        let build = match build {
            Ok(build) => build,
            // The files of the other projects are still checked.
            Err(found) => { failed.join(found); continue }
        };
        if args.has("--timings") {
            timings(&build)
        }
        for file in &files {
            if seen.insert(file.path.clone()) {
                if cached {
                    if build.checked.contains(&file.name) {
                        misses += 1
                    } else {
                        hits += 1
                    }
                }
                let declared = &build.declared[&file.name];
                let count = if work.roots.in_library(&file.path) { &mut library } else { &mut own };
                count.declarations += declared.count;
                count.files += 1;
                axioms.extend(declared.axioms.iter().cloned());
                let found = build.warnings.get(&file.name).map_or(&[][..], Vec::as_slice);
                if !found.is_empty() && file.path.canonicalize().is_ok_and(|path| named.contains(&path)) {
                    let label = file.path.to_string_lossy();
                    warned += found.len();
                    shown.extend(found.iter().take(WARNINGS - shown.len()).map(|w| files::warning(&label, &file.text, w)));
                }
            }
        }
        if let Some(out) = out
            && (!args.has("--deny-axioms") || axioms.is_empty())
        {
            let linked = build
                .link(files.iter().map(|f| f.name.as_str()))
                .map_err(|e| format!("{path}: linking failed: {e}"))?;
            let bytes = wire::encode(&linked.decls)
                .map_err(|e| format!("{path}: wire encoding failed: {e:?}"))?;
            publish_wire(Path::new(out), &bytes).map_err(|e| format!("{out}: {e}"))?;
            if !json {
                println!("wrote {out} ({} bytes)", bytes.len())
            }
        }
    }
    for warning in &shown { eprintln!("{warning}") }
    if warned > shown.len() { eprintln!("and {} more of these warnings", warned - shown.len()) }
    if !failed.is_empty() { return Err(failed.report()) }
    let files = seen.len();
    let count = own.declarations + library.declarations;
    if json {
        println!(
            r#"{{"checked_decls":{count},"files":{files},"cache_hits":{hits},"cache_misses":{misses},"axioms":{},"elapsed_ms":{:.3}}}"#,
            axioms.len(),
            ms(start)
        );
    } else {
        let label = match (&work[..], &paths[..]) {
            ([Work { project: Some(project), .. }], _) if args.paths.is_empty() => project.name.clone(),
            (_, [path]) => path.clone(),
            _ => format!("{} inputs", paths.len()),
        };
        let of_library = if library.files == 0 { String::new() } else {
            format!(", and {} in {} of the library", library.declarations, number(library.files, "file"))
        };
        println!(
            "{label}: checked {} in {}{of_library} ({:.2} ms)",
            number(own.declarations, "declaration"), number(own.files, "file"),
            ms(start)
        );
        if cached {
            println!("cache: {hits} hits, {misses} misses")
        }
        if !axioms.is_empty() {
            println!("axioms: {}", axioms.join(", "))
        }
    }
    if args.has("--deny-axioms") && !axioms.is_empty() {
        return Err(format!(
            "--deny-axioms: forbidden axioms: {}",
            axioms.join(", ")
        ));
    }
    Ok(())
}

/// The time of all threads by phase. The main thread waits while others
/// build, so only what it does alone counts.
fn phases(jobs: &[trace::Job]) {
    let mut own: BTreeMap<String, f64> = BTreeMap::new();
    for p in jobs.iter().flat_map(|j| &j.phases).filter(|p| p.name != "build") {
        // What is done twice is worth a line however short it is, with all
        // that happens in it. `scripts/test` looks for the first two of these.
        if ["start over", "not kept", "check again on one core", "question"].contains(&p.name) {
            eprintln!("{:9.2} s  {} {}, in all", p.total as f64 / 1e9, p.name, p.detail)
        }
        let name = if p.name == "tactic" { p.detail.clone() } else { format!("{} {}", p.name, p.detail) };
        *own.entry(name).or_default() += p.own as f64 / 1e9;
    }
    let mut own: Vec<_> = own.into_iter().collect();
    own.sort_by(|a, b| b.1.total_cmp(&a.1));
    for (name, time) in own.iter().filter(|p| p.1 >= 0.01) {
        eprintln!("{time:9.2} s  {name}")
    }
}

/// What a build spent its time on. Written to standard error, so that the
/// summary can still be read by a program.
fn timings(build: &heather_k1_modules::Build) {
    let mut slowest: Vec<_> = build.times.iter().collect();
    slowest.sort_by_key(|(name, time)| (std::cmp::Reverse(**time), *name));
    let total: f64 = slowest.iter().map(|(_, time)| time.as_secs_f64()).sum();
    eprintln!("{total:.2} s over {} modules, of which the slowest are", slowest.len());
    for (name, time) in slowest.iter().take(15) {
        eprintln!("{:9.2} s  {name}", time.as_secs_f64())
    }
    let (time, chain) = build.longest_chain();
    eprintln!("{:.2} s in the longest chain of imports, of which", time.as_secs_f64());
    for name in chain {
        let own = build.times[name].as_secs_f64();
        if own * 50.0 >= time.as_secs_f64() {
            eprintln!("{own:9.2} s  {name}")
        }
    }
}
