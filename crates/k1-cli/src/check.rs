use heather_k1::hash::HashSet;
use super::{Args, Failures, Workspace, check_output, files, ms, project::{self, Work}, publish_wire};
use heather_k1::wire;
use heather_trace as trace;
use std::{collections::BTreeMap, fs, path::Path, time::Instant};

/// Declarations, and the files they are in.
#[derive(Default)]
struct Count { declarations: usize, tests: usize, files: usize }

fn number(n: usize, what: &str) -> String { format!("{n} {what}{}", if n == 1 { "" } else { "s" }) }

pub fn run(args: &Args, out: Option<&str>) -> Result<(), String> { measured(args, || check(args, out)) }

/// Do the work of a command, and say where the time went if `--timings` or `--profile` asks for it.
pub fn measured<T>(args: &Args, work: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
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
    let mut seen_tests = HashSet::default();
    let mut axioms = Vec::new();
    let mut kernel_axioms = 0usize;
    let (mut own, mut library) = (Count::default(), Count::default());
    let (mut hits, mut misses) = (0, 0);
    let mut failed = Failures::default();
    let json = args.has("--json");
    let allow_axioms = args.has("--allow-axioms");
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
            let declared = &build.declared[&file.name];
            let count = if work.roots.in_library(&file.path) { &mut library } else { &mut own };
            if seen.insert(file.path.clone()) {
                if cached {
                    if build.checked.contains(&file.name) {
                        misses += 1
                    } else {
                        hits += 1
                    }
                }
                count.declarations += declared.count;
                count.files += 1;
                axioms.extend(declared.axioms.iter().cloned());
                kernel_axioms += build.modules.get(&file.name)
                    .map_or(declared.kernel_axioms, |seg| seg.kernel_axioms().max(declared.kernel_axioms));
            }
            if file.entry && seen_tests.insert(file.path.clone()) {
                count.tests += declared.tests;
            }
        }
        if let Some(out) = out
            && (allow_axioms || (axioms.is_empty() && kernel_axioms == 0))
        {
            let linked = build
                .link(files.iter().map(|f| f.name.as_str()))
                .map_err(|e| format!("{path}: linking failed: {e}"))?;
            let linked_axioms = linked.decls.iter().filter(|d| matches!(d, heather_k1::Decl::Axiom { .. })).count();
            if !allow_axioms && linked_axioms > 0 {
                return Err(format!(
                    "linked output contains {} kernel {}. Pass --allow-axioms to allow axioms",
                    linked_axioms,
                    if linked_axioms == 1 { "axiom" } else { "axioms" }
                ));
            }
            kernel_axioms = kernel_axioms.max(linked_axioms);
            // Check the full graph for axioms before narrowing the output.
            let linked = if let Some(name) = args.get("--only") {
                let entry = files.iter().find(|f| f.entry).ok_or("no entry module")?;
                let id = linked.symbols.iter().position(|s| s.module == entry.name && s.name == name)
                    .ok_or_else(|| format!("{path}: no declaration named `{name}` in this file"))?;
                linked.select(id as u32).map_err(|e| format!("{path}: selecting `{name}`: {e}"))?
            } else {
                linked
            };
            let bytes = wire::encode(&linked.decls)
                .map_err(|e| format!("{path}: wire encoding failed: {e:?}"))?;
            publish_wire(Path::new(out), &bytes).map_err(|e| format!("{out}: {e}"))?;
            if !json {
                println!("wrote {out} ({} bytes)", bytes.len())
            }
        }
    }
    if !failed.is_empty() { return Err(failed.report()) }
    let files = seen.len();
    let count = own.declarations + library.declarations;
    let tests = own.tests + library.tests;
    let axiom_count = kernel_axioms.max(axioms.len());
    if json {
        println!(
            r#"{{"checked_decls":{count},"files":{files},"cache_hits":{hits},"cache_misses":{misses},"axioms":{axiom_count},"elapsed_ms":{:.3},"checked_tests":{tests}}}"#,
            ms(start)
        );
    } else {
        let label = match (&work[..], &paths[..]) {
            ([Work { project: Some(project), .. }], _) if args.paths.is_empty() => project.name.clone(),
            (_, [path]) => path.clone(),
            _ => format!("{} inputs", paths.len()),
        };
        let lib_tests = if library.tests == 0 { String::new() } else {
            format!(" and {}", number(library.tests, "test"))
        };
        let of_library = if library.files == 0 { String::new() } else {
            format!(", and {}{lib_tests} in {} of the library", library.declarations, number(library.files, "file"))
        };
        let own_tests = if own.tests == 0 { String::new() } else {
            format!(" and {}", number(own.tests, "test"))
        };
        println!(
            "{label}: checked {}{own_tests} in {}{of_library} ({:.2} ms)",
            number(own.declarations, "declaration"), number(own.files, "file"),
            ms(start)
        );
        if cached {
            println!("cache: {hits} hits, {misses} misses")
        }
        if !axioms.is_empty() && kernel_axioms > axioms.len() {
            println!("axioms: {} ({kernel_axioms} in kernel)", axioms.join(", "))
        } else if !axioms.is_empty() {
            println!("axioms: {}", axioms.join(", "))
        } else if kernel_axioms > 0 {
            println!("axioms: {kernel_axioms} in kernel")
        }
    }
    if !allow_axioms && axiom_count > 0 {
        let detail = if axioms.is_empty() {
            format!("forbidden kernel axioms: {kernel_axioms}")
        } else if kernel_axioms > axioms.len() {
            format!(
                "forbidden axioms: {} ({kernel_axioms} in kernel)",
                axioms.join(", ")
            )
        } else {
            format!("forbidden axioms: {}", axioms.join(", "))
        };
        return Err(format!("{detail}. Pass --allow-axioms to allow axioms"));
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
