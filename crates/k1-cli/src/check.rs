use heather_k1::hash::HashSet;
use super::{Args, Workspace, check_output, files, ms, publish_wire};
use heather_k1::wire;
use heather_trace as trace;
use std::{collections::BTreeMap, fs, path::Path, time::Instant};

pub fn run(args: &Args, out: Option<&str>) -> Result<(), String> {
    let profile = args.get("--profile");
    if profile.is_some() || args.has("--timings") {
        trace::start()
    }
    let job = trace::job("main", String::new);
    let result = check(args, out);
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
    let paths = args.files()?;
    if out.is_some() && paths.len() != 1 {
        return Err("--wire-out requires exactly one input file".into());
    }
    let root = args.get("--root").map(Path::new);
    let cache = args.get("--cache").map(Path::new);
    let workspace = Workspace::new(cache)?;
    let mut seen = HashSet::default();
    let mut axioms = Vec::new();
    let (mut count, mut hits, mut misses) = (0, 0, 0);
    let json = args.has("--json");
    // Under one root a file has the same name in every input, so the inputs
    // are checked together. Each list has imports before their users.
    let reading = trace::phase("read files");
    let mut graphs: Vec<(&String, Vec<files::Source>)> = Vec::new();
    if let (Some(root), Some(first)) = (root, paths.first()) {
        let entries: Vec<_> = paths.iter().map(Path::new).collect();
        graphs.push((first, files::discover_all(&entries, root)?))
    } else {
        for path in &paths {
            let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
            graphs.push((path, files::discover(path.as_ref(), root, source)?))
        }
    }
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
    for (path, files) in graphs {
        if let Some(out) = out {
            check_output(out, files.iter().map(|f| f.path.as_path()))?
        }
        let building = trace::phase("build");
        // Only linking needs the declarations of files that did not change.
        let build = if out.is_some() { workspace.build(&files)? } else { workspace.check(&files)? };
        drop(building);
        if args.has("--timings") {
            timings(&build)
        }
        for file in &files {
            if seen.insert(file.path.clone()) {
                if cache.is_some() {
                    if build.checked.contains(&file.name) {
                        misses += 1
                    } else {
                        hits += 1
                    }
                }
                let declared = &build.declared[&file.name];
                count += declared.count;
                axioms.extend(declared.axioms.iter().cloned());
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
    let files = seen.len();
    if json {
        println!(
            r#"{{"checked_decls":{count},"files":{files},"cache_hits":{hits},"cache_misses":{misses},"axioms":{},"elapsed_ms":{:.3}}}"#,
            axioms.len(),
            ms(start)
        );
    } else {
        let label = if paths.len() == 1 {
            paths[0].clone()
        } else {
            format!("{} inputs", paths.len())
        };
        println!(
            "{label}: checked {count} declarations in {files} files ({:.2} ms)",
            ms(start)
        );
        if cache.is_some() {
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
