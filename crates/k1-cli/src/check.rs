use heather_k1::hash::HashSet;
use super::{Args, Workspace, check_output, files, ms, publish_wire};
use heather_k1::wire;
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path, time::Instant};

pub fn run(args: &Args, out: Option<&str>) -> Result<(), String> {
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
    let mut graphs: Vec<(&String, Vec<files::Source>)> = Vec::new();
    let mut known = HashSet::default();
    for path in &paths {
        let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let files = files::discover(path.as_ref(), root, source)?;
        match graphs.last_mut() {
            Some((_, all)) if root.is_some() => {
                all.extend(files.into_iter().filter(|f| known.insert(f.path.clone())))
            }
            _ => {
                known.extend(files.iter().map(|f| f.path.clone()));
                graphs.push((path, files))
            }
        }
    }
    for (path, files) in graphs {
        if let Some(out) = out {
            check_output(out, files.iter().map(|f| f.path.as_path()))?
        }
        let build = workspace.build(&files)?;
        if args.has("--timings") {
            timings(&build)
        }
        for file in &files {
            let ast = parse_file(&file.text);
            if seen.insert(file.path.clone()) {
                if cache.is_some() {
                    if build.checked.contains(&file.name) {
                        misses += 1
                    } else {
                        hits += 1
                    }
                }
                for decl in &ast.decls {
                    match &decl.kind.item {
                        Item::Import(_)
                        | Item::Namespace(..)
                        | Item::Mutual(_)
                        | Item::Register(..)
                        | Item::LinkedDesignation(..) => continue,
                        Item::Axiom(h, _) => axioms.push(ast[h.name.kind].to_owned()),
                        _ => {}
                    }
                    count += 1;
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
