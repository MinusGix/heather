use super::{Args, check_output, diagnostic, files, ms, publish_wire};
use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_syntax_v2::{Item, parse_file};
use std::{collections::HashSet, fs, path::Path, time::Instant};

pub fn run(args: &Args, out: Option<&str>) -> Result<(), String> {
    let start = Instant::now();
    let paths = args.files()?;
    if out.is_some() && paths.len() != 1 {
        return Err("--wire-out requires exactly one input file".into());
    }
    let root = args.get("--root").map(Path::new);
    let cache = args.get("--cache").map(Path::new);
    let mut seen = HashSet::new();
    let mut axioms = Vec::new();
    let (mut count, mut hits, mut misses) = (0, 0, 0);
    let json = args.has("--json");
    for path in &paths {
        let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let files = files::discover(path.as_ref(), root, source)?;
        if let Some(out) = out {
            check_output(out, files.iter().map(|f| f.path.as_path()))?
        }
        let cached = cache
            .map(|dir| heather_k1_modules::build_file(dir, path.as_ref(), root))
            .transpose()
            .map_err(|e| format!("{path}: {e}"))?;
        // Wire encoding requires the complete ordered batch, including cache hits.
        let mut module = Module::default();
        let mut batch = Vec::new();
        for file in &files {
            let mut ast = parse_file(&file.text);
            ast.roots.drain(..file.imports.len());
            if seen.insert(file.path.clone()) {
                if let Some(build) = &cached {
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
            if cached.is_none() || out.is_some() {
                module
                    .extend_with(&ast, |d| {
                        if out.is_some() {
                            batch.push(d)
                        }
                    })
                    .map_err(|e| {
                        diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                    })?;
            }
        }
        if let Some(out) = out
            && (!args.has("--deny-axioms") || axioms.is_empty())
        {
            let bytes = module
                .reference_batch(0, &batch)
                .and_then(|decls| wire::encode(&decls))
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
