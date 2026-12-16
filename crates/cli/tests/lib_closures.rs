//! The module lists marked `// lib-closure:` are the loader's closures
//! (`scripts/lib-closures`, `issues/grind-closure-cost.md`).
//!
//! The script writes each marked list from the roots on its marker, reading
//! imports with a line pattern. This checks every marked list in the tree
//! against the CLI's own loader instead: the same modules, in the same order,
//! each entry's `include_str!` naming that module's file. A list goes stale
//! when a module it holds gains an import; the failure says to run the
//! script, not which list to hand-edit.
//!
//! The loader in turn reads a module's imports from its import lines alone;
//! the second test holds that reading to the parser's over the whole tree.

use std::path::{Path, PathBuf};

use heather_cli::loader;
use heather_cli::showcase;

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
}

fn hthr_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if !entry.file_name().to_string_lossy().starts_with('.') {
                hthr_files(&path, out);
            }
        } else if path.extension().is_some_and(|x| x == "hthr") {
            out.push(path);
        }
    }
}

/// The loader's closure of `roots`, less the closure of `minus`. Embedded
/// fixtures need the implicit common prelude just as disk manifests do.
fn closure(lib: &Path, files: &[PathBuf], roots: &[&str], minus: &[&str]) -> Vec<(String, PathBuf)> {
    let path_of = |name: &str| -> PathBuf {
        let want = heather_elab::canonical_module_name(name);
        let hits: Vec<&PathBuf> = files
            .iter()
            .filter(|p| loader::module_name(p).ok().as_deref() == Some(want.as_str()))
            .collect();
        assert_eq!(hits.len(), 1, "module `{name}` names {} files under lib/", hits.len());
        hits[0].clone()
    };
    let load = |names: &[&str]| -> Vec<loader::Module> {
        if names.is_empty() {
            return Vec::new();
        }
        let paths: Vec<PathBuf> = names.iter().map(|n| path_of(n)).collect();
        let refs: Vec<&Path> = paths.iter().map(|p| p.as_path()).collect();
        match loader::load_graph(&refs, &[lib.to_path_buf()]) {
            Ok(graph) => graph.modules,
            Err(e) if e.code() == "load/import-cycle" => {
                let cyclic = loader::load_cyclic_graph(&refs, &[lib.to_path_buf()])
                    .unwrap_or_else(|ce| panic!("{}", ce.msg));
                cyclic
                    .sccs
                    .into_iter()
                    .flatten()
                    .map(|idx| cyclic.graph.modules[idx].clone())
                    .collect()
            }
            Err(e) => panic!("{}", e.msg),
        }
    };
    let skip: Vec<String> = load(minus).into_iter().map(|m| m.name).collect();
    load(roots)
        .into_iter()
        .filter(|m| !skip.contains(&m.name))
        .map(|m| (m.name, m.path))
        .collect()
}

#[test]
fn marked_lists_are_the_loaders_closures() {
    let root = showcase::repo_root();
    let lib = root.join("lib");
    let mut lib_files = Vec::new();
    hthr_files(&lib, &mut lib_files);
    let mut sources = Vec::new();
    rust_files(&root.join("crates"), &mut sources);
    let mut marked = 0;
    let mut stale = Vec::new();
    for file in &sources {
        let text = std::fs::read_to_string(file).unwrap();
        if !text.contains("// lib-closure:") {
            continue;
        }
        let lines: Vec<&str> = text.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            let Some(spec) = line.trim().strip_prefix("// lib-closure:") else { continue };
            marked += 1;
            let as_loaded = spec.split_whitespace().any(|w| w == "as-loaded");
            let words: Vec<&str> = spec.split_whitespace().filter(|w| *w != "as-loaded").collect();
            let (roots, minus) = match words.iter().position(|w| *w == "minus") {
                Some(k) => (&words[..k], &words[k + 1..]),
                None => (&words[..], &[][..]),
            };
            let want = closure(&lib, &lib_files, roots, minus);
            // The entries: `("name", "lib/…/name.hthr"),` for `as-loaded`
            // manifests (loaded at run time, no `include_str!`), or
            // `("name", include_str!("rel")),` for embedded test fixtures.
            let mut have = Vec::new();
            for entry in lines[i + 2..].iter().take_while(|l| l.trim() != "];") {
                let entry = entry.trim();
                let name = entry.split('"').nth(1).unwrap_or_default().to_string();
                let path = if as_loaded {
                    assert!(
                        !entry.contains("include_str!"),
                        "{}:{}: `as-loaded` manifest entry for `{name}` must not use `include_str!`",
                        file.display(),
                        i + 1
                    );
                    let at = entry.split('"').nth(3).unwrap_or_default();
                    root.join(at).canonicalize().ok()
                } else {
                    let rel = entry.split("include_str!(\"").nth(1).and_then(|r| r.split('"').next()).unwrap_or_default();
                    file.parent().unwrap().join(rel).canonicalize().ok()
                };
                have.push((name, path));
            }
            let want: Vec<(String, Option<PathBuf>)> =
                want.into_iter().map(|(n, p)| (n, p.canonicalize().ok())).collect();
            if have != want {
                let names = |v: &[(String, Option<PathBuf>)]| v.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(" ");
                stale.push(format!(
                    "{}:{}: `// lib-closure: {}`\n  listed: {}\n  loader: {}",
                    file.strip_prefix(&root).unwrap_or(file).display(),
                    i + 1,
                    spec.trim(),
                    names(&have),
                    names(&want),
                ));
            }
        }
    }
    assert!(marked > 0, "no `// lib-closure:` list found under crates/");
    assert!(
        stale.is_empty(),
        "{} marked module list(s) differ from the loader's closure; run `scripts/lib-closures --fix`:\n{}",
        stale.len(),
        stale.join("\n")
    );
}

/// What the loader orders a build by is each module's import lines
/// (`heather_syntax::leading_imports`); what the elaborator opens a module
/// with is the imports of the parsed file. Over every source in the tree that
/// parses they are the same imports at the same spans. A difference would be
/// a module elaborated over a world the loader did not put under it.
#[test]
fn the_import_lines_are_every_sources_imports() {
    let root = showcase::repo_root();
    let mut files = Vec::new();
    for dir in ["lib", "examples", "docs/showcase"] {
        hthr_files(&root.join(dir), &mut files);
    }
    let spell = |i: &heather_syntax::ImportItem| format!("{:?}", (i.reexport, &i.module, i.module_span, &i.alias, &i.listed, i.tactic, i.span));
    let (mut parsed, mut imports) = (0, 0);
    for file in &files {
        let src = std::fs::read_to_string(file).unwrap();
        let Ok(whole) = heather_syntax::parse_file(&src) else { continue };
        parsed += 1;
        let whole: Vec<String> = whole
            .items
            .iter()
            .filter_map(|item| match item {
                heather_syntax::Item::Import(i) => Some(spell(i)),
                _ => None,
            })
            .collect();
        let lines: Vec<String> = heather_syntax::leading_imports(&src).iter().map(spell).collect();
        assert_eq!(lines, whole, "{}", file.display());
        imports += lines.len();
    }
    // The control: the walk found the tree, and the tree imports.
    assert!(parsed * 10 >= files.len() * 9 && parsed > 100, "{parsed} of {} sources parse", files.len());
    assert!(imports > parsed, "{imports} imports over {parsed} sources");
}

/// Cyclic closures (`real_fn` ↔ `closed_interval` ↔ `sequence` ↔ `supremum`)
/// fall back from `load_graph` (`load/import-cycle`) to `load_cyclic_graph`
/// and produce the exact same SCC-topological order as `scripts/lib-closures`.
#[test]
fn cyclic_closure_matches_lib_closures_script() {
    let root = showcase::repo_root();
    let lib = root.join("lib");
    let mut lib_files = Vec::new();
    hthr_files(&lib, &mut lib_files);

    let real_fn = lib.join("std/analysis/real/real_fn.hthr");
    let err = loader::load_graph(&[real_fn.as_path()], &[lib.clone()])
        .err()
        .expect("real_fn is part of a cyclic SCC");
    assert_eq!(err.code(), "load/import-cycle", "unexpected load error: {}", err.msg);

    let cyclic = loader::load_cyclic_graph(&[real_fn.as_path()], &[lib.clone()])
        .unwrap_or_else(|e| panic!("{}", e.msg));
    assert!(cyclic.has_cycles(), "expected cyclic SCC for real_fn");
    let has_analysis_scc = cyclic.sccs.iter().any(|scc| {
        let names: Vec<&str> = scc.iter().map(|&i| cyclic.graph.modules[i].name.as_str()).collect();
        names.contains(&"real_fn") && names.contains(&"closed_interval")
    });
    assert!(has_analysis_scc, "expected real_fn and closed_interval in the same SCC");

    let run_script = |args: &[&str]| -> String {
        let out = std::process::Command::new(root.join("scripts/lib-closures"))
            .args(args)
            .current_dir(&root)
            .output()
            .expect("run scripts/lib-closures");
        assert!(
            out.status.success(),
            "scripts/lib-closures {:?} failed:\n{}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("utf8").trim().to_string()
    };

    // Full closure of `real_fn` matches `--show real_fn`.
    let loader_names: Vec<String> = closure(&lib, &lib_files, &["real_fn"], &[])
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let script_names: Vec<String> = run_script(&["--show", "real_fn"])
        .split_whitespace()
        .map(str::to_string)
        .collect();
    assert!(script_names.iter().any(|n| n == heather_elab::COMMON_MODULE));
    assert_eq!(loader_names, script_names, "real_fn closure order must match scripts/lib-closures");

    // Difference closure (`minus`) also matches.
    let loader_diff: Vec<String> = closure(&lib, &lib_files, &["real_fn"], &["big_operator"])
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let script_diff: Vec<String> = run_script(&["--show", "real_fn", "minus", "big_operator"])
        .split_whitespace()
        .map(str::to_string)
        .collect();
    assert_eq!(loader_diff, script_diff, "real_fn minus big_operator must match scripts/lib-closures");

    // `--files` (with common prelude) matches `as-loaded` loader closure.
    let loader_files: Vec<PathBuf> = closure(&lib, &lib_files, &["real_fn"], &[])
        .into_iter()
        .map(|(_, p)| p.canonicalize().unwrap())
        .collect();
    let script_files: Vec<PathBuf> = run_script(&["--files", "real_fn"])
        .lines()
        .map(|rel| root.join(rel).canonicalize().unwrap())
        .collect();
    assert_eq!(loader_files, script_files, "real_fn --files must match loader as-loaded closure");

    // Second cyclic stdlib SCC (`frame` ↔ `nucleus`) also agrees end-to-end.
    let loader_frame: Vec<String> = closure(&lib, &lib_files, &["frame"], &[])
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let script_frame: Vec<String> = run_script(&["--show", "frame"])
        .split_whitespace()
        .map(str::to_string)
        .collect();
    assert_eq!(loader_frame, script_frame, "frame cyclic closure must match scripts/lib-closures");
    assert_eq!(
        &loader_frame[loader_frame.len() - 2..],
        &["frame", "nucleus"],
        "expected canonical SCC order [frame, nucleus] at tail"
    );
}

/// One request per distinct set of roots, using the exact path and content
/// of every dependency in loader order. This is the original linked cache
/// format, including the second hash over the list of sha256sum lines.
#[test]
fn linked_batch_hashes_match_independent_loader_walks() {
    use heather_cache::sha256::{hex, sha256};
    use std::io::Write;
    use std::process::{Command, Stdio};

    let root = showcase::repo_root();
    let lib = root.join("lib");
    let mut files = Vec::new();
    hthr_files(&lib, &mut files);
    let groups = ["nat", "list nat", "real_fn", "owned_pin_layout"];
    let mut expected = String::new();
    for group in groups {
        let names = group.split_whitespace().collect::<Vec<_>>();
        let mut lines = String::new();
        for (_, path) in closure(&lib, &files, &names, &[]) {
            let hash = hex(&sha256(&std::fs::read(&path).unwrap()));
            lines.push_str(&format!("{hash}  {}\n", path.strip_prefix(&root).unwrap().display()));
        }
        expected.push_str(&format!("{group}\t{}\n", hex(&sha256(lines.as_bytes()))));
    }
    let mut child = Command::new(root.join("scripts/lib-closures"))
        .arg("--hashes").current_dir(&root)
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    writeln!(child.stdin.take().unwrap(), "{}\nlist nat", groups.join("\n")).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}
