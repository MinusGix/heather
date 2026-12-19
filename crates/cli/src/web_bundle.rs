//! `heather web-bundle`: the library a page offers, as files it can fetch
//! (`issues/wasm-library-images.md`, `docs/infrastructure/web-build-design.md`).
//!
//! ```text
//! heather check --cache --cache-dir D lib/std/data/sorting.hthr
//! heather web-bundle --cache-dir D -o web/dist/library lib/std/data/sorting.hthr
//! ```
//!
//! Every module of the roots' closures gets its source and, where the store
//! holds one for that exact source, its semantic image, beside a manifest
//! (`library.json`) listing them in dependency order. Nothing is elaborated
//! here: the images are whatever `heather check --cache` stored, found
//! through the store's source pointers, and the page's session holds each
//! one to its source and its dependencies before it replays it, re-checking
//! it in the kernel (`crates/web/src/images.rs`). A module the store has no
//! image of is shipped as source, and the page elaborates it.
//!
//! The page reads the manifest at start and fetches a module's files only
//! when a check's closure needs them (`web/src/heather.js`). Their names
//! carry a hash of their bytes (`sources/<module>.<hash>.hthr`), so a file
//! never changes under its name: a server can let browsers keep them
//! (`Cache-Control: immutable`), and the page's worker keeps them across
//! visits in Cache Storage. Only `library.json` names the current ones.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use heather_cache::module_image::{ModuleImageCache, SourceKey};
use heather_cache::sha256;

use crate::loader;

const USAGE: &str = "usage: heather web-bundle [-L <dir>]... [--cache-dir <dir>] -o <out-dir> <file-or-dir>...";

pub(crate) fn run(args: &[String]) -> ExitCode {
    let mut out = None;
    let mut rest = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "-o" {
            out = args.next().map(PathBuf::from);
        } else {
            rest.push(arg.clone());
        }
    }
    let (opts, roots) = match crate::parse_check_args(&rest) {
        Ok(parsed) => parsed,
        Err(msg) => {
            eprintln!("heather web-bundle: {msg}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let Some(out) = out.filter(|_| !roots.is_empty()) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    match bundle(&opts.search, &opts.cache_dir, &out, &roots) {
        Ok((modules, images)) => {
            println!("{}: {modules} module(s), {images} with an image", out.display());
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("heather web-bundle: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn bundle(search: &[PathBuf], cache_dir: &Path, out: &Path, roots: &[String]) -> Result<(usize, usize), String> {
    // Each module with the modules it imports as the loader resolved them:
    // its leading imports, the modules its qualified paths name, and the
    // common prelude (`loader.rs`), which the page's session cannot work out
    // from a source alone.
    let mut modules: Vec<(loader::Module, Vec<String>)> = Vec::new();
    for root in roots {
        let root = Path::new(root);
        let search = crate::search_for_path(root, search);
        let files = crate::roots_for_path(root, &search)?;
        let refs: Vec<&Path> = files.iter().map(PathBuf::as_path).collect();
        let closure = loader::load_cyclic_graph(&refs, &search).map_err(|e| e.msg)?;
        let graph = &closure.graph;
        for &i in closure.sccs.iter().flatten() {
            let module = &graph.modules[i];
            let imports = &graph.imports[i];
            match modules.iter().find(|(m, _)| m.name == module.name) {
                Some((seen, _)) if seen.src != module.src => {
                    return Err(format!("two modules named `{}`: {} and {}", module.name, seen.path.display(), module.path.display()));
                }
                Some(_) => {}
                None => {
                    let imports = imports.iter().map(|&i| graph.modules[i].name.clone()).collect();
                    modules.push((module.clone(), imports));
                }
            }
        }
    }
    let store = ModuleImageCache::new(cache_dir.to_path_buf());
    let write = |path: &Path, bytes: &[u8]| -> Result<(), String> {
        std::fs::create_dir_all(path.parent().expect("a parent"))
            .and_then(|()| std::fs::write(path, bytes))
            .map_err(|e| format!("cannot write {}: {e}", path.display()))
    };
    let mut entries = Vec::new();
    let mut images = 0;
    for (module, imports) in &modules {
        let file = file_name(&module.name);
        let source = format!("sources/{file}.{}.hthr", content_hash(module.src.as_bytes()));
        write(&out.join(&source), module.src.as_bytes())?;
        let key = SourceKey::for_source(&module.name, &module.src, module.lint_profile());
        let image = match store.image_for_source(key).map_err(|e| format!("the store at {}: {e}", cache_dir.display()))? {
            Some(path) => {
                let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
                let image = format!("images/{file}.{}.hmi", content_hash(&bytes));
                write(&out.join(&image), &bytes)?;
                images += 1;
                format!("\"{image}\"")
            }
            None => {
                eprintln!("heather web-bundle: no image of `{}` in {} (run `heather check --cache` over it first); shipped as source", module.name, cache_dir.display());
                "null".to_string()
            }
        };
        let imports: Vec<String> = imports.iter().map(|m| format!("\"{}\"", m.escape_default())).collect();
        entries.push(format!(
            "    {{ \"name\": \"{}\", \"source\": \"{source}\", \"image\": {image}, \"imports\": [{}] }}",
            module.name.escape_default(),
            imports.join(", ")
        ));
    }
    let manifest = format!("{{\n  \"modules\": [\n{}\n  ]\n}}\n", entries.join(",\n"));
    write(&out.join("library.json"), manifest.as_bytes())?;
    Ok((modules.len(), images))
}

/// The part of a file's name that changes with its bytes: 64 bits of their
/// SHA-256, in hex.
fn content_hash(bytes: &[u8]) -> String {
    sha256::hex(&sha256::sha256(bytes))[..16].to_string()
}

/// A module name as a file name: `::` would be a path separator nowhere
/// but is awkward in a URL.
fn file_name(module: &str) -> String {
    module.replace("::", "__")
}
