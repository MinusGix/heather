//! The import loader (docs/language/modules-design.md §3): from a root file, the
//! transitive closure of its imports, deduplicated and topologically ordered.
//!
//! One module is one file and its name is the file stem; there are no
//! compound paths, so resolving `import nat;` is a search over directories:
//! the importing file's own directory first, then each `-L <dir>`, then the
//! directories below those search directories. The walk is
//! depth-first with a path stack, which is what makes a cycle reportable *as*
//! a cycle rather than as a stack overflow.
//!
//! The loader does no elaboration and holds no elaborator: it returns the
//! modules in the order they must be fed to one. That is also why it parses
//! each file only to read its `import` items — the elaborator parses the
//! source again for real, and paying one extra parse per file keeps the two
//! from having to share a cache.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use heather_elab::LintProfile;

/// One module of the closure, ready to elaborate.
#[derive(Clone)]
pub struct Module {
    pub name: String,
    pub path: PathBuf,
    pub src: String,
}

impl Module {
    /// The lints this module is checked under: [`LintProfile::Stdlib`] for a
    /// file under `lib/std` (from the working directory), the default
    /// otherwise. Heather's own library has a house style; accepting the
    /// ASCII aliases is a language promise and warning about them is not.
    /// Canonical paths make this depend on the actual `lib/std` tree rather
    /// than a coincidental directory name.
    ///
    /// A property of the module, not of the root that pulled it in: the
    /// profile is part of the module's image key, so a profile taken from the
    /// root gave `nat` one image when `lib/std/num` was checked and another
    /// when `lib/native` was, and neither process could use the other's
    /// (`docs/archive/library-world-design.md` §1).
    pub fn lint_profile(&self) -> LintProfile {
        let Ok(stdlib) = Path::new(STDLIB_DIR).canonicalize() else {
            return LintProfile::Default;
        };
        self.lint_profile_with(Some(&stdlib))
    }

    /// [`Module::lint_profile`] using a pre-canonicalized `STDLIB_DIR` path so
    /// callers checking many modules avoid repeating the `canonicalize` syscall.
    pub fn lint_profile_with(&self, stdlib: Option<&Path>) -> LintProfile {
        let Some(stdlib) = stdlib else {
            return LintProfile::Default;
        };
        if self.path.is_absolute() && self.path.starts_with(stdlib) {
            return LintProfile::Stdlib;
        }
        match self.path.canonicalize() {
            Ok(path) if path.starts_with(stdlib) => LintProfile::Stdlib,
            _ => LintProfile::Default,
        }
    }
}

/// The standard library's folder, from the working directory: what
/// [`Module::lint_profile`] reads as library code.
pub const STDLIB_DIR: &str = "lib/std";

/// A failure of the *run*, not of a file's contents: an unreadable file, an
/// unresolvable import, a cycle. Every message names the paths it is about,
/// so there is nothing to carry beside it.
pub struct LoadError {
    pub msg: String,
}

impl LoadError {
    pub(crate) fn new(msg: impl Into<String>) -> Self {
        LoadError { msg: msg.into() }
    }

    fn at(msg: impl Into<String>, _path: &Path) -> Self {
        LoadError::new(msg)
    }

    /// The error's diagnostic code (`docs/infrastructure/cli-design.md` §6.2).
    pub fn code(&self) -> &'static str {
        load_code(&self.msg)
    }
}

/// The codes a run that cannot load its files reports, with what each means.
pub const LOAD_CODES: &[(&str, &str)] = &[
    ("load/unreadable", "a file or directory the run needs cannot be read"),
    ("load/no-modules", "a directory named on the command line holds no `.hthr` files"),
    ("load/module-not-found", "an `import` names a module no search directory holds"),
    ("load/ambiguous-module", "an `import` names a module two search directories hold"),
    ("load/duplicate-module", "two files of one closure have the same stem"),
    ("load/bad-module-name", "a file whose stem is not an identifier, so it cannot be a module"),
    ("load/import-cycle", "modules that import each other"),
];

/// The code of a loading failure, by its opening words; the messages are
/// this module's own (and `roots_for_path`'s in `main.rs`).
pub fn load_code(msg: &str) -> &'static str {
    if msg.starts_with("import cycle") {
        "load/import-cycle"
    } else if msg.starts_with("two files claim the module name") {
        "load/duplicate-module"
    } else if msg.starts_with("cannot find module") {
        "load/module-not-found"
    } else if msg.contains("is in two search directories") {
        "load/ambiguous-module"
    } else if msg.contains("cannot be a module") || msg.contains("has no file name") {
        "load/bad-module-name"
    } else if msg.contains("contains no `.hthr` files") {
        "load/no-modules"
    } else {
        "load/unreadable"
    }
}

/// Load `root` and everything it imports, transitively.
///
/// The result is in **topological order**, dependencies first, with the root
/// last: exactly the order the elaborator's single accumulator needs, since an
/// `import m;` requires `m` to have already landed in it.
pub fn load(root: &Path, search: &[PathBuf]) -> Result<Vec<Module>, LoadError> {
    load_many(std::slice::from_ref(&root), search)
}

/// Load one root whose imports may also name modules the caller supplies
/// itself (the native builder's bundled proof library): an import of a
/// `provided` name that no file answers is left for the caller, which checks
/// those modules before the closure. A file that does answer is loaded as
/// usual, so the caller can still compare it with its own copy; and a name
/// that is ambiguous on the search path stays an error, since the caller's
/// copy would otherwise stand in for files the program's author can't tell
/// apart.
pub fn load_providing(root: &Path, search: &[PathBuf], provided: &[&str]) -> Result<Vec<Module>, LoadError> {
    let (modules, _) = load_providing_cached(root, search, provided, None)?;
    Ok(modules)
}

/// [`load_providing`], optionally backed by a [`ResidentScanCache`] and
/// returning each module's SHA-256 source hash alongside the modules.
pub fn load_providing_cached(
    root: &Path,
    search: &[PathBuf],
    provided: &[&str],
    resident: Option<&mut ResidentScanCache>,
) -> Result<(Vec<Module>, Vec<[u8; 32]>), LoadError> {
    let none = HashMap::new();
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays: &none,
        provided,
        done: HashMap::new(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
    };
    w.visit(root)?;
    let hashes = if w.src_hashes.len() == w.out.len() {
        w.src_hashes
    } else {
        w.out.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect()
    };
    Ok((w.out, hashes))
}

/// Load the modules named by `extra` (and their closures) FIRST, then `root`
/// (and any remaining modules in its closure), returning `(modules, src_hashes,
/// extra_prefix_len)`. Because `extra` is independent of `root`, every caller
/// sharing `extra` (e.g. `write-elf`'s `WRITE_ELF_IMPORTS`) gets an identical
/// prefix `0..extra_prefix_len` that a resident snapshot cache can share.
pub fn load_extra_then_cached(
    root: &Path,
    search: &[PathBuf],
    extra: &[&str],
    resident: Option<&mut ResidentScanCache>,
) -> Result<(Vec<Module>, Vec<[u8; 32]>, usize), LoadError> {
    let from = root
        .canonicalize()
        .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", root.display()), root))?;
    let none = HashMap::new();
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays: &none,
        provided: &[],
        done: HashMap::new(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
    };
    for module in extra {
        match w.resolve(module, &from) {
            Ok(path) => w.visit(&path)?,
            Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => return Err(e),
        }
    }
    let extra_len = w.out.len();
    w.visit(&from)?;
    let hashes = if w.src_hashes.len() == w.out.len() {
        w.src_hashes
    } else {
        w.out.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect()
    };
    Ok((w.out, hashes, extra_len))
}

/// Load `root`'s closure, then the modules named by `extra` (resolved as
/// imports of `root` would be) and theirs: a tool that writes modules of its
/// own over the root (`write-elf`'s probes and certificate) imports them
/// without the root's author having to. The root's closure keeps
/// [`load`]'s order, so its images are the ones a `check` of it wrote.
pub fn load_with(root: &Path, search: &[PathBuf], extra: &[&str]) -> Result<Vec<Module>, LoadError> {
    load_after_with(&[], root, search, extra)
}

/// [`load_with`] after `first`'s closures, in [`load_many`]'s order: a world's
/// prefix (`world.rs`), which keeps the images a `check --world` wrote.
pub fn load_after_with(
    first: &[&Path],
    root: &Path,
    search: &[PathBuf],
    extra: &[&str],
) -> Result<Vec<Module>, LoadError> {
    let none = HashMap::new();
    let roots: Vec<&Path> = first.iter().copied().chain([root]).collect();
    let mut w = load_many_inner(&roots, search, &none)?;
    let from = root
        .canonicalize()
        .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", root.display()), root))?;
    for module in extra {
        match w.resolve(module, &from) {
            Ok(path) => w.visit(&path)?,
            Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => return Err(e),
        }
    }
    Ok(w.out)
}

/// Load one root from an in-memory source buffer while reading its imports
/// from disk. Resident editor clients use this so diagnostics describe the
/// text the user can see, including changes that have not been saved yet.
pub fn load_overlay(
    root: &Path,
    search: &[PathBuf],
    source: &str,
) -> Result<Vec<Module>, LoadError> {
    let root = root
        .canonicalize()
        .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", root.display()), root))?;
    let mut overlays = HashMap::new();
    overlays.insert(root.clone(), source.to_string());
    load_many_inner(&[root.as_path()], search, &overlays).map(|w| w.out)
}

/// Load several roots as one import closure.
///
/// This is the directory-checking form's important semantic detail: a module
/// imported by two files is elaborated once, so declarations and warnings are
/// neither duplicated. Roots retain their supplied order, modulo dependencies
/// appearing before the root that needs them.
pub fn load_many(roots: &[&Path], search: &[PathBuf]) -> Result<Vec<Module>, LoadError> {
    load_many_inner(roots, search, &HashMap::new()).map(|w| w.out)
}

/// [`load_many`]'s modules with the import edges between them.
#[derive(Clone)]
pub struct Graph {
    /// In [`load_many`]'s order.
    pub modules: Vec<Module>,
    /// Per module, the modules it imports (indices into `modules`), in the
    /// order its source writes them.
    pub imports: Vec<Vec<usize>>,
    /// Per module, the raw leading imports + written path roots scanned from
    /// source (excluding `prelude`), avoiding redundant source scans in callers.
    pub raw_imports: Vec<Vec<String>>,
}

/// Persistent in-memory cache of scanned source files and resolved import
/// graphs for a resident check server: avoids re-walking search directories,
/// re-running `leading_imports`/`written_paths`, and re-hashing unchanged files.
#[derive(Default)]
pub struct ResidentScanCache {
    files: HashMap<PathBuf, CachedSource>,
    graphs: HashMap<(Vec<PathBuf>, Vec<PathBuf>), ResidentGraph>,
}

struct CachedSource {
    src: String,
    src_hash: [u8; 32],
    leading: Vec<String>,
    written: Vec<String>,
}

struct ResidentGraph {
    graph: std::sync::Arc<CachedGraph>,
    dir_mtimes: Vec<(PathBuf, Option<std::time::SystemTime>)>,
    scans: Vec<(Vec<String>, Vec<String>)>,
}

/// [`Graph`] paired with each module's precomputed source SHA-256.
#[derive(Clone)]
pub struct CachedGraph {
    pub graph: Graph,
    pub src_hashes: Vec<[u8; 32]>,
}

fn dir_mtime(dir: &Path) -> Option<std::time::SystemTime> {
    std::fs::metadata(dir).ok()?.modified().ok()
}

/// [`load_graph`] backed by a [`ResidentScanCache`]: validates directory mtimes
/// and file bytes against the cached graph; if only file bodies changed (no
/// import or written-path changes), updates `src` and `src_hash` in place in
/// sub-millisecond time without re-walking search directories.
pub fn load_graph_cached(
    roots: &[&Path],
    search: &[PathBuf],
    resident: &mut ResidentScanCache,
) -> Result<std::sync::Arc<CachedGraph>, LoadError> {
    let key: (Vec<PathBuf>, Vec<PathBuf>) =
        (roots.iter().map(|p| p.to_path_buf()).collect(), search.to_vec());

    let mut reuse = false;
    if let Some(entry) = resident.graphs.get_mut(&key) {
        let dirs_ok = entry.dir_mtimes.iter().all(|(d, m)| dir_mtime(d) == *m);
        if dirs_ok {
            let mut valid = true;
            let mut updates: Vec<(usize, String, [u8; 32])> = Vec::new();
            for (i, m) in entry.graph.graph.modules.iter().enumerate() {
                let Ok(new_src) = std::fs::read_to_string(&m.path) else {
                    valid = false;
                    break;
                };
                if new_src != m.src {
                    let l: Vec<String> = heather_syntax::leading_imports(&new_src)
                        .into_iter()
                        .map(|imp| imp.module)
                        .collect();
                    let w = heather_syntax::written_paths(&new_src);
                    if l != entry.scans[i].0 || w != entry.scans[i].1 {
                        valid = false;
                        break;
                    }
                    let h = heather_cache::sha256::sha256(new_src.as_bytes());
                    resident.files.insert(
                        m.path.clone(),
                        CachedSource { src: new_src.clone(), src_hash: h, leading: l, written: w },
                    );
                    updates.push((i, new_src, h));
                }
            }
            if valid {
                if !updates.is_empty() {
                    let g = std::sync::Arc::make_mut(&mut entry.graph);
                    for (i, new_src, h) in updates {
                        g.graph.modules[i].src = new_src;
                        g.src_hashes[i] = h;
                    }
                }
                reuse = true;
            }
        }
    }
    if reuse {
        return Ok(std::sync::Arc::clone(&resident.graphs.get(&key).expect("validated").graph));
    }

    let none = HashMap::new();
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays: &none,
        provided: &[],
        done: HashMap::new(),
        scan_cache: HashMap::new(),
        resident: Some(resident),
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
    };
    for root in roots {
        w.visit(root)?;
    }
    let at: HashMap<&str, usize> = w.out.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let imports = w.imports.iter().map(|names| names.iter().map(|n| at[n.as_str()]).collect()).collect();
    let scans: Vec<(Vec<String>, Vec<String>)> = w
        .out
        .iter()
        .map(|m| w.scan_cache.get(&m.path).cloned().unwrap_or_default())
        .collect();
    let mut watched_dirs: std::collections::BTreeSet<PathBuf> = search.iter().cloned().collect();
    watched_dirs.extend(w.below_dirs);
    for m in &w.out {
        if let Some(parent) = m.path.parent() {
            watched_dirs.insert(parent.to_path_buf());
        }
    }
    let dir_mtimes: Vec<(PathBuf, Option<std::time::SystemTime>)> =
        watched_dirs.into_iter().map(|d| (d.clone(), dir_mtime(&d))).collect();
    let cached = std::sync::Arc::new(CachedGraph {
        graph: Graph { modules: w.out, imports, raw_imports: w.raw_imports },
        src_hashes: w.src_hashes,
    });
    if resident.graphs.len() >= 64 {
        resident.graphs.clear();
    }
    resident.graphs.insert(key, ResidentGraph { graph: std::sync::Arc::clone(&cached), dir_mtimes, scans });
    Ok(cached)
}

/// [`load_many`], keeping the import graph.
pub fn load_graph(roots: &[&Path], search: &[PathBuf]) -> Result<Graph, LoadError> {
    let none = HashMap::new();
    let w = load_many_inner(roots, search, &none)?;
    let at: HashMap<&str, usize> = w.out.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let imports = w.imports.iter().map(|names| names.iter().map(|n| at[n.as_str()]).collect()).collect();
    Ok(Graph { modules: w.out, imports, raw_imports: w.raw_imports })
}

fn load_many_inner<'a>(
    roots: &[&Path],
    search: &'a [PathBuf],
    overlays: &'a HashMap<PathBuf, String>,
) -> Result<Walk<'a>, LoadError> {
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays,
        provided: &[],
        done: HashMap::new(),
        scan_cache: HashMap::new(),
        resident: None,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
    };
    for root in roots {
        w.visit(root)?;
    }
    Ok(w)
}

struct Walk<'a> {
    search: &'a [PathBuf],
    /// Module stem → `.hthr` paths under the directories below `search`, built
    /// once on first miss so resolving non-module written paths is O(1)
    /// without per-directory `stat()` syscalls.
    below_files: Option<HashMap<String, Vec<PathBuf>>>,
    /// Directories enumerated by [`files_below`], recorded for resident mtime checks.
    below_dirs: Vec<PathBuf>,
    /// Canonical path → editor buffer. At present the public editor API
    /// overlays one root; keeping it a map makes recursive visits unambiguous.
    overlays: &'a HashMap<PathBuf, String>,
    /// Module names supplied by the caller, never resolved to files.
    provided: &'a [&'a str],
    /// Canonical path → module name. Dedup is by **path**, so a diamond costs
    /// one elaboration and two spellings of one file are one module.
    done: HashMap<PathBuf, String>,
    /// Canonical path → cached `(leading_imports, written_paths)` so `reaches`
    /// never re-reads or re-scans a file already read.
    scan_cache: HashMap<PathBuf, (Vec<String>, Vec<String>)>,
    /// Optional cross-run resident source/scan cache.
    resident: Option<&'a mut ResidentScanCache>,
    /// The DFS path, for the cycle report.
    stack: Vec<(PathBuf, String)>,
    out: Vec<Module>,
    /// Per module of `out`, the names of the modules it imports.
    imports: Vec<Vec<String>>,
    /// Per module of `out`, the raw scanned leading imports + written paths.
    raw_imports: Vec<Vec<String>>,
    /// Per module of `out`, precomputed SHA-256 when backed by `resident`.
    src_hashes: Vec<[u8; 32]>,
    /// Module name → the file that claimed it. Two files with one stem are an
    /// error: names are how imports refer to each other, so a duplicate makes
    /// every reference to it ambiguous in a way qualification cannot fix.
    by_name: HashMap<String, PathBuf>,
    /// The common prelude (`heather_elab::COMMON_MODULE`) and the names of
    /// its closure, found on the first visit: `None` before it, `Some(None)`
    /// when no search directory holds it. Every module outside the closure
    /// imports it implicitly (issues/std-prelude-facade.md).
    common: Option<Option<(PathBuf, std::collections::HashSet<String>)>>,
}

impl Walk<'_> {
    fn visit(&mut self, path: &Path) -> Result<(), LoadError> {
        let canon = path
            .canonicalize()
            .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", path.display()), path))?;
        if self.done.contains_key(&canon) {
            return Ok(());
        }
        if let Some(i) = self.stack.iter().position(|(p, _)| *p == canon) {
            let mut cycle: Vec<&str> =
                self.stack[i..].iter().map(|(_, n)| n.as_str()).collect();
            let head = cycle[0].to_string();
            cycle.push(&head);
            return Err(LoadError::at(
                format!("import cycle: {}", cycle.join(" -> ")),
                path,
            ));
        }
        let name = module_name(&canon)?;
        if let Some(other) = self.by_name.get(&name)
            && *other != canon
        {
            return Err(LoadError::at(
                format!(
                    "two files claim the module name `{name}`: `{}` and `{}` — a module \
                     is named by its file stem, so one of them has to be renamed",
                    other.display(),
                    canon.display()
                ),
                path,
            ));
        }
        let src = match self.overlays.get(&canon) {
            Some(src) => src.clone(),
            None => std::fs::read_to_string(&canon).map_err(|e| {
                LoadError::at(format!("cannot read `{}`: {e}", canon.display()), path)
            })?,
        };
        // Only the import lines are read: imports come first, so the DAG costs
        // nothing of a module's bodies (`heather_syntax::leading_imports`). A
        // source that does not parse is fed on with the imports it opens with,
        // and the elaborator reports what is wrong with it, with a snippet.
        let (leading, written_all, src_hash) = if let Some(res) = self.resident.as_deref_mut() {
            if let Some(cached) = res.files.get(&canon)
                && cached.src == src
            {
                let l = cached.leading.clone();
                let w = cached.written.clone();
                let h = cached.src_hash;
                self.scan_cache.insert(canon.clone(), (l.clone(), w.clone()));
                (l, w, h)
            } else {
                let l: Vec<String> = heather_syntax::leading_imports(&src)
                    .into_iter()
                    .map(|i| i.module)
                    .collect();
                let w = heather_syntax::written_paths(&src);
                let h = heather_cache::sha256::sha256(src.as_bytes());
                self.scan_cache.insert(canon.clone(), (l.clone(), w.clone()));
                res.files.insert(
                    canon.clone(),
                    CachedSource { src: src.clone(), src_hash: h, leading: l.clone(), written: w.clone() },
                );
                (l, w, h)
            }
        } else if let Some(cached) = self.scan_cache.get(&canon) {
            (cached.0.clone(), cached.1.clone(), [0u8; 32])
        } else {
            let l: Vec<String> = heather_syntax::leading_imports(&src)
                .into_iter()
                .map(|i| i.module)
                .collect();
            let w = heather_syntax::written_paths(&src);
            self.scan_cache.insert(canon.clone(), (l.clone(), w.clone()));
            (l, w, [0u8; 32])
        };
        let mut raw_imports: Vec<String> = leading
            .iter()
            .filter(|m| m.as_str() != heather_elab::PRELUDE_MODULE)
            .cloned()
            .collect();
        for p in &written_all {
            if *p != name && p.as_str() != heather_elab::PRELUDE_MODULE && !raw_imports.contains(p) {
                raw_imports.push(p.clone());
            }
        }
        let mut imports: Vec<(String, PathBuf)> = Vec::new();
        for module in leading {
            if module == heather_elab::PRELUDE_MODULE {
                continue;
            }
            match self.resolve(&module, &canon) {
                Ok(path) => imports.push((module, path)),
                Err(Unresolved::Missing(_)) if self.provided.contains(&module.as_str()) => {}
                Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => return Err(e),
            }
        }
        let common = self.common_prelude()?;
        // The paths it writes (`fs::read`): each that names a module is
        // loaded for it without an import, visible qualified only
        // (docs/language/modules-design.md §3.8). A path that names no file
        // is a type's or a function's, and the elaborator reads it so.
        for written in written_all {
            if written == name || written == heather_elab::PRELUDE_MODULE || imports.iter().any(|(m, _)| *m == written) {
                continue;
            }
            // A path naming a module that imports this one is a function's
            // or a type's (`nat::rec` read in a module `nat` imports): no cycle.
            if let Ok(path) = self.resolve(&written, &canon)
                && !self.reaches(&path, &canon)
            {
                imports.push((written, path));
            }
        }
        if let Some((path, closure)) = common
            && !closure.contains(&name)
            && !imports.iter().any(|(m, _)| m == heather_elab::COMMON_MODULE)
        {
            imports.insert(0, (heather_elab::COMMON_MODULE.to_string(), path));
        }
        self.stack.push((canon.clone(), name.clone()));
        for (_, dep) in &imports {
            self.visit(dep)?;
        }
        self.stack.pop();
        self.by_name.insert(name.clone(), canon.clone());
        self.done.insert(canon.clone(), name.clone());
        self.out.push(Module { name, path: canon, src });
        self.imports.push(imports.into_iter().map(|(_, dep)| self.done[&dep.canonicalize().expect("visited")].clone()).collect());
        self.raw_imports.push(raw_imports);
        if self.resident.is_some() {
            self.src_hashes.push(src_hash);
        }
        Ok(())
    }

    /// Whether the module at `path` reaches `from` or a module being visited,
    /// by its imports, its written paths and the common prelude every module
    /// outside the prelude's closure imports: loading it for `from` would
    /// close a cycle. A module already visited reaches neither.
    fn reaches(&mut self, path: &Path, from: &Path) -> bool {
        let common = match &self.common {
            Some(Some((path, _))) => Some(path.clone()),
            _ => None,
        };
        let mut seen: std::collections::HashSet<PathBuf> = std::collections::HashSet::new();
        let mut todo = vec![path.to_path_buf()];
        while let Some(next) = todo.pop() {
            let Ok(canon) = next.canonicalize() else { continue };
            if canon == from || self.stack.iter().any(|(p, _)| *p == canon) {
                return true;
            }
            if self.done.contains_key(&canon) || !seen.insert(canon.clone()) {
                continue;
            }
            let (leading, written_all) = if let Some(cached) = self.scan_cache.get(&canon) {
                cached.clone()
            } else {
                let src = match self.overlays.get(&canon) {
                    Some(src) => src.clone(),
                    None => match std::fs::read_to_string(&canon) {
                        Ok(src) => src,
                        Err(_) => continue,
                    },
                };
                if let Some(res) = self.resident.as_deref_mut()
                    && let Some(cached) = res.files.get(&canon)
                    && cached.src == src
                {
                    let l = cached.leading.clone();
                    let w = cached.written.clone();
                    self.scan_cache.insert(canon.clone(), (l.clone(), w.clone()));
                    (l, w)
                } else {
                    let l: Vec<String> = heather_syntax::leading_imports(&src)
                        .into_iter()
                        .map(|i| i.module)
                        .collect();
                    let w = heather_syntax::written_paths(&src);
                    if let Some(res) = self.resident.as_deref_mut() {
                        let h = heather_cache::sha256::sha256(src.as_bytes());
                        res.files.insert(
                            canon.clone(),
                            CachedSource { src, src_hash: h, leading: l.clone(), written: w.clone() },
                        );
                    }
                    self.scan_cache.insert(canon.clone(), (l.clone(), w.clone()));
                    (l, w)
                }
            };
            let name = module_name(&canon).unwrap_or_default();
            for dep in leading.into_iter().chain(written_all.into_iter().filter(|m| *m != name)) {
                if let Ok(dep) = self.resolve(&dep, &canon) {
                    todo.push(dep);
                }
            }
            todo.extend(common.clone());
        }
        false
    }

    /// The common prelude's file and the names of its closure, found on the
    /// `-L` search path (not beside a file: a run without the library on its
    /// path has no prelude, even for a file that sits next to it), once per
    /// walk. Its closure is read by a walk of its own, so a module inside it
    /// is known before any of them is visited here; a module outside it gets
    /// it as a first import.
    fn common_prelude(&mut self) -> Result<Option<(PathBuf, std::collections::HashSet<String>)>, LoadError> {
        if self.common.is_none() {
            let found = match self.resolve(heather_elab::COMMON_MODULE, Path::new("")) {
                Ok(path) => {
                    let mut inner = Walk {
                        search: self.search,
                        below_files: self.below_files.take(),
                        below_dirs: std::mem::take(&mut self.below_dirs),
                        overlays: self.overlays,
                        provided: self.provided,
                        done: HashMap::new(),
                        scan_cache: std::mem::take(&mut self.scan_cache),
                        resident: self.resident.take(),
                        stack: Vec::new(),
                        out: Vec::new(),
                        imports: Vec::new(),
                        raw_imports: Vec::new(),
                        src_hashes: Vec::new(),
                        by_name: HashMap::new(),
                        // Inside the prelude's own closure nothing imports it.
                        common: Some(None),
                    };
                    let res = inner.visit(&path);
                    self.below_files = inner.below_files;
                    self.below_dirs = inner.below_dirs;
                    self.scan_cache = inner.scan_cache;
                    self.resident = inner.resident;
                    res?;
                    Some((path, inner.out.into_iter().map(|m| m.name).collect()))
                }
                Err(Unresolved::Missing(_)) => None,
                Err(Unresolved::Refused(e)) => return Err(e),
            };
            self.common = Some(found);
        }
        Ok(self.common.clone().flatten())
    }

    /// `import m;` from `from`: the importing file's directory, then the `-L`
    /// dirs, then the directories below them. The lower tier is consulted only
    /// after a miss in the upper one, so a module kept below a facade can't
    /// shadow or conflict with a public module of the same name. Within either
    /// tier, a module found in **two** dirs is an error rather than a
    /// precedence, since which one a build got would otherwise depend on
    /// directory enumeration or flag order.
    fn resolve(&mut self, module: &str, from: &Path) -> Result<PathBuf, Unresolved> {
        let file = format!("{module}.hthr");
        if let Some(dir) = from.parent() {
            let p = dir.join(&file);
            if p.is_file() {
                return Ok(p);
            }
        }
        let mut hits: Vec<PathBuf> =
            self.search.iter().map(|d| d.join(&file)).filter(|p| p.is_file()).collect();
        if hits.is_empty() {
            if self.below_files.is_none() {
                let (idx, dirs) = files_below(self.search).map_err(Unresolved::Refused)?;
                self.below_files = Some(idx);
                self.below_dirs = dirs;
            }
            if let Some(found) = self.below_files.as_ref().and_then(|m| m.get(module)) {
                hits = found.clone();
            }
        }
        match hits.len() {
            0 => Err(Unresolved::Missing(LoadError::at(
                format!(
                    "cannot find module `{module}`: no `{file}` beside `{}`{}",
                    from.display(),
                    if self.search.is_empty() {
                        " and no `-L` search directory was given".to_string()
                    } else {
                        format!(
                            " or in {} or below",
                            self.search
                                .iter()
                                .map(|d| format!("`{}`", d.display()))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                ),
                from,
            ))),
            1 => Ok(hits.into_iter().next().expect("one hit")),
            _ => Err(Unresolved::Refused(LoadError::at(
                format!(
                    "module `{module}` is in two search directories ({}) — that is an \
                     error, not a precedence: remove one copy or drop one `-L`",
                    hits.iter().map(|p| format!("`{}`", p.display())).collect::<Vec<_>>().join(", ")
                ),
                from,
            ))),
        }
    }
}

/// The file `import <module>;` would load from outside any file: the
/// search directories, then the directories below them, as [`Walk::resolve`]
/// does (`heather check list`, docs/infrastructure/cli-design.md §4.2).
pub fn find_module(module: &str, search: &[PathBuf]) -> Result<PathBuf, String> {
    let none = HashMap::new();
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays: &none,
        provided: &[],
        done: HashMap::new(),
        scan_cache: HashMap::new(),
        resident: None,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
    };
    match w.resolve(module, Path::new("")) {
        Ok(p) => Ok(p),
        Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => Err(e.msg),
    }
}

/// Every module name the search directories (and those below them) answer,
/// sorted, for a did-you-mean.
pub fn module_names(search: &[PathBuf]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for dir in search {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for e in entries.flatten() {
                let p = e.path();
                if p.extension().is_some_and(|x| x == "hthr")
                    && let Some(stem) = p.file_stem().and_then(|s| s.to_str())
                {
                    names.push(stem.to_string());
                }
            }
        }
    }
    if let Ok((below, _)) = files_below(search) {
        names.extend(below.into_keys());
    }
    names.sort();
    names.dedup();
    names
}

/// Why an import did not resolve. Only a `Missing` name may be left to a
/// caller that provides it; an ambiguous one, or a directory that couldn't be
/// read, is refused whoever provides the name.
enum Unresolved {
    Missing(LoadError),
    Refused(LoadError),
}

/// Index every `.hthr` file in every directory below `search`, depth-first in
/// name order, leaving out those that are search directories themselves (which
/// already answered in the upper tier) and hidden ones: a dot-directory is a
/// tool's (`.git`, a cache, a worktree checkout holding a second copy of the
/// whole library), never a module family.
fn files_below(search: &[PathBuf]) -> Result<(HashMap<String, Vec<PathBuf>>, Vec<PathBuf>), LoadError> {
    let canonical = |d: &Path| d.canonicalize().unwrap_or_else(|_| d.to_path_buf());
    let mut seen: std::collections::HashSet<PathBuf> = search.iter().map(|d| canonical(d)).collect();
    let mut index: HashMap<String, Vec<PathBuf>> = HashMap::new();
    let mut dirs: Vec<PathBuf> = Vec::new();
    for root in search {
        let (mut pending, _) = read_dir_entries(root)?;
        pending.reverse();
        while let Some(dir) = pending.pop() {
            let include = seen.insert(canonical(&dir));
            let (children, files) = read_dir_entries(&dir)?;
            if include {
                dirs.push(dir);
                for file in files {
                    if let Some(stem) = file.file_stem().and_then(|s| s.to_str()) {
                        index.entry(stem.to_string()).or_default().push(file);
                    }
                }
            }
            pending.extend(children.into_iter().rev());
        }
    }
    Ok((index, dirs))
}

fn read_dir_entries(dir: &Path) -> Result<(Vec<PathBuf>, Vec<PathBuf>), LoadError> {
    // A search directory that doesn't exist has nothing below it: the upper
    // tier already treats it as holding no modules.
    if !dir.is_dir() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut dirs = Vec::new();
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir)
        .map_err(|e| LoadError::new(format!("cannot read directory `{}`: {e}", dir.display())))?
    {
        let entry = entry.map_err(|e| LoadError::new(format!("cannot read directory `{}`: {e}", dir.display())))?;
        let kind = entry.file_type().map_err(|e| {
            LoadError::new(format!("cannot inspect entry in directory `{}`: {e}", dir.display()))
        })?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if kind.is_dir() && !name_str.starts_with('.') {
            dirs.push(entry.path());
        } else if (kind.is_file() || (kind.is_symlink() && entry.path().is_file())) && name_str.ends_with(".hthr") {
            files.push(entry.path());
        }
    }
    dirs.sort();
    files.sort();
    Ok((dirs, files))
}

/// The module name of a file: its stem, which must be an identifier.
fn module_name(path: &Path) -> Result<String, LoadError> {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| LoadError::new(format!("`{}` has no file name", path.display())))?;
    let ok = !stem.is_empty()
        && stem.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !ok {
        return Err(LoadError::at(
            format!(
                "`{}` cannot be a module: a module is named by its file stem, which \
                 must be an identifier",
                path.display()
            ),
            path,
        ));
    }
    Ok(stem.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_and_uncached_loaders_return_real_matching_sha256_hashes() {
        let dir = std::env::temp_dir().join(format!("heather-loader-hashes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let dep = dir.join("dep.hthr");
        let root = dir.join("root.hthr");
        std::fs::write(&dep, "fn helper() → Nat { 1 }\n").unwrap();
        std::fs::write(&root, "import dep;\nfn main() → Nat { dep::helper() }\n").unwrap();

        let (mods_none, hashes_none, extra_none) =
            load_extra_then_cached(&root, &[dir.clone()], &["dep"], None).map_err(|e| e.msg).unwrap();
        let mut cache = ResidentScanCache::default();
        let (mods_some, hashes_some, extra_some) =
            load_extra_then_cached(&root, &[dir.clone()], &["dep"], Some(&mut cache)).map_err(|e| e.msg).unwrap();

        assert_eq!(extra_none, extra_some);
        assert_eq!(mods_none.len(), mods_some.len());
        assert_eq!(hashes_none, hashes_some);
        for (m, h) in mods_none.iter().zip(hashes_none.iter()) {
            assert_ne!(*h, [0u8; 32], "module `{}` got placeholder zero hash", m.name);
            assert_eq!(*h, heather_cache::sha256::sha256(m.src.as_bytes()));
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
