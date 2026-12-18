//! The import loader (docs/language/modules-design.md §3): from a root file, the
//! transitive closure of its imports, deduplicated and topologically ordered.
//!
//! A flat module uses its file stem. Package members use paths such as
//! `regex/dfa` for `regex::dfa`. An explicit import names the entire module.
//! In an expression such as `regex::dfa::run`, the final segment names a
//! declaration, so the loader probes the preceding segments for a module.
//!
//! Strict walks report cycles on the active path. Cycle-tolerant walks
//! retain both edges and group modules into strongly connected components
//! for elaboration. Discovering membership in the implicit common prelude
//! always tolerates cycles. The caller's policy applies to the root closure.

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
        let cwd = std::env::current_dir().unwrap_or_default();
        let stdlib = crate::toolchain::stdlib_dir(&cwd);
        self.lint_profile_with(stdlib.as_deref())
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
    } else if msg.contains("cannot be a module")
        || msg.contains("has no file name")
        || msg.contains("cannot use `super`")
        || msg.contains("too many `super::`")
        || msg.contains("relative segment")
        || msg.contains("cannot import `self`")
    {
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
        paths: WalkPaths::default(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
        allow_cycles: false,
    };
    w.visit(root)?;
    let hashes = if w.src_hashes.len() == w.out.len() {
        w.src_hashes
    } else {
        w.out.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect()
    };
    Ok((w.out, hashes))
}

/// Resolve support roots in the client's context on every request. The
/// same ordered roots can reuse the checker's validated graph, including
/// the strict walk's decision to retry with cycles. A source comparison
/// still runs for every file, even if its size and mtime are unchanged.
pub fn load_resident_with_support(
    root: &Path, search: &[PathBuf], extra: &[&str], resident: &mut ResidentScanCache,
) -> Result<(Vec<Module>, Vec<[u8; 32]>, usize, Option<CyclicGraph>), LoadError> {
    let from = root.canonicalize()
        .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", root.display()), root))?;
    let none = HashMap::new();
    let mut resolver = walk_cached(&[], search, &none, None, false)?;
    let mut paths = Vec::with_capacity(extra.len());
    for module in extra {
        let path = resolver.resolve(module, &from)
            .map_err(|e| match e { Unresolved::Missing(e) | Unresolved::Refused(e) => e })?;
        paths.push(path.canonicalize()
            .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", path.display()), &path))?);
    }
    let roots: Vec<_> = paths.iter().map(PathBuf::as_path).chain([from.as_path()]).collect();
    match load_check_graph_cached(&roots, search, resident)? {
        CheckGraph::Acyclic(g) => {
            // Each root follows all its dependencies, including when a
            // later support root was already visited by an earlier one.
            let base = g.graph.modules.iter().rposition(|m| paths.contains(&m.path))
                .map_or(0, |i| i + 1);
            Ok((g.graph.modules.clone(), g.src_hashes.clone(), base, None))
        }
        CheckGraph::Cyclic(g) => {
            let hashes = g.graph.modules.iter().map(|m| resident.source_hash(m)).collect();
            Ok((g.graph.modules.clone(), hashes, 0, Some((*g).clone())))
        }
    }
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
        paths: WalkPaths::default(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
        allow_cycles: false,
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

/// Like [`load_extra_then_cached`], but allows file-level import cycles and
/// returns the strongly connected components in topological order plus
/// precomputed source SHA-256 digests.
pub fn load_extra_then_cyclic(
    root: &Path,
    search: &[PathBuf],
    extra: &[&str],
) -> Result<(CyclicGraph, Vec<[u8; 32]>), LoadError> {
    load_extra_then_cyclic_cached(root, search, extra, None)
}

/// The tolerant retry can reuse scans from the strict walk and previous
/// requests. Walk still checks the actual contents of every file.
pub fn load_extra_then_cyclic_cached(
    root: &Path,
    search: &[PathBuf],
    extra: &[&str],
    resident: Option<&mut ResidentScanCache>,
) -> Result<(CyclicGraph, Vec<[u8; 32]>), LoadError> {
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
        paths: WalkPaths::default(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
        allow_cycles: true,
    };
    for module in extra {
        match w.resolve(module, &from) {
            Ok(path) => w.visit(&path)?,
            Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => return Err(e),
        }
    }
    w.visit(&from)?;
    let hashes = if w.resident.is_some() {
        w.src_hashes
    } else {
        w.out.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect()
    };
    let at: HashMap<&str, usize> =
        w.out.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let imports: Vec<Vec<usize>> =
        w.imports.iter().map(|names| names.iter().map(|n| at[n.as_str()]).collect()).collect();
    let names: Vec<&str> = w.out.iter().map(|m| m.name.as_str()).collect();
    let sccs = tarjan_sccs(w.out.len(), &imports, &names);
    Ok((
        CyclicGraph { graph: Graph { modules: w.out, imports, raw_imports: w.raw_imports }, sccs },
        hashes,
    ))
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

/// A cycle-tolerant module import graph paired with its strongly connected
/// components in topological order (`docs/language/package-order-independence-design.md`
/// §1, §9 Stage 1a).
#[derive(Clone)]
pub struct CyclicGraph {
    pub graph: Graph,
    /// Strongly connected components of `graph`, dependencies before
    /// dependents. Each SCC holds indices into `graph.modules` sorted
    /// canonically by module name. An acyclic graph produces one 1-element
    /// SCC per module.
    pub sccs: Vec<Vec<usize>>,
}

impl CyclicGraph {
    /// Consume the graph in dependency order, keeping mutually importing
    /// modules together even when the DFS visited other dependencies between them.
    pub fn into_components(self) -> Vec<Vec<Module>> {
        let mut modules: Vec<_> = self.graph.modules.into_iter().map(Some).collect();
        self.sccs.into_iter().map(|group| {
            group.into_iter().map(|i| modules[i].take().expect("SCCs partition the graph")).collect()
        }).collect()
    }


    /// True if any strongly connected component has more than one module (or a
    /// module has a self-edge).
    pub fn has_cycles(&self) -> bool {
        self.sccs.iter().any(|c| c.len() > 1)
            || self.graph.imports.iter().enumerate().any(|(i, deps)| deps.contains(&i))
    }
}

pub use heather_elab::import_graph::tarjan_sccs;

/// Load `roots` and their transitive import closure, allowing file-level
/// import cycles and returning the strongly connected components in
/// topological order (`docs/language/package-order-independence-design.md` §1).
pub fn load_cyclic_graph(roots: &[&Path], search: &[PathBuf]) -> Result<CyclicGraph, LoadError> {
    load_cyclic_graph_with_overlays(roots, search, &HashMap::new())
}

/// [`load_cyclic_graph`] with optional in-memory source overlays (keyed by
/// canonical path).
pub fn load_cyclic_graph_with_overlays(
    roots: &[&Path],
    search: &[PathBuf],
    overlays: &HashMap<PathBuf, String>,
) -> Result<CyclicGraph, LoadError> {
    let w = load_many_inner_mode(roots, search, overlays, true)?;
    let at: HashMap<&str, usize> =
        w.out.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let imports: Vec<Vec<usize>> =
        w.imports.iter().map(|names| names.iter().map(|n| at[n.as_str()]).collect()).collect();
    let names: Vec<&str> = w.out.iter().map(|m| m.name.as_str()).collect();
    let sccs = tarjan_sccs(w.out.len(), &imports, &names);
    Ok(CyclicGraph {
        graph: Graph { modules: w.out, imports, raw_imports: w.raw_imports },
        sccs,
    })
}

/// Persistent in-memory cache of scanned source files and resolved import
/// graphs for a resident check server: avoids re-walking search directories,
/// re-running `leading_imports`/`written_paths`, and re-hashing unchanged files.
#[derive(Default)]
pub struct ResidentScanCache {
    files: HashMap<PathBuf, CachedSource>,
    graphs: HashMap<(Vec<PathBuf>, Vec<PathBuf>), ResidentGraph>,
}

impl ResidentScanCache {
    /// A different request may have changed this path since discovery.
    /// Match the actual bytes, including for files supplied by the caller.
    pub fn source_hash(&self, m: &Module) -> [u8; 32] {
        self.files.get(&m.path).filter(|f| f.src == m.src)
            .map_or_else(|| heather_cache::sha256::sha256(m.src.as_bytes()), |f| f.src_hash)
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct ScannedSource {
    /// `(raw_module, alias, tactic)` for each leading import, kept relative so
    /// [`Walk::visit`] / [`Walk::reaches`] resolve `self::` / `super::`
    /// against the file's canonical module name.
    leading: Vec<(String, Option<String>, bool)>,
    written: Vec<String>,
}

fn scan_source(src: &str) -> ScannedSource {
    let leading = heather_syntax::leading_imports(src)
        .into_iter()
        .map(|imp| (imp.module, imp.alias.map(|(a, _)| a), imp.tactic))
        .collect();
    let written = heather_syntax::written_paths(src);
    ScannedSource { leading, written }
}

struct CachedSource {
    src: String,
    src_hash: [u8; 32],
    scan: ScannedSource,
}

struct ResidentGraph {
    graph: CheckGraph,
    dir_mtimes: Vec<(PathBuf, Option<std::time::SystemTime>)>,
    scans: Vec<ScannedSource>,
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

/// Resident checks try the strict loader first. Only a real import cycle
/// selects the tolerant walk, which also follows cyclic written paths.
#[derive(Clone)]
pub enum CheckGraph {
    Acyclic(std::sync::Arc<CachedGraph>),
    Cyclic(std::sync::Arc<CyclicGraph>),
}

impl CheckGraph {
    fn modules(&self) -> &[Module] {
        match self {
            Self::Acyclic(g) => &g.graph.modules,
            Self::Cyclic(g) => &g.graph.modules,
        }
    }
}

pub fn load_graph_cached(
    roots: &[&Path],
    search: &[PathBuf],
    resident: &mut ResidentScanCache,
) -> Result<std::sync::Arc<CachedGraph>, LoadError> {
    match load_cached(roots, search, resident, false)? {
        CheckGraph::Acyclic(g) => Ok(g),
        CheckGraph::Cyclic(_) => unreachable!("strict walk"),
    }
}

/// Validate directory mtimes and source bytes on both paths. A body-only
/// edit updates the graph by copy-on-write, preserving SCCs but invalidating
/// any weak references to the previous source snapshot.
pub fn load_check_graph_cached(
    roots: &[&Path],
    search: &[PathBuf],
    resident: &mut ResidentScanCache,
) -> Result<CheckGraph, LoadError> {
    load_cached(roots, search, resident, true)
}

fn load_cached(
    roots: &[&Path],
    search: &[PathBuf],
    resident: &mut ResidentScanCache,
    check: bool,
) -> Result<CheckGraph, LoadError> {
    let key: (Vec<PathBuf>, Vec<PathBuf>) =
        (roots.iter().map(|p| p.to_path_buf()).collect(), search.to_vec());

    let mut reuse = false;
    if let Some(entry) = resident.graphs.get_mut(&key)
        && (check || matches!(entry.graph, CheckGraph::Acyclic(_)))
    {
        let dirs_ok = entry.dir_mtimes.iter().all(|(d, m)| dir_mtime(d) == *m);
        if dirs_ok {
            let mut valid = true;
            let mut updates: Vec<(usize, String, [u8; 32])> = Vec::new();
            for (i, m) in entry.graph.modules().iter().enumerate() {
                let Ok(new_src) = std::fs::read_to_string(&m.path) else {
                    valid = false;
                    break;
                };
                if new_src != m.src {
                    let scan = scan_source(&new_src);
                    if scan != entry.scans[i] {
                        valid = false;
                        break;
                    }
                    let h = heather_cache::sha256::sha256(new_src.as_bytes());
                    resident.files.insert(
                        m.path.clone(),
                        CachedSource { src: new_src.clone(), src_hash: h, scan },
                    );
                    updates.push((i, new_src, h));
                }
            }
            if valid {
                if !updates.is_empty() {
                    match &mut entry.graph {
                        CheckGraph::Acyclic(g) => {
                            let g = std::sync::Arc::make_mut(g);
                            for (i, src, h) in updates {
                                g.graph.modules[i].src = src;
                                g.src_hashes[i] = h;
                            }
                        }
                        CheckGraph::Cyclic(g) => {
                            let g = std::sync::Arc::make_mut(g);
                            for (i, src, _) in updates {
                                g.graph.modules[i].src = src;
                            }
                        }
                    }
                }
                reuse = true;
            }
        }
    }
    if reuse {
        return Ok(resident.graphs.get(&key).expect("validated").graph.clone());
    }

    let none = HashMap::new();
    let w = match walk_cached(roots, search, &none, Some(resident), false) {
        Err(e) if check && e.code() == "load/import-cycle" =>
            walk_cached(roots, search, &none, Some(resident), true)?,
        other => other?,
    };
    let at: HashMap<&str, usize> = w.out.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let imports = w.imports.iter().map(|names| names.iter().map(|n| at[n.as_str()]).collect()).collect();
    let scans: Vec<ScannedSource> = w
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
    let graph = Graph { modules: w.out, imports, raw_imports: w.raw_imports };
    let cached = if w.allow_cycles {
        let names = graph.modules.iter().map(|m| m.name.as_str()).collect::<Vec<_>>();
        let sccs = tarjan_sccs(names.len(), &graph.imports, &names);
        CheckGraph::Cyclic(std::sync::Arc::new(CyclicGraph { graph, sccs }))
    } else {
        CheckGraph::Acyclic(std::sync::Arc::new(CachedGraph { graph, src_hashes: w.src_hashes }))
    };
    if resident.graphs.len() >= 64 {
        resident.graphs.clear();
    }
    resident.graphs.insert(key, ResidentGraph { graph: cached.clone(), dir_mtimes, scans });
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
    load_many_inner_mode(roots, search, overlays, false)
}

fn load_many_inner_mode<'a>(
    roots: &[&Path],
    search: &'a [PathBuf],
    overlays: &'a HashMap<PathBuf, String>,
    allow_cycles: bool,
) -> Result<Walk<'a>, LoadError> {
    walk_cached(roots, search, overlays, None, allow_cycles)
}

fn walk_cached<'a>(
    roots: &[&Path],
    search: &'a [PathBuf],
    overlays: &'a HashMap<PathBuf, String>,
    resident: Option<&'a mut ResidentScanCache>,
    allow_cycles: bool,
) -> Result<Walk<'a>, LoadError> {
    let mut w = Walk {
        search,
        below_files: None,
        below_dirs: Vec::new(),
        overlays,
        provided: &[],
        done: HashMap::new(),
        paths: WalkPaths::default(),
        scan_cache: HashMap::new(),
        resident,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
        allow_cycles,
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
    /// Canonical path → cached [`ScannedSource`] so `reaches` never re-reads
    /// or re-scans a file already read.
    scan_cache: HashMap<PathBuf, ScannedSource>,
    paths: WalkPaths,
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
    /// When true, back-edges in the import graph are recorded without failing,
    /// allowing strongly connected components of mutually importing files
    /// (`docs/language/package-order-independence-design.md` §1).
    allow_cycles: bool,
}

/// Many import edges reach the same handful of directories. Resolve each
/// spelling once per walk, including during prelude discovery. Nothing here
/// survives into another request or substitutes for reading source bytes.
#[derive(Default)]
struct WalkPaths {
    canonical: HashMap<std::ffi::OsString, PathBuf>,
    packages: HashMap<PathBuf, Option<(PathBuf, String)>>,
    files: HashMap<std::ffi::OsString, bool>,
}

impl WalkPaths {
    fn canonical(&mut self, path: &Path) -> std::io::Result<PathBuf> {
        if let Some(p) = self.canonical.get(path.as_os_str()) { return Ok(p.clone()); }
        let p = path.canonicalize()?;
        self.canonical.insert(path.as_os_str().to_owned(), p.clone());
        Ok(p)
    }

    fn package(&mut self, path: &Path) -> Option<(PathBuf, String)> {
        let dir = path.parent()?;
        if let Some(pkg) = self.packages.get(dir) { return pkg.clone(); }
        let pkg = package_root_for(path);
        self.packages.insert(dir.to_owned(), pkg.clone());
        pkg
    }

    fn is_file(&mut self, path: &Path) -> bool {
        if let Some(&v) = self.files.get(path.as_os_str()) { return v; }
        let v = path.is_file();
        self.files.insert(path.as_os_str().to_owned(), v);
        v
    }
}

impl Walk<'_> {
    fn visit(&mut self, path: &Path) -> Result<(), LoadError> {
        let canon = self.paths.canonical(path)
            .map_err(|e| LoadError::at(format!("cannot read `{}`: {e}", path.display()), path))?;
        if self.done.contains_key(&canon) {
            return Ok(());
        }
        if let Some(i) = self.stack.iter().position(|(p, _)| *p == canon) {
            if self.allow_cycles {
                return Ok(());
            }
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
        if self.allow_cycles {
            self.by_name.insert(name.clone(), canon.clone());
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
        let (scan, src_hash) = if let Some(res) = self.resident.as_deref_mut() {
            if let Some(cached) = res.files.get(&canon)
                && cached.src == src
            {
                let s = cached.scan.clone();
                let h = cached.src_hash;
                self.scan_cache.insert(canon.clone(), s.clone());
                (s, h)
            } else {
                let s = scan_source(&src);
                let h = heather_cache::sha256::sha256(src.as_bytes());
                self.scan_cache.insert(canon.clone(), s.clone());
                res.files.insert(
                    canon.clone(),
                    CachedSource { src: src.clone(), src_hash: h, scan: s.clone() },
                );
                (s, h)
            }
        } else if let Some(cached) = self.scan_cache.get(&canon) {
            (cached.clone(), [0u8; 32])
        } else {
            let s = scan_source(&src);
            self.scan_cache.insert(canon.clone(), s.clone());
            (s, [0u8; 32])
        };
        let ScannedSource { leading, written: written_all } = scan;
        let mut raw_imports: Vec<String> = Vec::new();
        let mut bound_quals: Vec<String> = Vec::new();
        let mut imports: Vec<(String, PathBuf)> = Vec::new();
        for (raw_mod, alias, tactic) in leading {
            let module = heather_elab::resolve_relative_module_name(&name, &raw_mod)
                .map_err(|msg| LoadError::at(msg, path))?;
            if !tactic {
                let short = alias
                    .as_deref()
                    .unwrap_or_else(|| heather_elab::module_leaf(&module));
                if !bound_quals.iter().any(|q| q == short) {
                    bound_quals.push(short.to_string());
                }
            }
            if module == heather_elab::PRELUDE_MODULE {
                continue;
            }
            raw_imports.push(module.clone());
            match self.resolve(&module, &canon) {
                Ok(path) => imports.push((module, path)),
                Err(Unresolved::Missing(_)) if self.provided.contains(&module.as_str()) => {}
                Err(Unresolved::Missing(e) | Unresolved::Refused(e)) => return Err(e),
            }
        }
        let common = self.common_prelude()?;
        // The paths it writes (`fs::read`, `regex::dfa::accepts`, `super::dfa::run`):
        // each that names a module is loaded for it without an import, visible
        // qualified only (docs/language/modules-design.md §3.8, module-paths-design.md §3).
        // Probe prefixes longest-first so `regex::dfa::accepts` picks `regex/dfa`
        // over `regex`, while `m::f::pos` falls back to `m`. A single-segment
        // candidate already bound as a direct import's short qualifier (leaf or
        // `as` alias) names that import, never an unrelated top-level module.
        for written in written_all {
            let mut candidate: &str = &written;
            loop {
                if let Some(canon_mod) = heather_elab::resolve_relative_prefix(&name, candidate) {
                    if canon_mod == name
                        || canon_mod == heather_elab::PRELUDE_MODULE
                        || imports.iter().any(|(m, _)| *m == canon_mod)
                        || (!candidate.contains("::")
                            && candidate != "self"
                            && candidate != "super"
                            && bound_quals.iter().any(|q| q == &canon_mod))
                    {
                        break;
                    }
                    // A path naming a module that imports this one is a function's
                    // or a type's (`nat::rec` read in a module `nat` imports): no cycle
                    // when strict DAG loading is active. Under cycle-tolerant loading,
                    // qualified references participate in cyclic closures too.
                    if let Ok(path) = self.resolve(&canon_mod, &canon) {
                        if self.allow_cycles || !self.reaches(&path, &canon) {
                            if !raw_imports.contains(&canon_mod) {
                                raw_imports.push(canon_mod.clone());
                            }
                            imports.push((canon_mod, path));
                        }
                        break;
                    }
                }
                match candidate.rsplit_once("::") {
                    Some((shorter, _)) => candidate = shorter,
                    None => break,
                }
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
        let dep_names: Vec<String> = imports
            .into_iter()
            .map(|(dep_name, dep)| {
                let dep_canon = self.paths.canonical(&dep).expect("visited");
                self.done
                    .get(&dep_canon)
                    .cloned()
                    .or_else(|| {
                        self.stack
                            .iter()
                            .find(|(p, _)| *p == dep_canon)
                            .map(|(_, n)| n.clone())
                    })
                    .unwrap_or(dep_name)
            })
            .collect();
        self.imports.push(dep_names);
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
            let Ok(canon) = self.paths.canonical(&next) else { continue };
            if canon == from || self.stack.iter().any(|(p, _)| *p == canon) {
                return true;
            }
            if self.done.contains_key(&canon) || !seen.insert(canon.clone()) {
                continue;
            }
            let scan = if let Some(cached) = self.scan_cache.get(&canon) {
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
                    let s = cached.scan.clone();
                    self.scan_cache.insert(canon.clone(), s.clone());
                    s
                } else {
                    let s = scan_source(&src);
                    if let Some(res) = self.resident.as_deref_mut() {
                        let h = heather_cache::sha256::sha256(src.as_bytes());
                        res.files.insert(
                            canon.clone(),
                            CachedSource { src, src_hash: h, scan: s.clone() },
                        );
                    }
                    self.scan_cache.insert(canon.clone(), s.clone());
                    s
                }
            };
            let ScannedSource { leading, written: written_all } = scan;
            let name = module_name(&canon).unwrap_or_default();
            let mut bound_quals: Vec<String> = Vec::new();
            for (raw_dep, alias, tactic) in leading {
                let Ok(dep) = heather_elab::resolve_relative_module_name(&name, &raw_dep) else {
                    continue;
                };
                if !tactic {
                    let short = alias
                        .as_deref()
                        .unwrap_or_else(|| heather_elab::module_leaf(&dep));
                    if !bound_quals.iter().any(|q| q == short) {
                        bound_quals.push(short.to_string());
                    }
                }
                if let Ok(dep) = self.resolve(&dep, &canon) {
                    todo.push(dep);
                }
            }
            for written in written_all {
                let mut candidate: &str = &written;
                loop {
                    if let Some(canon_mod) = heather_elab::resolve_relative_prefix(&name, candidate) {
                        if canon_mod == name
                            || canon_mod == heather_elab::PRELUDE_MODULE
                            || (!candidate.contains("::")
                                && candidate != "self"
                                && candidate != "super"
                                && bound_quals.iter().any(|q| q == &canon_mod))
                        {
                            break;
                        }
                        if let Ok(dep) = self.resolve(&canon_mod, &canon) {
                            todo.push(dep);
                            break;
                        }
                    }
                    match candidate.rsplit_once("::") {
                        Some((shorter, _)) => candidate = shorter,
                        None => break,
                    }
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
                        paths: std::mem::take(&mut self.paths),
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
                        // Discovery only needs membership. The outer walk
                        // enforces its cycle policy on reachable imports.
                        allow_cycles: true,
                    };
                    let res = inner.visit(&path);
                    self.below_files = inner.below_files;
                    self.below_dirs = inner.below_dirs;
                    self.paths = inner.paths;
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

    /// Resolve a module path (canonical `"regex/dfa"` or surface `"regex::dfa"`
    /// or single-segment `"nat"`) from `from`.
    ///
    /// Multi-segment paths (`a::b::c`) resolve the root `a.hthr` (preferring
    /// `from`'s own enclosing package root if it is `a`), then look up
    /// `<dir>/a/b/c.hthr` directly without a recursive scan
    /// (`docs/language/module-paths-design.md` §2.2).
    ///
    /// Single-segment paths (`m`) check: enclosing package root if its name is
    /// `m`, then `from`'s directory (only when `from` is not inside a package
    /// subtree), then `-L` dirs, then directories below `-L` (excluding
    /// package subtrees `<pkg>/` that have a sibling `<pkg>.hthr`). Within
    /// either search tier, two hits are an error rather than a precedence.
    fn resolve(&mut self, module: &str, from: &Path) -> Result<PathBuf, Unresolved> {
        let canon_mod = heather_elab::canonical_module_name(module);
        if let Some((root, tail)) = canon_mod.split_once('/') {
            let root_file = if self.paths.is_file(from) && module_name(from).ok().as_deref() == Some(root) {
                from.to_path_buf()
            } else if let Some((pkg_file, pkg_name)) = self.paths.package(from)
                && pkg_name == root
            {
                pkg_file
            } else {
                self.resolve_single(root, from)?
            };
            let base = root_file
                .parent()
                .ok_or_else(|| Unresolved::Missing(LoadError::at(
                    format!("cannot find submodule `{}`: package root `{}` has no parent directory", heather_elab::surface_module_name(&canon_mod), root_file.display()),
                    from,
                )))?;
            let mut sub = base.join(root);
            let segments: Vec<&str> = tail.split('/').collect();
            for seg in &segments[..segments.len() - 1] {
                sub.push(seg);
            }
            sub.push(format!("{}.hthr", segments[segments.len() - 1]));
            if self.paths.is_file(&sub) {
                return Ok(sub);
            }
            return Err(Unresolved::Missing(LoadError::at(
                format!(
                    "cannot find module `{}`: expected `{}` beside package root `{}`",
                    heather_elab::surface_module_name(&canon_mod),
                    sub.display(),
                    root_file.display(),
                ),
                from,
            )));
        }
        self.resolve_single(&canon_mod, from)
    }

    fn resolve_single(&mut self, module: &str, from: &Path) -> Result<PathBuf, Unresolved> {
        let file = format!("{module}.hthr");
        let enclosing = if from.as_os_str().is_empty() { None } else { self.paths.package(from) };
        if let Some((pkg_file, pkg_name)) = &enclosing
            && pkg_name == module
        {
            return Ok(pkg_file.clone());
        }
        if enclosing.is_none()
            && let Some(dir) = from.parent()
        {
            let p = dir.join(&file);
            if self.paths.is_file(&p) {
                return Ok(p);
            }
        }
        let mut hits: Vec<PathBuf> = self
            .search
            .iter()
            .map(|d| d.join(&file))
            .filter(|p| self.paths.is_file(p) && self.paths.package(p).is_none())
            .collect();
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
            0 => {
                // Helpful error when a file inside a package subtree writes a
                // bare sibling import (`import dfa;` instead of `import regex::dfa;`).
                if let Some((_, pkg_name)) = enclosing
                    && let Some(dir) = from.parent()
                {
                    let sib = dir.join(&file);
                    if sib.is_file()
                        && let Ok(full) = module_name(&sib)
                    {
                        return Err(Unresolved::Refused(LoadError::at(
                            format!(
                                "`{module}` is a submodule of package `{pkg_name}` (`{}`): \
                                 write `import {};`",
                                sib.display(),
                                heather_elab::surface_module_name(&full),
                            ),
                            from,
                        )));
                    }
                }
                Err(Unresolved::Missing(LoadError::at(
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
                )))
            }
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
        paths: WalkPaths::default(),
        scan_cache: HashMap::new(),
        resident: None,
        stack: Vec::new(),
        out: Vec::new(),
        imports: Vec::new(),
        raw_imports: Vec::new(),
        src_hashes: Vec::new(),
        by_name: HashMap::new(),
        common: None,
        allow_cycles: false,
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
        if in_package_tree(&root.join("_")) {
            continue;
        }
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
            // A directory with a sibling `<dir>.hthr` is a package root's
            // submodule tree (`docs/language/module-paths-design.md` §2.1):
            // its files are addressed via `<pkg>::…` and never enter the
            // flat-stem namespace.
            let p = entry.path();
            if !p.with_extension("hthr").is_file() {
                dirs.push(p);
            }
        } else if (kind.is_file() || (kind.is_symlink() && entry.path().is_file())) && name_str.ends_with(".hthr") {
            files.push(entry.path());
        }
    }
    dirs.sort();
    files.sort();
    Ok((dirs, files))
}

fn is_valid_ident(s: &str) -> bool {
    !s.is_empty()
        && s.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// If `path` lies inside a package subtree `<pkg>/…` (where a sibling file
/// `<pkg>.hthr` exists beside an ancestor directory `<pkg>`), return the
/// **outermost** such `(pkg_file, pkg_name)` pair.
///
/// Stops walking upward at the filesystem root or any dot-directory.
fn package_root_for(path: &Path) -> Option<(PathBuf, String)> {
    let mut best: Option<(PathBuf, String)> = None;
    let mut cur = path.parent()?;
    loop {
        let Some(name) = cur.file_name().and_then(|s| s.to_str()) else { break };
        if name.starts_with('.') {
            break;
        }
        if !is_valid_ident(name) {
            break;
        }
        if let Some(parent) = cur.parent() {
            let sibling = parent.join(format!("{name}.hthr"));
            if sibling.is_file() {
                best = Some((sibling, name.to_string()));
            }
            cur = parent;
        } else {
            break;
        }
    }
    best
}

/// Whether `path` sits inside a `<pkg>/` submodule tree owned by a sibling
/// `<pkg>.hthr` package root (`docs/language/module-paths-design.md` §2.1).
pub fn in_package_tree(path: &Path) -> bool {
    package_root_for(path).is_some()
}

/// The canonical module name of a file: `<pkg>/<sub…>/<stem>` when inside a
/// package root `<pkg>.hthr` + `<pkg>/`, otherwise its flat file stem. Every
/// segment must be an ASCII identifier (`docs/language/module-paths-design.md` §2.1).
pub fn module_name(path: &Path) -> Result<String, LoadError> {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| LoadError::new(format!("`{}` has no file name", path.display())))?;
    if !is_valid_ident(stem) || stem == "self" || stem == "super" {
        return Err(LoadError::at(
            format!(
                "`{}` cannot be a module: a module is named by its file stem, which \
                 must be an identifier other than `self` or `super`",
                path.display()
            ),
            path,
        ));
    }
    if let Some((pkg_file, pkg_name)) = package_root_for(path)
        && let Some(pkg_parent) = pkg_file.parent()
        && let Ok(rel) = path.strip_prefix(pkg_parent)
    {
        let mut parts: Vec<String> = Vec::new();
        if let Some(rel_dir) = rel.parent() {
            for comp in rel_dir.components() {
                let s = comp.as_os_str().to_string_lossy();
                parts.push(s.into_owned());
            }
        }
        parts.push(stem.to_string());
        if parts.first().map(String::as_str) == Some(pkg_name.as_str()) {
            return Ok(parts.join("/"));
        }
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

    #[test]
    fn resident_support_tracks_root_order_sibling_resolution_and_cycles() {
        let dir = std::env::temp_dir().join(format!("heather-loader-support-{}", std::process::id()));
        let lib = dir.join("lib");
        let src = dir.join("src");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        let root = src.join("client.hthr");
        let a = lib.join("a.hthr");
        let b = lib.join("b.hthr");
        std::fs::write(&root, "import a;\n").unwrap();
        std::fs::write(&a, "import b;\n").unwrap();
        std::fs::write(&b, "fn number() → Nat { 1 }\n").unwrap();
        let mut cache = ResidentScanCache::default();
        let mut load = |extra: &[&str]| {
            let search = std::slice::from_ref(&lib);
            let (modules, hashes, base, cyclic) = load_resident_with_support(&root, search, extra, &mut cache)
                .map_err(|e| e.msg).unwrap();
            let (expected, keys, prefix) = if let Some(graph) = &cyclic {
                let (fresh, keys) = load_extra_then_cyclic(&root, search, extra).map_err(|e| e.msg).unwrap();
                assert_eq!(graph.graph.imports, fresh.graph.imports);
                assert_eq!(graph.sccs, fresh.sccs);
                (fresh.graph.modules, keys, 0)
            } else {
                load_extra_then_cached(&root, search, extra, None).map_err(|e| e.msg).unwrap()
            };
            assert_eq!(hashes, keys);
            assert_eq!(base, prefix);
            let paths = |ms: Vec<Module>| ms.into_iter().map(|m| m.path).collect::<Vec<_>>();
            assert_eq!(paths(modules), paths(expected));
            cyclic.is_some()
        };
        assert!(!load(&["a", "b"]));
        assert!(!load(&["b", "a"]));
        std::fs::write(&b, "import a;\nfn number() → Nat { 1 }\n").unwrap();
        assert!(load(&["a"]));
        std::fs::write(&b, "import a;\nfn number() → Nat { 2 }\n").unwrap();
        assert!(load(&["a"]));
        std::fs::write(src.join("a.hthr"), "fn local() → Nat { 3 }\n").unwrap();
        assert!(!load(&["a"]));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn cyclic_support_reuses_scans_and_rehashes_an_edited_dependency() {
        let dir = std::env::temp_dir().join(format!("heather-loader-cycle-scan-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let root = dir.join("client.hthr");
        let dep = dir.join("dep.hthr");
        std::fs::write(&root, "import dep;\n").unwrap();
        std::fs::write(dir.join("other.hthr"), "import dep;\n").unwrap();
        let mut cache = ResidentScanCache::default();
        for n in [1, 1, 2] {
            std::fs::write(&dep, format!("import other;\nfn helper() → Nat {{ {n} }}\n")).unwrap();
            let (g, hashes) = load_extra_then_cyclic_cached(&root, std::slice::from_ref(&dir), &["other"], Some(&mut cache))
                .map_err(|e| e.msg).unwrap();
            assert_eq!(hashes.len(), 3);
            for (m, h) in g.graph.modules.iter().zip(hashes) {
                assert_eq!(h, heather_cache::sha256::sha256(&std::fs::read(&m.path).unwrap()));
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn load_cyclic_graph_computes_topological_sccs() {
        let dir = std::env::temp_dir().join(format!("heather-loader-cyclic-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // c -> a <-> b -> d
        std::fs::write(dir.join("d.hthr"), "fn d_fn() → Nat { 0 }\n").unwrap();
        std::fs::write(dir.join("a.hthr"), "import b;\nfn a_fn() → Nat { 1 }\n").unwrap();
        std::fs::write(dir.join("b.hthr"), "import a;\nimport d;\nfn b_fn() → Nat { 2 }\n").unwrap();
        std::fs::write(dir.join("c.hthr"), "import a;\nfn c_fn() → Nat { 3 }\n").unwrap();

        // Strict loader still refuses the cycle.
        let strict = load(&dir.join("c.hthr"), &[dir.clone()]);
        assert!(strict.is_err());

        // Cycle-tolerant loader accepts it and orders SCCs: [d], [a, b], [c].
        let cg = load_cyclic_graph(&[dir.join("c.hthr").as_path()], &[dir.clone()])
            .map_err(|e| e.msg)
            .unwrap();
        assert!(cg.has_cycles());
        let scc_names: Vec<Vec<&str>> = cg
            .sccs
            .iter()
            .map(|c| c.iter().map(|&i| cg.graph.modules[i].name.as_str()).collect())
            .collect();
        assert_eq!(scc_names, vec![vec!["d"], vec!["a", "b"], vec!["c"]]);

        // Both directions of the a <-> b cycle are recorded in `graph.imports`.
        let idx = |n: &str| cg.graph.modules.iter().position(|m| m.name == n).unwrap();
        assert!(cg.graph.imports[idx("a")].contains(&idx("b")));
        assert!(cg.graph.imports[idx("b")].contains(&idx("a")));
        assert!(cg.graph.imports[idx("b")].contains(&idx("d")));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn importing_a_sibling_does_not_load_the_package_facade() {
        let dir = std::env::temp_dir().join(format!("heather-loader-sibling-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("pkg")).unwrap();
        std::fs::write(dir.join("pkg.hthr"), "export import self::missing;\n").unwrap();
        std::fs::write(dir.join("pkg/base.hthr"), "fn one() → Nat { 1 }\n").unwrap();
        let root = dir.join("pkg/client.hthr");
        std::fs::write(&root, "import super::base;\nfn value() → Nat { one() }\n").unwrap();
        for graph in [
            load_graph(&[&root], &[dir.clone()]).map_err(|e| e.msg).unwrap(),
            load_cyclic_graph(&[&root], &[dir.clone()]).map_err(|e| e.msg).unwrap().graph,
        ] {
            assert_eq!(graph.modules.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(),
                       ["pkg/base", "pkg/client"]);
        }
        // A genuine expression path to the parent must still load it.
        std::fs::write(&root, "import super::base;\nfn value() → Nat { super::other() }\n").unwrap();
        let err = load_cyclic_graph(&[&root], &[dir.clone()]).err().expect("missing reexport");
        assert!(err.msg.contains("missing"), "{}", err.msg);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_cyclic_graph_handles_common_prelude_and_acyclic_closures() {
        let dir = std::env::temp_dir().join(format!("heather-loader-cyclic-common-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("common.hthr"), "export core_a::{a_fn};\n").unwrap();
        std::fs::write(dir.join("leaf.hthr"), "fn one() → Nat { 1 }\n").unwrap();
        std::fs::write(dir.join("core_a.hthr"), "import core_b;\nimport leaf;\nfn a_fn() → Nat { one() }\n").unwrap();
        std::fs::write(dir.join("core_b.hthr"), "import core_a;\nfn b_fn() → Nat { 2 }\n").unwrap();
        std::fs::write(dir.join("user.hthr"), "fn u() → Nat { a_fn() }\n").unwrap();

        let cg = load_cyclic_graph(&[dir.join("user.hthr").as_path()], &[dir.clone()])
            .map_err(|e| e.msg)
            .unwrap();
        let idx = |n: &str| cg.graph.modules.iter().position(|m| m.name == n).unwrap();
        // Modules inside `common`'s closure (even cyclic ones like `core_a ↔ core_b`)
        // do not spuriously pull `common` into their SCC, while `user` outside
        // `common`'s closure still gets `common` injected.
        assert!(!cg.graph.imports[idx("common")].contains(&idx("common")));
        assert!(!cg.graph.imports[idx("core_a")].contains(&idx("common")));
        assert!(!cg.graph.imports[idx("core_b")].contains(&idx("common")));
        assert!(cg.graph.imports[idx("user")].contains(&idx("common")));

        // A strict load of a prelude leaf still gets the acyclic fast path.
        let leaf = load_graph(&[&dir.join("leaf.hthr")], &[dir.clone()]).map_err(|e| e.msg).unwrap();
        assert_eq!(leaf.modules.len(), 1);
        assert_eq!(leaf.modules[0].name, "leaf");
        let err = load_graph(&[&dir.join("user.hthr")], &[dir.clone()]).err().expect("reachable cycle");
        assert_eq!(err.code(), "load/import-cycle");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
