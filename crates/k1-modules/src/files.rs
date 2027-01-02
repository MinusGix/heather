//! Resolve one entry's reachable source snapshot in import order.
//! Module paths select files. Namespaces are declared in the files themselves.
use heather_k1::hash::HashMap;
use heather_syntax_v2::{self as syntax, Item, Span};
use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
};

use std::sync::{Arc, OnceLock, RwLock};

#[derive(Clone, Default)]
pub struct Source {
    pub path: PathBuf,
    pub text: String,
    pub name: String,
    pub imports: Vec<String>,
    /// Whether it is part of the library, and not of what is checked.
    pub library: bool,
    /// Whether this file was requested directly, so its `test theorem`s are checked.
    pub entry: bool,
    /// Imports that lead nowhere, and lines among them that can't be read. Only
    /// [discover_every] returns a file that has any.
    pub refused: Vec<(Span, String)>,
    /// Lazily memoized SHA-256 digest of `text` so callers never hash unchanged text twice.
    #[doc(hidden)]
    pub cached_hash: OnceLock<[u8; 32]>,
}

impl Source {
    #[inline]
    pub fn text_hash(&self) -> [u8; 32] {
        *self.cached_hash.get_or_init(|| super::digest(self.text.as_bytes()))
    }
}

struct Frame {
    file: Source,
    pending: std::vec::IntoIter<(PathBuf, Span)>,
}
impl Frame {
    fn paths(&self) -> Vec<PathBuf> { self.pending.as_slice().iter().map(|(path, _)| path.clone()).collect() }
}

/// The folders where imports start. A project has its own files and the
/// library. `a::b` is in the library if the project has no `a`.
#[derive(Clone, PartialEq)]
pub struct Roots {
    start: PathBuf,
    /// The folder with `std`, or what to tell someone who imports from it.
    library: Result<PathBuf, String>,
}

impl From<&Path> for Roots {
    fn from(start: &Path) -> Self { Self { start: start.to_owned(), library: Err(String::new()) } }
}
impl From<&PathBuf> for Roots {
    fn from(start: &PathBuf) -> Self { start.as_path().into() }
}

impl Roots {
    pub fn new(start: &Path, library: &Result<PathBuf, String>) -> Result<Self, String> {
        Self { start: start.to_owned(), library: library.clone() }.canonical()
    }

    fn canonical(&self) -> Result<Self, String> {
        let start = canonical(&self.start)?;
        if !start.is_dir() {
            return Err(format!("{}: expected a directory", start.display()));
        }
        let library = self.library.as_deref().map_err(String::clone).and_then(canonical);
        Ok(Self { start, library })
    }

    /// The folder that a file belongs to. One may contain the other.
    fn of(&self, path: &Path) -> &Path {
        match &self.library {
            Ok(library) if path.starts_with(library)
                && !(path.starts_with(&self.start) && self.start.starts_with(library)) => library,
            _ => &self.start,
        }
    }

    /// Whether this file is part of the library and not of what is checked.
    pub fn in_library(&self, path: &Path) -> bool { self.of(path) != self.start }

    /// The primary source root folder.
    pub fn start(&self) -> &Path { &self.start }

    /// The standard library root folder, if configured.
    pub fn library(&self) -> Option<&Path> { self.library.as_deref().ok() }

    /// Canonical module name for a file under these roots.
    pub fn module_name(&self, path: &Path) -> String { module_name(self, path) }

    /// Resolve an import path (`import a::b;` or `self::x` / `super::y`) from `from`.
    pub fn resolve_import_path(&self, from: &Path, names: &[&str]) -> Result<PathBuf, String> {
        resolve_import(self, from, names)
    }

    /// The folder that has the module path `names`, for an import in `from`.
    fn holding(&self, from: &Path, names: &[&str]) -> &Path {
        let own = self.of(from);
        match &self.library {
            // A library file can only import from the library. Looking up
            // each first component on disk would choose the same folder.
            Ok(library) if own != library && !has(own, names[0]) && has(library, names[0]) => library,
            _ => own,
        }
    }

    /// The file of a module, if there is one.
    pub fn locate(&self, module: &[&str]) -> Option<PathBuf> {
        Some(file(self.holding(&self.start, module), module)).filter(|path| path.is_file())
    }

    /// Why there is no module of this name, as further lines of a message.
    pub fn no_module(&self, module: &[&str]) -> String {
        self.advice(&self.start, module, &file(self.holding(&self.start, module), module))
    }

    /// What to write instead of an import that names no file.
    fn advice(&self, from: &Path, names: &[&str], looked: &Path) -> String {
        let library = self.library.as_deref().ok();
        let written = |path: &[&str]| path.join("::");
        let last = names[names.len() - 1];
        if !matches!(names[0], "self" | "super") {
            if from.parent().is_some_and(|dir| dir != self.of(from) && file(dir, names).is_file()) {
                return format!("\nFor the file beside this one, write `import self::{};`", written(names))
            }
            if names.len() == 1 && library.is_some_and(|dir| file(&dir.join("std"), names).is_file()) {
                return format!("\nDid you mean `std::{last}`?")
            }
        }
        let mut found = beside(looked);
        if names.len() == 1 && let Some(library) = library { found.extend(beside(&file(library, names))) }
        if let Some(near) = nearest(last, found.iter().map(String::as_str)) {
            let mut names = names.to_vec();
            *names.last_mut().unwrap() = near;
            return format!("\nDid you mean `{}`?", written(&names))
        }
        // `import std::num::gcd;`, where `gcd` is in the module `std::num`.
        if let [module @ .., name] = names && !module.is_empty() && looked.parent().is_some_and(|dir| dir.with_extension("hthr").is_file()) {
            let module = written(module);
            return format!("\n`{module}` is a module. To choose a name from it, write `import {module}::{{{name}}};`")
        }
        String::new()
    }
}

fn file(root: &Path, module: &[&str]) -> PathBuf {
    let mut path = root.to_owned();
    path.extend(module);
    path.set_extension("hthr");
    path
}

fn has(root: &Path, name: &str) -> bool { root.join(name).is_dir() || file(root, &[name]).is_file() }

/// The modules and folders in the same place as this file.
fn beside(path: &Path) -> Vec<String> {
    let entries = path.parent().and_then(|dir| fs::read_dir(dir).ok()).into_iter().flatten().flatten();
    entries.filter_map(|entry| {
        let name = entry.file_name().into_string().ok()?;
        match name.strip_suffix(".hthr") {
            Some(module) => Some(module.to_owned()),
            None => entry.path().is_dir().then_some(name),
        }
    }).collect()
}

/// The word that `written` was probably meant to be.
pub fn nearest<'a>(written: &str, known: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    // One letter too many, too few or wrong, or two that changed places.
    let distance = |a: &str, b: &str| {
        let (a, b): (Vec<_>, Vec<_>) = (a.chars().collect(), b.chars().collect());
        let mut rows = vec![(0..=b.len()).collect::<Vec<_>>()];
        for i in 0..a.len() {
            let mut row = vec![i + 1];
            for j in 0..b.len() {
                let mut best = (rows[i][j] + usize::from(a[i] != b[j])).min(row[j] + 1).min(rows[i][j + 1] + 1);
                if i > 0 && j > 0 && a[i] == b[j - 1] && a[i - 1] == b[j] { best = best.min(rows[i - 1][j - 1] + 1) }
                row.push(best)
            }
            rows.push(row)
        }
        rows[a.len()][b.len()]
    };
    let near = known.into_iter().map(|word| (distance(written, word), word)).min()?;
    (near.0 <= (written.chars().count() / 3).clamp(1, 3)).then_some(near.1)
}

fn module_name(roots: &Roots, path: &Path) -> String {
    path.strip_prefix(roots.of(path))
        .unwrap_or(path)
        .with_extension("")
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "::")
}

type CanonCache = std::sync::RwLock<HashMap<PathBuf, PathBuf>>;

fn canonical_cached(target: &Path, cache: Option<&CanonCache>) -> io::Result<PathBuf> {
    if let Some(cache) = cache
        && let Ok(guard) = cache.read()
        && let Some(hit) = guard.get(target)
    {
        return Ok(hit.clone());
    }
    let resolved = target.canonicalize()?;
    if let Some(cache) = cache
        && let Ok(mut guard) = cache.write()
    {
        guard.insert(target.to_path_buf(), resolved.clone());
    }
    Ok(resolved)
}

fn resolve_import(roots: &Roots, path: &Path, names: &[&str]) -> Result<PathBuf, String> {
    resolve_import_cached(roots, path, names, None)
}

fn resolve_import_cached(roots: &Roots, path: &Path, names: &[&str], cache: Option<&CanonCache>) -> Result<PathBuf, String> {
    let own = roots.of(path);
    let mut target = roots.holding(path, names).to_owned();
    let mut rest = names;
    if matches!(rest.first(), Some(&"self" | &"super")) {
        target = path.parent().unwrap().to_owned();
        if let ["self", tail @ ..] = rest {
            rest = tail;
        }
        while let ["super", tail @ ..] = rest {
            if target == own || !target.pop() {
                return Err(escapes(own));
            }
            rest = tail;
        }
    }
    if rest.is_empty() {
        return Err("expected module after relative prefix".into());
    }
    target.extend(rest);
    target.set_extension("hthr");
    let fail = |reason: String| format!("cannot import {} ({}): {reason}", names.join("::"), target.display());
    if names[0] == "std" && let Err(missing) = &roots.library && !missing.is_empty() && !target.is_file() {
        return Err(format!("cannot import {}: {missing}", names.join("::")));
    }
    let resolved = canonical_cached(&target, cache).map_err(|e| fail(match e.kind() {
        io::ErrorKind::NotFound => format!("there is no such file{}", roots.advice(path, names, &target)),
        _ => e.to_string(),
    }))?;
    if roots.of(&resolved) != roots.holding(path, names) || !resolved.starts_with(roots.of(&resolved)) {
        return Err(fail(escapes(own)));
    }
    Ok(resolved)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    #[cfg(unix)]
    unix: (i64, i64, i64, i64, u64, u64),
    #[cfg(not(unix))]
    modified: Option<std::time::SystemTime>,
}

impl FileStamp {
    fn of(meta: &fs::Metadata) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Self {
                len: meta.len(),
                unix: (meta.mtime(), meta.mtime_nsec(), meta.ctime(), meta.ctime_nsec(), meta.ino(), meta.dev()),
            }
        }
        #[cfg(not(unix))]
        {
            Self { len: meta.len(), modified: meta.modified().ok() }
        }
    }
}

struct CachedDiskSource {
    stamp: FileStamp,
    text: String,
    hash: [u8; 32],
    raw_imports: Vec<(Vec<String>, Span)>,
    parse_errors: Vec<(Span, String)>,
}

static DISK_FILE_CACHE: OnceLock<RwLock<HashMap<PathBuf, Arc<CachedDiskSource>>>> = OnceLock::new();

fn disk_cache() -> &'static RwLock<HashMap<PathBuf, Arc<CachedDiskSource>>> {
    DISK_FILE_CACHE.get_or_init(|| RwLock::new(HashMap::default()))
}

fn load_disk_source(path: &Path) -> io::Result<Arc<CachedDiskSource>> {
    let meta = fs::metadata(path)?;
    let stamp = FileStamp::of(&meta);
    if let Ok(guard) = disk_cache().read()
        && let Some(hit) = guard.get(path)
        && hit.stamp == stamp
    {
        return Ok(Arc::clone(hit));
    }
    let text = fs::read_to_string(path)?;
    let hash = super::digest(text.as_bytes());
    let (raw_imports, parse_errors) = if text.len() <= u32::MAX as usize {
        let ast = syntax::parse_imports(&text);
        let errors = ast.errors.iter().map(|e| (e.span, e.describe(&text))).collect();
        let mut imports = Vec::new();
        for &id in &ast.roots {
            if let Item::Import(parts) = &ast[id].kind.item {
                let names = parts.iter().map(|n| ast[n.kind].to_owned()).collect();
                imports.push((names, ast[id].span));
            }
        }
        (imports, errors)
    } else {
        (Vec::new(), Vec::new())
    };
    let entry = Arc::new(CachedDiskSource { stamp, text, hash, raw_imports, parse_errors });
    if let Ok(mut guard) = disk_cache().write() {
        if guard.len() >= 8192 {
            guard.clear();
        }
        guard.insert(path.to_path_buf(), Arc::clone(&entry));
    }
    Ok(entry)
}

fn frame_from_disk(
    roots: &Roots,
    path: PathBuf,
    overlays: &BTreeMap<PathBuf, String>,
    cache: Option<&CanonCache>,
) -> Result<Frame, Result<String, io::Error>> {
    if let Some(overlay) = overlays.get(&path) {
        return frame_cached(roots, path, overlay.clone(), cache).map_err(Ok);
    }
    let cached = load_disk_source(&path).map_err(Err)?;
    if cached.text.len() > u32::MAX as usize {
        return Err(Ok(format!("{}: source exceeds 32-bit span limit", path.display())));
    }
    let mut refused = cached.parse_errors.clone();
    let mut pending = Vec::with_capacity(cached.raw_imports.len());
    for (names_owned, span) in &cached.raw_imports {
        let names: Vec<&str> = names_owned.iter().map(String::as_str).collect();
        match resolve_import_cached(roots, &path, &names, cache) {
            Ok(resolved) => pending.push((resolved, *span)),
            Err(reason) => refused.push((*span, reason)),
        }
    }
    let name = module_name(roots, &path);
    Ok(Frame {
        file: Source {
            library: roots.in_library(&path),
            entry: false,
            path,
            text: cached.text.clone(),
            name,
            imports: Vec::new(),
            refused,
            cached_hash: OnceLock::from(cached.hash),
        },
        pending: pending.into_iter(),
    })
}

fn frame(roots: &Roots, path: PathBuf, text: String) -> Result<Frame, String> {
    frame_cached(roots, path, text, None)
}

fn frame_cached(roots: &Roots, path: PathBuf, text: String, cache: Option<&CanonCache>) -> Result<Frame, String> {
    if text.len() > u32::MAX as usize {
        return Err(format!(
            "{}: source exceeds 32-bit span limit",
            path.display()
        ));
    }
    let hash = super::digest(text.as_bytes());
    let ast = syntax::parse_imports(&text);
    let mut refused: Vec<_> = ast.errors.iter().map(|e| (e.span, e.describe(&text))).collect();
    let mut pending = Vec::new();
    for &id in &ast.roots {
        let Item::Import(parts) = &ast[id].kind.item else {
            continue;
        };
        let span = ast[id].span;
        let names: Vec<_> = parts.iter().map(|n| ast[n.kind]).collect();
        match resolve_import_cached(roots, &path, &names, cache) {
            Ok(resolved) => pending.push((resolved, span)),
            Err(reason) => refused.push((span, reason)),
        }
    }
    let name = module_name(roots, &path);
    Ok(Frame {
        file: Source {
            library: roots.in_library(&path),
            entry: false,
            path,
            text,
            name,
            imports: Vec::new(),
            refused,
            cached_hash: OnceLock::from(hash),
        },
        pending: pending.into_iter(),
    })
}

/// Discovery result for an open editor buffer: resolved upstream modules (using
/// unsaved overlays where present), direct import names/spans, and any import
/// resolution errors in the open buffer itself.
pub struct OverlayDiscovery {
    pub entry_path: PathBuf,
    pub module_name: String,
    pub upstream: Vec<Source>,
    pub direct_imports: Vec<(String, Span)>,
    pub errors: Vec<(Span, String)>,
}

fn canonical_entry(path: &Path) -> Result<PathBuf, String> {
    if let Ok(canon) = path.canonicalize() {
        return Ok(canon);
    }
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path.file_name().ok_or_else(|| format!("{}: expected file name", path.display()))?;
    Ok(canonical(parent)?.join(name))
}

/// Discover upstream imports of an open editor buffer, reading unsaved buffers
/// from `overlays` before disk. Invalid import lines are reported in `errors`
/// without preventing other imports from resolving.
pub fn discover_for_editor(
    entry: &Path,
    text: &str,
    ast: &syntax::Ast<'_>,
    roots: &Roots,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<OverlayDiscovery, String> {
    let roots = roots.canonical()?;
    let entry_path = canonical_entry(entry)?;
    let entry_name = module_name(&roots, &entry_path);
    if text.len() > u32::MAX as usize {
        return Ok(OverlayDiscovery {
            entry_path,
            module_name: entry_name,
            upstream: Vec::new(),
            direct_imports: Vec::new(),
            errors: vec![(Span { start: 0, end: 0 }, "source exceeds 32-bit span limit".into())],
        });
    }
    let mut direct_imports = Vec::new();
    let mut errors = Vec::new();
    let mut found = Search::new(roots.clone())?;
    found.visited.insert(entry_path.clone(), Some(0));
    let mut seen_direct = Vec::new();
    for &id in &ast.roots {
        let Item::Import(parts) = &ast[id].kind.item else {
            break;
        };
        let span = ast[id].span;
        let names: Vec<_> = parts.iter().map(|n| ast[n.kind]).collect();
        match resolve_import(&roots, &entry_path, &names) {
            Ok(resolved) => {
                let dep_name = module_name(&roots, &resolved);
                if resolved == entry_path {
                    errors.push((span, format!("import cycle: {entry_name} -> {entry_name}")));
                    continue;
                }
                seen_direct.push((resolved, dep_name, span));
            }
            Err(reason) => errors.push((span, reason)),
        }
    }
    for (resolved, dep_name, span) in seen_direct {
        match found.visited.get(&resolved) {
            Some(None) => {
                direct_imports.push((dep_name, span));
                continue;
            }
            Some(Some(_)) => {
                errors.push((span, format!("import cycle: {entry_name} -> {dep_name}")));
                continue;
            }
            None => {}
        }
        let child = match frame_from_disk(&roots, resolved.clone(), overlays, Some(&found.canon)) {
            Ok(frame) => frame,
            Err(Ok(err)) => {
                errors.push((span, err));
                continue;
            }
            Err(Err(e)) => {
                errors.push((span, format!("cannot read {}: {e}", resolved.display())));
                continue;
            }
        };
        let saved_order_len = found.order.len();
        let saved_visited = found.visited.clone();
        match found.visit_with_overlays(child, &entry_name, overlays) {
            Ok(()) => direct_imports.push((dep_name, span)),
            Err(err) => {
                found.order.truncate(saved_order_len);
                found.visited = saved_visited;
                errors.push((span, err));
            }
        }
    }
    Ok(OverlayDiscovery {
        entry_path,
        module_name: entry_name,
        upstream: found.order,
        direct_imports,
        errors,
    })
}

fn escapes(root: &Path) -> String { format!("import escapes root {}, the folder where imports start", root.display()) }

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// The entry is a filesystem path. Bare imports start at root, which defaults
/// to the entry directory. Canonical paths coalesce symlink and relative aliases.
pub fn discover(entry: &Path, root: Option<&Path>, text: String) -> Result<Vec<Source>, String> {
    let entry = canonical(entry)?;
    let root = match root {
        Some(dir) => canonical(dir)?,
        None => entry.parent().ok_or("expected entry file")?.to_owned(),
    };
    let mut found = Search::new(root.as_path().into())?;
    let mut first = frame(&found.roots, entry, text)?;
    first.file.entry = true;
    found.visit(first)?;
    Ok(found.order)
}

/// Several entries as one list. Each file is read once.
pub fn discover_all(entries: &[&Path], roots: impl Into<Roots>) -> Result<Vec<Source>, String> {
    Ok(Search::start(entries, roots)?.into_files())
}

/// The same, also with files that have an import that leads nowhere.
pub fn discover_every(entries: &[&Path], roots: impl Into<Roots>) -> Result<Vec<Source>, String> {
    Ok(discover_entries(entries, Search { every: true, ..Search::new(roots.into())? })?.into_files())
}

fn discover_entries(entries: &[&Path], mut found: Search) -> Result<Search, String> {
    let roots = &found.roots;
    let canon = &found.canon;
    let empty_overlays = BTreeMap::new();
    let frames = super::schedule::map(entries, |entry| {
        let resolved = canonical_cached(entry, Some(canon)).map_err(|e| format!("{}: {e}", entry.display()))?;
        let mut f = match frame_from_disk(roots, resolved, &empty_overlays, Some(canon)) {
            Ok(f) => f,
            Err(Ok(msg)) => return Err(msg),
            Err(Err(e)) => return Err(format!("{}: {e}", entry.display())),
        };
        f.file.entry = true;
        Ok(f)
    });
    // The first error is the one that reading them in turn would find.
    let mut first = None;
    let mut order = Vec::new();
    for frame in frames {
        match frame {
            Ok(frame) => {
                order.push(frame.file.path.clone());
                found.read.insert(frame.file.path.clone(), frame);
            }
            Err(e) => { first = Some(e); break }
        }
    }
    for path in order {
        // Another entry may have imported it.
        if let Some(frame) = found.read.remove(&path) { found.visit(frame)? }
    }
    first.map_or(Ok(found), Err)
}

/// One search in import order. A build can inspect its files before
/// choosing more entries. Start a new search to see edits.
pub struct Search {
    roots: Roots,
    /// Go on after a file with imports that lead nowhere.
    every: bool,
    /// Shared canonicalize() cache across all imports discovered in this search.
    canon: CanonCache,
    /// Files that were read before their turn. An entry stays here until
    /// something imports it.
    read: HashMap<PathBuf, Frame>,
    /// The place on the stack, or nothing once the file is in `order`.
    visited: HashMap<PathBuf, Option<usize>>,
    order: Vec<Source>,
}

impl Search {
    pub fn start(entries: &[&Path], roots: impl Into<Roots>) -> Result<Self, String> {
        discover_entries(entries, Self::new(roots.into())?)
    }

    pub fn files(&self) -> &[Source] { &self.order }
    pub fn into_files(self) -> Vec<Source> { self.order }

    /// As if `entry` had been last in the original list. An earlier
    /// import can itself become an entry. Keep its text and position.
    pub fn with_entry(mut self, entry: &Path) -> Result<Self, String> {
        let path = canonical_cached(entry, Some(&self.canon)).map_err(|e| format!("{}: {e}", entry.display()))?;
        if let Some(file) = self.order.iter_mut().find(|f| f.path == path) {
            file.entry = true;
            return Ok(self)
        }
        discover_entries(&[entry], self)
    }

    fn new(roots: Roots) -> Result<Self, String> {
        Ok(Self {
            roots: roots.canonical()?,
            every: false,
            canon: CanonCache::new(HashMap::default()),
            read: HashMap::default(),
            visited: HashMap::default(),
            order: Vec::new(),
        })
    }

    fn visit(&mut self, entry: Frame) -> Result<(), String> {
        let empty = BTreeMap::new();
        self.visit_inner(entry, None, &empty)
    }

    fn visit_with_overlays(&mut self, entry: Frame, root_name: &str, overlays: &BTreeMap<PathBuf, String>) -> Result<(), String> {
        self.visit_inner(entry, Some(root_name), overlays)
    }

    /// Read what a file imports on all cores. One that can't be read is left
    /// for its turn, which says what is wrong and where.
    fn read_ahead(&mut self, entry: &Frame, overlays: &BTreeMap<PathBuf, String>) {
        let mut next = entry.paths();
        loop {
            next.sort_unstable();
            next.dedup();
            next.retain(|path| !self.visited.contains_key(path) && !self.read.contains_key(path));
            if next.is_empty() { return }
            let roots = &self.roots;
            let canon = &self.canon;
            let frames = super::schedule::map(&next, |path| frame_from_disk(roots, path.clone(), overlays, Some(canon)).ok());
            next = frames.iter().flatten().flat_map(Frame::paths).collect();
            self.read.extend(frames.into_iter().flatten().map(|frame| (frame.file.path.clone(), frame)));
        }
    }

    fn accept(&self, file: &Source) -> Result<(), String> {
        match file.refused.first() {
            Some((span, message)) if !self.every => Err(diagnostic(&label(&file.path), &file.text, *span, message)),
            _ => Ok(()),
        }
    }

    fn visit_inner(&mut self, entry: Frame, root_name: Option<&str>, overlays: &BTreeMap<PathBuf, String>) -> Result<(), String> {
        self.accept(&entry.file)?;
        self.read_ahead(&entry, overlays);
        let base = usize::from(root_name.is_some());
        self.visited.insert(entry.file.path.clone(), Some(base));
        let mut stack = vec![entry];
        while let Some(top) = stack.last_mut() {
            let Some((path, span)) = top.pending.next() else {
                let file = stack.pop().unwrap().file;
                self.visited.insert(file.path.clone(), None);
                self.order.push(file);
                continue;
            };
            let name = module_name(&self.roots, &path);
            top.file.imports.push(name.clone());
            match self.visited.get(&path) {
                Some(None) => continue,
                Some(Some(index)) => {
                    let mut chain: Vec<&str> = Vec::new();
                    if *index == 0 && let Some(root) = root_name {
                        chain.push(root);
                    }
                    let start = index.saturating_sub(base);
                    chain.extend(stack[start..].iter().map(|f| f.file.name.as_str()));
                    chain.push(&name);
                    if root_name.is_some() && *index == 0 {
                        return Err(format!("import cycle: {}", chain.join(" -> ")));
                    }
                    let file = &stack.last().unwrap().file;
                    return Err(diagnostic(
                        &label(&file.path),
                        &file.text,
                        span,
                        &format!("import cycle: {}", chain.join(" -> ")),
                    ));
                }
                None => {
                    let child = match self.read.remove(&path) {
                        Some(frame) => frame,
                        None => match frame_from_disk(&self.roots, path.clone(), overlays, Some(&self.canon)) {
                            Ok(frame) => frame,
                            Err(Ok(err)) => return Err(err),
                            Err(Err(e)) => {
                                return Err(diagnostic(
                                    &label(&top.file.path),
                                    &top.file.text,
                                    span,
                                    &format!("cannot read {}: {e}", path.display()),
                                ));
                            }
                        },
                    };
                    self.accept(&child.file)?;
                    self.visited.insert(path, Some(base + stack.len()));
                    stack.push(child);
                }
            }
        }
        Ok(())
    }
}

pub(super) fn current_dir_canon() -> Option<PathBuf> {
    std::env::current_dir().ok().and_then(|dir| dir.canonicalize().ok())
}

pub(super) fn label_with_cwd(path: &Path, cwd: Option<&Path>) -> String {
    cwd.and_then(|dir| path.strip_prefix(dir).ok().map(Path::to_owned))
        .unwrap_or_else(|| path.to_owned())
        .to_string_lossy()
        .into_owned()
}

/// Prefer a path relative to the working directory.
pub fn label(path: &Path) -> String {
    label_with_cwd(path, current_dir_canon().as_deref())
}

/// The line and the column of a byte in a source, both counted from 1.
pub fn position(source: &str, at: usize) -> (usize, usize) {
    let before = &source[..source.floor_char_boundary(at)];
    (before.matches('\n').count() + 1, before.rsplit('\n').next().unwrap().chars().count() + 1)
}

fn render_excerpt(source: &str, span: Span, marker: char) -> (usize, usize, String) {
    let start = source.floor_char_boundary(span.start as usize);
    let before = &source[..start];
    let (line, col) = position(source, start);
    let prefix = before.rsplit('\n').next().unwrap();
    let text = source[start - prefix.len()..].lines().next().unwrap_or("");
    let pad: String = prefix
        .chars()
        .map(|c| if c == '\t' { c } else { ' ' })
        .collect();
    let end = source.floor_char_boundary(span.end as usize).max(start);
    let width = source[start..end]
        .lines()
        .next()
        .unwrap_or("")
        .chars()
        .count()
        .max(1);
    (line, col, format!("{text}\n{pad}{}", marker.to_string().repeat(width)))
}

/// Further lines of the message, such as a goal and its context, follow the
/// excerpt so that the location and its source stay together.
pub fn diagnostic(path: &str, source: &str, span: Span, message: &str) -> String {
    diagnostic_with_notes(path, source, span, message, &[])
}

/// Like [`diagnostic`], also rendering secondary spanned `note:` excerpts right
/// beneath the primary location (before any trailing detail/help lines).
pub fn diagnostic_with_notes(
    path: &str,
    source: &str,
    span: Span,
    message: &str,
    notes: &[(Span, String)],
) -> String {
    let (message, details) = message
        .split_once('\n')
        .map_or((message, String::new()), |(m, rest)| (m, format!("\n{rest}")));
    let (line, col, excerpt) = render_excerpt(source, span, '^');
    let mut out = format!("{path}:{line}:{col}: error: {message}\n{excerpt}");
    for (nspan, nmsg) in notes {
        if nspan.end > 0 {
            let (nline, ncol, nexcerpt) = render_excerpt(source, *nspan, '-');
            out += &format!("\n{path}:{nline}:{ncol}: note: {nmsg}\n{nexcerpt}");
        } else {
            out += &format!("\n  note: {nmsg}");
        }
    }
    out += &details;
    out
}
