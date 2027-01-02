//! Checking an open file again after every edit.
//!
//! What this finds is what `heather check` finds, except that it goes on after
//! an error. It uses the same parts: [files] for the imports, `build_files` for
//! the modules behind them, [lazy::Needs] for what has to be loaded at the
//! start, and [attempt] for each declaration. It adds three shortcuts:
//!
//! - The modules behind the imports stay in memory while their texts are the same.
//! - Copies of the module between two declarations let a check begin near the
//!   first change. Theorems on the way there are stated, not proved.
//! - After an edit to a proof, everything behind it keeps its result, if the
//!   theorem still says the same.
//!
//! A session is a value: checking works on a copy, which a server keeps or
//! drops. So a check that nobody waits for any more can't spoil anything.
use super::*;
use heather_elab_v2_arena::{Checked, InfoItem};
use std::{path::PathBuf, sync::{Arc, Mutex, atomic::AtomicBool}, time::{Instant, SystemTime}};
pub use heather_elab_v2_arena::Stop;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Hint,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: s::Span,
    pub severity: Severity,
    pub message: String,
    pub notes: Vec<(s::Span, String)>,
}

impl Diagnostic {
    fn error(span: s::Span, message: impl Into<String>) -> Self {
        Self { span, severity: Severity::Error, message: message.into(), notes: Vec::new() }
    }

    fn error_with_notes(span: s::Span, message: impl Into<String>, notes: Vec<(s::Span, String)>) -> Self {
        Self { span, severity: Severity::Error, message: message.into(), notes }
    }
}

const START: s::Span = s::Span { start: 0, end: 0 };

#[derive(Clone, Debug, Default)]
pub struct CheckResult {
    pub diagnostics: Vec<Diagnostic>,
    pub unused_imports: Vec<(String, s::Span)>,
    pub checked_decls: usize,
    /// The files behind this one, however far. It has to be checked again
    /// when one of them changes.
    pub upstream: BTreeSet<PathBuf>,
    /// Someone asked for it to stop, so the rest says nothing.
    pub cancelled: bool,
}

/// Reported right before each declaration, so that a supervisor can tell which
/// one took all the memory or time.
pub struct DeclNotice<'a> {
    pub hash: Hash,
    pub name: &'a str,
    pub span: s::Span,
}

#[derive(Clone, Default)]
pub struct CheckControl {
    /// Set by whoever has a newer text. It is looked at between declarations
    /// and while one is elaborated, but not while the kernel checks one.
    pub superseded: Arc<AtomicBool>,
    /// How long one declaration may take.
    pub decl_timeout: Option<Duration>,
    /// The session as it is after a part of the file, now and then. Whoever
    /// doesn't wait for the end can go on from it.
    pub progress: Arc<Mutex<Option<EditorSession>>>,
}

const CHECKPOINT_STRIDE: usize = 8;
const MAX_CHECKPOINTS: usize = 32;
/// A declaration that takes this long gets a checkpoint of its own.
const SLOW: Duration = Duration::from_millis(10);
const PROGRESS: Duration = Duration::from_millis(500);

/// How the files behind the imports were found, to see that they are still the
/// same without reading them.
struct Found {
    path: PathBuf,
    roots: files::Roots,
    /// The imports as they are written.
    written: Vec<String>,
    /// The time and the length of each file, if they say that it didn't change.
    stamps: Vec<Option<(SystemTime, u64)>>,
}

impl Found {
    fn new(path: &Path, roots: &files::Roots, written: Vec<String>, files: &[files::Source],
        overlays: &BTreeMap<PathBuf, String>, began: SystemTime) -> Self {
        let stamps = files.iter().map(|file| {
            // The stamp on disk says nothing about unsaved text. Read the
            // file again when the editor closes it.
            if overlays.contains_key(&file.path) { return None }
            // A file as new as the look at it can change once more without a new time.
            stamp(&file.path).filter(|(time, _)| *time + Duration::from_secs(2) < began)
        }).collect();
        Self { path: path.to_owned(), roots: roots.clone(), written, stamps }
    }

    fn holds(&self, path: &Path, roots: &files::Roots, written: &[String], files: &[files::Source], overlays: &BTreeMap<PathBuf, String>) -> bool {
        self.path == path && self.roots == *roots && self.written == written
            && files.iter().zip(&self.stamps).all(|(file, old)| match overlays.get(&file.path) {
                Some(text) => *text == file.text,
                None => old.is_some() && *old == stamp(&file.path),
            })
    }
}

fn stamp(path: &Path) -> Option<(SystemTime, u64)> {
    let meta = fs::metadata(path).ok()?;
    Some((meta.modified().ok()?, meta.len()))
}

/// The modules behind the imports of a file.
struct PinnedUpstream {
    module_name: String,
    imports: Vec<(String, Filter)>,
    fingerprint: Hash,
    files: Vec<files::Source>,
    build: Build,
    order: Vec<String>,
    slots: Vec<Symbol>,
    slot_ids: Arc<Slots>,
    slot_names: HashSet<String>,
    view: Arc<RegistryView>,
    /// The declarations whose calls can run a tactic, and which.
    runs: Vec<(String, Vec<String>)>,
}

/// What a check began with. Checkpoints of a text that needs something else
/// at the start are of no use.
#[derive(PartialEq)]
struct Start {
    needs: lazy::Needs,
    scope: Option<Symbols>,
    /// Names of imports that the file declares itself.
    shadowed: BTreeSet<String>,
    derives: bool,
    /// It registers a tactic written in Heather.
    producer: bool,
    skip: BTreeSet<Hash>,
}

impl Start {
    fn of<'r>(text: &str, ast: &s::Ast<'_>, runs: impl Iterator<Item = (&'r str, &'r [String])>, view: &RegistryView, scope: Option<Symbols>, skip_spans: &[s::Span]) -> Self {
        Self {
            needs: lazy::Needs::of(text, ast, &implied_by(text, ast, runs, skip_spans), view, skip_spans),
            scope,
            shadowed: BTreeSet::new(),
            derives: ast.roots.iter().any(|&root| {
                let id = leaf(ast, root).1;
                matches!(ast[id].kind.item, Item::Axiom(..)) && matches!(derive_wire::request(ast, id), Ok(Some(_)))
            }),
            producer: ast.decls.iter().any(|d| matches!(d.kind.item, Item::Register(table, _) if ast[table.kind] == "tactic")),
            skip: BTreeSet::new(),
        }
    }

    /// Nothing looks at an earlier proof, so editing one changes nothing else.
    fn proofs_are_private(&self) -> bool {
        !self.needs.grind && !self.needs.live() && !self.producer && !self.derives
    }
}

/// The module right before a root.
struct Checkpoint {
    root: usize,
    module: Mutex<Module>,
    slots: Vec<bool>,
    bool_taut: bool,
    /// How long it took to get here.
    spent: Duration,
}

impl Checkpoint {
    fn module(&self) -> Module { self.module.lock().unwrap().copy() }
}

/// What a check found out about one root.
#[derive(Clone)]
struct CachedRoot {
    token_hash: Hash,
    raw_hash: Hash,
    sig_hash: Hash,
    is_theorem: bool,
    is_test: bool,
    stmt_known: Option<(u16, Expr)>,
    stmt_hash: Option<Hash>,
    failed: bool,
    slot_delta: usize,
    loaded_changed: bool,
    /// Each with the root that it is in, which its place is relative to. The
    /// reader of machine code finds errors in functions above.
    diagnostics: Vec<(usize, Diagnostic)>,
    /// Whether another root has a diagnostic in this one.
    pointed_at: bool,
}

/// How far a check came. After an interrupted one, `roots` are only the first.
struct FileState {
    start: Arc<Start>,
    checkpoints: Vec<Arc<Checkpoint>>,
    roots: Vec<CachedRoot>,
}

/// What is known about one open file. A copy costs next to nothing.
#[derive(Clone, Default)]
pub struct EditorSession {
    upstream: Option<Arc<PinnedUpstream>>,
    found: Option<Arc<Found>>,
    /// The imports of the last text, and where it has them.
    imports: Vec<(String, s::Span)>,
    state: Option<Arc<FileState>>,
    info: Option<(usize, Hash, Arc<Vec<InfoItem>>)>,
}

/// Check a text without using or keeping anything.
pub fn check_document(cache: &Path, path: &Path, text: &str, roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>, skip: &BTreeSet<Hash>, on_decl: &mut dyn FnMut(DeclNotice<'_>)) -> CheckResult
{
    EditorSession::default().check(cache, path, text, roots, overlays, skip, &CheckControl::default(), on_decl)
}

/// Complete per-file elaboration info harvested with `record_info = true`.
/// Arenas and upstream build state are dropped immediately after collection.
#[derive(Clone, Debug, Default)]
pub struct FileInfo {
    pub module_name: String,
    pub items: Vec<InfoItem>,
    /// Imported slots `0..slots.len()` mapped to their canonical `Symbol`.
    pub slots: Vec<Symbol>,
    pub diagnostics: Vec<Diagnostic>,
    pub direct_imports: Vec<(String, s::Span, PathBuf)>,
}

impl FileInfo {
    /// Whether any fatal parse, import, or elaboration error was reported.
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(|d| d.severity == Severity::Error)
    }
}

/// Elaborate every declaration in a single file with `record_info = true`,
/// harvesting all `InfoItem`s and dropping the solver arena before returning.
pub fn collect_file_info(
    cache: &Path,
    path: &Path,
    text: &str,
    roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>,
    stop: &Stop,
) -> FileInfo {
    collect_file_info_mode(cache, path, text, roots, overlays, false, stop)
}

/// Like [`collect_file_info`], but records only symbol resolution facts
/// (`Global`, `Member`, `LocalDef`, `LocalRef`), skipping type/goal/scope
/// pretty-printing.
pub fn collect_file_symbols(
    cache: &Path,
    path: &Path,
    text: &str,
    roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>,
    stop: &Stop,
) -> FileInfo {
    collect_file_info_mode(cache, path, text, roots, overlays, true, stop)
}

fn collect_file_info_mode(
    cache: &Path,
    path: &Path,
    text: &str,
    roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>,
    symbols_only: bool,
    stop: &Stop,
) -> FileInfo {
    let mut out = FileInfo::default();
    if text.len() > u32::MAX as usize {
        out.diagnostics.push(Diagnostic::error(START, "source exceeds 32-bit span limit"));
        return out;
    }
    let mut ast = scoped_ast(text);
    let found = match files::discover_for_editor(path, text, &ast, roots, overlays) {
        Ok(found) => found,
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e));
            return out;
        }
    };
    out.module_name = found.module_name.clone();
    out.diagnostics.extend(found.errors.iter().map(|(span, message)| Diagnostic::error(*span, message)));
    out.diagnostics.extend(misread(text, &ast));
    let (roots_list, filters) = without_imports(&mut ast, &mut out.diagnostics);
    let (names, spans): (Vec<_>, Vec<_>) = found
        .direct_imports
        .iter()
        .filter(|(_, span)| filters.contains_key(&span.start))
        .cloned()
        .unzip();
    let filter_vec: Vec<_> = spans.iter().map(|span: &s::Span| filters[&span.start].clone()).collect();
    let imports: Vec<_> = names.iter().cloned().zip(filter_vec.iter().cloned()).collect();
    out.direct_imports = names
        .iter()
        .zip(spans.iter())
        .filter_map(|(name, span)| {
            let p = found.upstream.iter().find(|s| s.name == *name)?.path.clone();
            Some((name.clone(), *span, p))
        })
        .collect();
    let fp = fingerprint(&found.upstream);
    let upstream = match PinnedUpstream::new(cache, found.module_name, imports, fp, found.upstream) {
        Ok(u) => u,
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(spans.first().copied().unwrap_or(START), e.to_string()));
            return out;
        }
    };
    out.slots = upstream.slots.clone();
    if stop.asked() {
        return out;
    }
    let own = all_names(&ast, &roots_list);
    let mut hidden = vec![];
    let (scope, _) = visibility_of(
        &names,
        &filter_vec,
        &spans,
        &own.iter().map(String::as_str).collect(),
        &upstream.build.modules,
        &upstream.slots,
        &mut hidden,
    );
    out.diagnostics.extend(hidden.into_iter().map(|(span, message)| Diagnostic::error(span, message)));

    ast.errors.clear();
    ast.roots.clone_from(&roots_list);
    let infos: Vec<_> = roots_list.iter().map(|&root| RootInfo::of(text, &ast, root)).collect();

    let res = upstream.within(text, &ast, &own, scope.as_ref(), None, |_, m, load| {
        collect_walk_info(text, &ast, &roots_list, &infos, m, load, symbols_only, stop)
    });
    match res {
        Ok((items, diags)) => {
            out.items = items;
            out.diagnostics.extend(diags);
        }
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
        }
    }
    out.diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
    out
}

/// Fast variant of [`collect_file_info`] that reuses an already-opened
/// workspace [`Opened`] (`Build` + parsed `Project`) instead of rediscovering,
/// re-reading, and re-parsing every transitive upstream dependency per file.
/// When `symbols_only` is true, skips type/goal/scope pretty-printing.
/// Returns `None` if `module_name` or any of its transitive imports is absent
/// from `opened`.
pub fn collect_file_info_in_opened(
    opened: &Opened<'_>,
    module_name: &str,
    symbols_only: bool,
    stop: &Stop,
) -> Option<FileInfo> {
    let file = opened.project.0.get(module_name)?;
    if !opened.build.modules.contains_key(module_name) {
        return None;
    }
    let text = file.source;
    let mut out = FileInfo::default();
    if text.len() > u32::MAX as usize {
        out.diagnostics.push(Diagnostic::error(START, "source exceeds 32-bit span limit"));
        return Some(out);
    }
    out.module_name = module_name.to_owned();
    let unit = match file.parse() {
        Ok(u) => u,
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
            return Some(out);
        }
    };
    let order = import_order(&unit.imports, &opened.build.modules);
    for dep in &order {
        let dep_file = opened.project.0.get(dep.as_str())?;
        if !opened.build.modules.contains_key(dep.as_str()) {
            return None;
        }
        if let Err(e) = dep_file.parse() {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
            return Some(out);
        }
    }
    let (slots, deps) = match import_plan(&order, &opened.project, &opened.build.modules) {
        Ok(x) => x,
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
            return Some(out);
        }
    };
    let slot_ids = Arc::new(Slots::of(&slots));
    let (_, view) = match registry_cache::registered(&order, &opened.build.modules, &slot_ids) {
        Ok(x) => x,
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
            return Some(out);
        }
    };
    out.slots = slots.clone();
    if stop.asked() {
        return Some(out);
    }
    let mut ast = scoped_ast(text);
    out.diagnostics.extend(misread(text, &ast));
    let (roots_list, _) = without_imports(&mut ast, &mut out.diagnostics);
    let own = all_names(&ast, &roots_list);
    let mut hidden = vec![];
    let (scope, _) = visibility_of(
        &unit.imports,
        &unit.filters,
        &unit.import_spans,
        &own.iter().map(String::as_str).collect(),
        &opened.build.modules,
        &slots,
        &mut hidden,
    );
    out.diagnostics.extend(hidden.into_iter().map(|(span, message)| Diagnostic::error(span, message)));

    ast.errors.clear();
    ast.roots.clone_from(&roots_list);
    let infos: Vec<_> = roots_list.iter().map(|&root| RootInfo::of(text, &ast, root)).collect();

    let res = (|| -> Result<_> {
        let index = lazy::Index::new(&deps, &slots, Arc::clone(&slot_ids), scope.as_ref(), &view)?;
        Ok(index
            .within_text(module_name, text, &ast, own.iter().map(String::as_str), &[], None, |_, m, load| {
                collect_walk_info(text, &ast, &roots_list, &infos, m, load, symbols_only, stop)
            })?
            .value)
    })();
    match res {
        Ok((items, diags)) => {
            out.items = items;
            out.diagnostics.extend(diags);
        }
        Err(e) => {
            out.diagnostics.push(Diagnostic::error(START, e.to_string()));
        }
    }
    out.diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn collect_walk_info(
    text: &str,
    ast: &s::Ast<'_>,
    roots_list: &[s::DeclId],
    infos: &[RootInfo],
    m: &mut Module,
    load: &mut dyn Load,
    symbols_only: bool,
    stop: &Stop,
) -> Result<(Vec<InfoItem>, Vec<Diagnostic>)> {
    let mut walk = Walk::new(text, ast, roots_list, infos, m, load, stop.clone());
    let mut items = Vec::new();
    let mut diagnostics = Vec::new();
    for (i, info) in infos.iter().enumerate() {
        if stop.asked() {
            break;
        }
        walk.bool_taut |= info.name == "bool_taut";
        walk.m.take_warnings();
        if symbols_only {
            walk.m.set_recording_symbols(true);
        } else {
            walk.m.set_recording_info(true);
        }
        let mut answer = walk.root(i, false, stop)?;
        if let Err(e) = &answer && !e.is_resource_error() && !stop.asked() && walk.m.told_less() {
            let _ = walk.m.take_info();
            let again = walk.root(i, true, stop)?;
            if again.is_err() {
                answer = again;
            }
        }
        items.extend(walk.m.take_info());
        walk.m.set_recording_info(false);
        let warnings = walk.m.take_warnings();
        match answer {
            Ok(_) => {
                for w in warnings {
                    diagnostics.push(Diagnostic {
                        span: w.span(),
                        severity: Severity::Error,
                        message: w.message(text),
                        notes: Vec::new(),
                    });
                }
            }
            Err(e) => {
                let explained = walk.explain(i, &e, stop)?;
                diagnostics.extend(explained);
                let _ = walk.leave_out(i)?;
            }
        }
    }
    let mut told = BTreeSet::new();
    diagnostics.retain(|d| told.insert((d.span.start, d.span.end, d.message.clone())));
    Ok((items, diagnostics))
}

/// Goes on from a checkpoint without the lookup tables for imports. Making
/// those takes long, and few edits ask for an import that isn't loaded.
struct DemandProbe {
    slots: Vec<bool>,
    asked: bool,
}

impl Load for DemandProbe {
    fn slots(&self) -> &[bool] { &self.slots }
    fn supply(&mut self, m: &mut Module, _published: bool) -> Result<bool> {
        if m.take_wanted().is_empty() { return Ok(false) }
        self.asked = true;
        Err(invalid("needs the lookup tables"))
    }
}

impl PinnedUpstream {
    /// Check these files and prepare what all checks of their user need.
    fn new(cache: &Path, module_name: String, imports: Vec<(String, Filter)>, fingerprint: Hash, files: Vec<files::Source>) -> Result<Self> {
        let build = if files.is_empty() { Build::default() } else { build_project(cache.into(), &project(&files)?, true, false)? };
        let order = import_order(imports.iter().map(|i| &i.0), &build.modules);
        let mut pinned = Self { module_name, imports, fingerprint, files, build, order,
            slots: vec![], slot_ids: Arc::new(Slots::of(&[])), slot_names: HashSet::default(), view: Arc::new(RegistryView::default()), runs: vec![] };
        let (slots, slot_ids, view, runs) = {
            let project = pinned.project()?;
            let (slots, deps) = import_plan(&pinned.order, &project, &pinned.build.modules)?;
            let slot_ids = Arc::new(Slots::of(&slots));
            let (_, view) = registry_cache::registered(&pinned.order, &pinned.build.modules, &slot_ids)?;
            let runs = deps.iter().flat_map(|d| &d.segment.meta.runs).map(|(name, tactics)| (name.clone(), tactics.to_vec())).collect();
            (slots, slot_ids, view, runs)
        };
        pinned.slot_names = slots.iter().filter(|s| !s.is_helper() && !s.is_lifted()).map(|s| s.text().to_owned()).collect();
        (pinned.slots, pinned.slot_ids, pinned.view, pinned.runs) = (slots, slot_ids, view, runs);
        Ok(pinned)
    }

    fn project(&self) -> Result<Project<'_>> {
        let project = project(&self.files)?;
        let files: Vec<_> = project.0.values().collect();
        schedule::map(&files, |file| file.parse().map(drop)).into_iter().collect::<Result<()>>()?;
        Ok(project)
    }

    /// Run something with the lookup tables for imports, from a fork or from
    /// the first declaration.
    fn within<T>(&self, text: &str, ast: &s::Ast<'_>, rows: &[String], scope: Option<&Symbols>, fork: Option<Fork>,
        run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<T>
    {
        let project = self.project()?;
        let (slots, deps) = import_plan(&self.order, &project, &self.build.modules)?;
        let index = lazy::Index::new(&deps, &slots, Arc::clone(&self.slot_ids), scope, &self.view)?;
        Ok(index.within_text(&self.module_name, text, ast, rows.iter().map(String::as_str), &[], fork, run)?.value)
    }
}

impl EditorSession {
    /// The files behind the imports, as the last check read them.
    pub fn upstream_sources(&self) -> &[files::Source] { self.upstream.as_ref().map_or(&[], |p| &p.files) }

    /// The imports of the last checked text, with their files.
    pub fn direct_import_targets(&self) -> Vec<(String, s::Span, PathBuf)> {
        let files = self.upstream_sources();
        self.imports.iter().filter_map(|(name, span)| {
            Some((name.clone(), *span, files.iter().find(|s| s.name == *name)?.path.clone()))
        }).collect()
    }

    /// The import with this number in the elaborator.
    pub fn slot(&self, id: u32) -> Option<Symbol> { self.upstream.as_ref()?.slots.get(id as usize).copied() }

    /// All imported slot symbols for the last checked text.
    pub fn slots(&self) -> &[Symbol] { self.upstream.as_ref().map_or(&[], |p| &p.slots) }

    /// Module name of the last checked text.
    pub fn module_name(&self) -> Option<&str> { self.upstream.as_ref().map(|p| p.module_name.as_str()) }

    /// The import that a name means in a namespace of the last checked text, by
    /// the rules of the elaborator: which imports are in scope, and from where.
    pub fn imported(&self, name: &str, namespace: &str) -> Option<Symbol> {
        let module = self.state.as_ref()?.checkpoints.first()?.module.lock().unwrap();
        let mut scope = namespace;
        loop {
            if let Some(id) = module.lookup(&format!("{scope}{name}")) { return self.slot(id) }
            let outer = scope.strip_suffix("::")?;
            scope = &scope[..outer.rfind("::").map_or(0, |i| i + 2)];
        }
    }

    /// Whether a declaration `(module, qualified)` from an upstream file is
    /// visible as an in-scope name in the current file (respecting selective
    /// imports, facade re-exports, and `priv`).
    pub fn is_imported_visible(&self, module: &str, qualified: &str, owner: Option<&str>, is_field: bool) -> bool {
        let Some(upstream) = &self.upstream else { return true };
        let Some(seg) = upstream.build.modules.get(module) else { return false };
        if seg.private.contains(qualified) { return false }
        let check_sym = |name: &str| {
            let Some(sym) = Symbol::find(module, name) else { return false };
            if let Some(scope) = self.state.as_ref().and_then(|s| s.start.scope.as_ref()) {
                scope.contains(&sym)
            } else {
                seg.public().contains(&sym)
            }
        };
        if is_field {
            return qualified.rsplit_once("::").is_some_and(|(o, _)| check_sym(o));
        }
        if check_sym(qualified) { return true }
        // A constructor written `Owner::Ctor` in the AST may be published bare
        // as `Ctor` (or `Scope::Ctor`) when its name is unique.
        if let Some(owner) = owner
            && let Some(short) = qualified.rsplit_once("::").map(|(_, s)| s)
            && let Some(prefix) = qualified
                .strip_suffix(short)
                .and_then(|p| p.strip_suffix("::"))
                .and_then(|p| p.strip_suffix(owner))
        {
            let bare = format!("{prefix}{short}");
            if !seg.private.contains(&bare) && check_sym(&bare) { return true }
        }
        false
    }

    /// Whether a declaration `(module, qualified)` from an upstream file is
    /// public (not `priv`), for receiver dot-access completion where unselected
    /// public members remain callable on a value of that type.
    pub fn is_imported_public(&self, module: &str, qualified: &str, is_field: bool) -> bool {
        let Some(upstream) = &self.upstream else { return true };
        let Some(seg) = upstream.build.modules.get(module) else { return false };
        if is_field {
            return qualified.rsplit_once("::").is_none_or(|(o, _)| !seg.private.contains(o));
        }
        !seg.private.contains(qualified)
    }

    /// What the declaration at a byte of the text says about its parts: goals,
    /// types and what is in scope. Just that one is elaborated again, from the
    /// checkpoint before it. A stopped request has no answer.
    pub fn info_at(&mut self, text: &str, pos: u32, stop: &Stop) -> Arc<Vec<InfoItem>> {
        if stop.asked() { return Arc::default() }
        let mut ast = scoped_ast(text);
        ast.errors.clear();
        let mut roots = std::mem::take(&mut ast.roots);
        roots.retain(|&r| !matches!(ast[leaf(&ast, r).1].kind.item, Item::Import(_)));
        let Some(k) = roots.iter().position(|&r| ast[r].span.start <= pos && pos <= ast[r].span.end
            && ast.arguments_of(leaf(&ast, r).1).is_none()) else { return Arc::default() };
        // What is before it can change what it says.
        let hash = digest(&text.as_bytes()[..ast[roots[k]].span.end as usize]);
        if let Some((at, old, items)) = &self.info && *at == k && *old == hash { return items.clone() }
        let (Some(state), Some(upstream)) = (&self.state, &self.upstream) else { return Arc::default() };
        let infos: Vec<_> = roots[..=k].iter().map(|&root| RootInfo::of(text, &ast, root)).collect();
        if state.start.skip.contains(&infos[k].token_hash) { return Arc::default() }
        // The text can be newer than the check.
        let same = first_change(&state.roots, &infos);
        let latest = if state.start.needs.grind { 0 } else { k.min(same) };
        let Some(from) = state.checkpoints.iter().rfind(|cp| cp.root <= latest) else { return Arc::default() };
        let run = |first: usize, m: &mut Module, load: &mut dyn Load| {
            let mut walk = Walk::new(text, &ast, &roots, &infos, m, load, stop.clone());
            for i in first..k {
                walk.pass_by(i, state.roots.get(i).filter(|_| i < same), &state.start)?;
                if stop.asked() { return Ok(vec![]) }
            }
            walk.m.set_recording_info(true);
            let result = walk.root(k, false, stop);
            let items = walk.m.take_info();
            walk.m.set_recording_info(false);
            // What a failed declaration recorded is the most useful.
            result.map(|_| items)
        };
        let mut probe = DemandProbe { slots: from.slots.clone(), asked: false };
        let mut found = run(from.root, &mut from.module(), &mut probe);
        if probe.asked && !stop.asked() {
            let fork = Fork { module: from.module(), slots: from.slots.clone(), compared: vec![], next: from.root };
            let mut ast = ast.clone();
            ast.roots.clone_from(&roots);
            found = upstream.within(text, &ast, &[], state.start.scope.as_ref(), Some(fork), run);
        }
        // A stopped elaboration can leave a goal from an earlier attempt,
        // for example before the elaborator found what a loop keeps.
        if stop.asked() { return Arc::default() }
        let items = Arc::new(found.unwrap_or_default());
        self.info = Some((k, hash, items.clone()));
        items
    }

    /// Check a text, using what the last check left.
    #[allow(clippy::too_many_arguments)]
    pub fn check(&mut self, cache: &Path, path: &Path, text: &str, roots: &files::Roots, overlays: &BTreeMap<PathBuf, String>,
        skip: &BTreeSet<Hash>, control: &CheckControl, on_decl: &mut dyn FnMut(DeclNotice<'_>)) -> CheckResult
    {
        let mut result = CheckResult::default();
        if let Err(found) = self.check_into(&mut result, cache, path, text, roots, overlays, skip, control, on_decl) {
            result.diagnostics.push(found);
        }
        if control.superseded.load(std::sync::atomic::Ordering::Relaxed) {
            return CheckResult { cancelled: true, upstream: result.upstream, ..Default::default() }
        }
        result.diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
        result
    }

    /// An error here is one that nothing after it can be checked without.
    #[allow(clippy::too_many_arguments)]
    fn check_into(&mut self, result: &mut CheckResult, cache: &Path, path: &Path, text: &str, roots: &files::Roots, overlays: &BTreeMap<PathBuf, String>,
        skip: &BTreeSet<Hash>, control: &CheckControl, on_decl: &mut dyn FnMut(DeclNotice<'_>)) -> std::result::Result<(), Diagnostic>
    {
        let at_start = |e: io::Error| Diagnostic::error(START, e.to_string());
        let stop = Stop { flag: control.superseded.clone(), deadline: None };
        if text.len() > u32::MAX as usize { return Err(Diagnostic::error(START, "source exceeds 32-bit span limit")) }
        let mut ast = scoped_ast(text);
        let mut written = vec![];
        let mut written_at = vec![];
        for &root in &ast.roots {
            let Item::Import(parts) = &ast[root].kind.item else { break };
            written.push(parts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
            written_at.push(ast[root].span);
        }
        let errors = &mut result.diagnostics;
        let kept = self.upstream.clone().filter(|p| self.found.as_ref().is_some_and(|f| f.holds(path, roots, &written, &p.files, overlays)));
        let (module_name, direct, upstream) = if let Some(kept) = &kept {
            let direct = kept.imports.iter().map(|i| i.0.clone()).zip(written_at).collect();
            (kept.module_name.clone(), direct, None)
        } else {
            let began = SystemTime::now();
            let found = files::discover_for_editor(path, text, &ast, roots, overlays).map_err(|e| Diagnostic::error(START, e))?;
            // An import that wasn't found may be there next time.
            if !found.errors.is_empty() { written.clear(); }
            errors.extend(found.errors.iter().map(|(span, message)| Diagnostic::error(*span, message)));
            self.found = Some(Arc::new(Found::new(path, roots, written, &found.upstream, overlays, began)));
            (found.module_name, found.direct_imports, Some(found.upstream))
        };
        result.upstream = upstream.as_deref().or(kept.as_ref().map(|p| &p.files[..])).unwrap_or_default().iter().map(|f| f.path.clone()).collect();
        errors.extend(misread(text, &ast));
        let (roots, filters) = without_imports(&mut ast, errors);
        let (names, spans): (Vec<_>, Vec<_>) = direct.iter().filter(|(_, span)| filters.contains_key(&span.start)).cloned().unzip();
        let filters: Vec<_> = spans.iter().map(|span: &s::Span| filters[&span.start].clone()).collect();
        let imports: Vec<_> = names.iter().cloned().zip(filters.iter().cloned()).collect();
        self.imports = names.iter().cloned().zip(spans.iter().copied()).collect();
        let fingerprint = upstream.as_deref().map_or_else(|| kept.as_ref().unwrap().fingerprint, fingerprint);
        if self.upstream.as_ref().is_none_or(|p| p.module_name != module_name || p.imports != imports || p.fingerprint != fingerprint) {
            (self.state, self.info, self.upstream) = (None, None, None);
            let files = upstream.unwrap_or_else(|| kept.unwrap().files.clone());
            let built = PinnedUpstream::new(cache, module_name, imports, fingerprint, files);
            self.upstream = Some(Arc::new(built.map_err(|e| Diagnostic::error(spans.first().copied().unwrap_or(START), e.to_string()))?));
        }
        let upstream = self.upstream.clone().unwrap();
        if stop.asked() { return Ok(()) }

        let own = all_names(&ast, &roots);
        errors.extend(duplicate_test_names(&ast, &roots));
        let mut hidden = vec![];
        let (scope, _) = visibility_of(&names, &filters, &spans, &own.iter().map(String::as_str).collect(), &upstream.build.modules, &upstream.slots, &mut hidden);
        errors.extend(hidden.into_iter().map(|(span, message)| Diagnostic::error(span, message)));

        ast.errors.clear();
        ast.roots.clone_from(&roots);
        let runs = upstream.runs.iter().map(|(name, tactics)| (name.as_str(), tactics.as_slice()));
        let shadowed = own.iter().filter(|name| upstream.slot_names.contains(*name)).cloned().collect();
        let start = Arc::new(Start { shadowed, skip: skip.clone(), ..Start::of(text, &ast, runs, &upstream.view, scope, &[]) });
        let infos: Vec<_> = roots.iter().map(|&root| RootInfo::of(text, &ast, root)).collect();
        let old = self.state.clone().filter(|old| old.start == start);
        let plan = old.as_deref().and_then(|old| Resume::plan(old, &infos));
        let on_decl = std::cell::RefCell::new(on_decl);
        let save = |state: FileState| {
            let state = Some(Arc::new(state));
            *control.progress.lock().unwrap() = Some(Self { upstream: self.upstream.clone(), found: self.found.clone(), imports: self.imports.clone(), state, info: None });
        };
        let run = |m: &mut Module, load: &mut dyn Load, plan: Option<&Resume<'_>>| {
            let mut walk = Walk::new(text, &ast, &roots, &infos, m, load, stop.clone());
            walk.check(&start, plan, control.decl_timeout, &mut |notice| (on_decl.borrow_mut())(notice), &save)
        };
        let mut done = None;
        if let Some(plan) = &plan {
            let mut probe = DemandProbe { slots: plan.from.slots.clone(), asked: false };
            let result = run(&mut plan.from.module(), &mut probe, Some(plan));
            if !probe.asked { done = Some(result); }
        }
        let done = match done {
            Some(done) => done,
            None if stop.asked() => return Ok(()),
            None => {
                let fork = plan.as_ref().map(|p| Fork { module: p.from.module(), slots: p.from.slots.clone(), compared: vec![], next: p.from.root });
                // A fork that has to begin again begins at the first declaration.
                let forked = std::cell::Cell::new(fork.is_some());
                upstream.within(text, &ast, &own, start.scope.as_ref(), fork, |_, m, load| run(m, load, plan.as_ref().filter(|_| forked.replace(false))))
            }
        };
        let outcome = done.map_err(at_start)?;
        // An interrupted check that began at a change in a proof knows less
        // than the one before it, which says what follows from that proof.
        if !outcome.stopped || !plan.as_ref().is_some_and(|p| p.proof_only) { self.state = Some(Arc::new(outcome.state)); }
        if outcome.stopped { return Ok(()) }
        result.diagnostics.extend(outcome.diagnostics);
        result.checked_decls = outcome.checked;
        if result.diagnostics.is_empty() {
            result.unused_imports = detect_unused_imports(text, &ast, &upstream.build, &names, &filters, &spans);
        }
        Ok(())
    }
}

/// What the parser found.
fn misread(text: &str, ast: &s::Ast<'_>) -> Vec<Diagnostic> {
    let errors = ast.errors.iter().map(|e| (e.span, e.describe(text)));
    errors.chain(ast.unread()).map(|(span, message)| Diagnostic::error(span, message)).collect()
}

/// The declarations, and what each import chooses, by where it is.
fn without_imports(ast: &mut s::Ast<'_>, errors: &mut Vec<Diagnostic>) -> (Vec<s::DeclId>, BTreeMap<u32, Filter>) {
    let mut filters = BTreeMap::new();
    let mut roots = std::mem::take(&mut ast.roots);
    let mut first = true;
    roots.retain(|&root| {
        let (scope, id) = leaf(ast, root);
        if !matches!(ast[id].kind.item, Item::Import(_)) { first = false; return true }
        let span = ast[id].span;
        if first && scope.is_empty() { filters.insert(span.start, Filter::of(ast, id)); } else { errors.push(Diagnostic::error(span, LATE_IMPORT)); }
        false
    });
    (roots, filters)
}

fn all_names(ast: &s::Ast<'_>, roots: &[s::DeclId]) -> Vec<String> {
    roots.iter().flat_map(|&root| { let (scope, id) = leaf(ast, root); declared_names(ast, &scope, id) }).collect()
}

fn duplicate_test_names(ast: &s::Ast<'_>, roots: &[s::DeclId]) -> Vec<Diagnostic> {
    let mut later: HashMap<String, usize> = HashMap::default();
    for (i, &root) in roots.iter().enumerate() {
        let (scope, id) = leaf(ast, root);
        for name in declared_names(ast, &scope, id) {
            later.entry(name).and_modify(|at| *at = (*at).max(i)).or_insert(i);
        }
    }
    let mut seen_tests = HashSet::default();
    let mut found = Vec::new();
    for (i, &root) in roots.iter().enumerate() {
        let (scope, id) = leaf(ast, root);
        if ast.is_test(id) && let Item::Theorem(h, ..) = &ast[id].kind.item {
            let full = format!("{scope}{}", ast[h.name.kind]);
            let dup_test = !seen_tests.insert(full.clone());
            let dup_later = later.get(&full).is_some_and(|&at| at > i);
            if dup_test || dup_later {
                found.push(Diagnostic::error(h.name.span, format!("`{full}` is already declared in this module")));
            }
        }
    }
    found
}

/// All that is wrong with a module.
pub(super) struct Mistakes {
    pub errors: Vec<Diagnostic>,
    /// Declarations that use one with an error, and which that is.
    pub left_out: Vec<(String, (s::Span, String))>,
}

/// Go over a module that failed as an editor does, to find every error in it.
/// All that it imports is there. What can't be read, or what can't be imported,
/// comes alone: the names that are missing for that reason are no errors.
pub(super) fn every_error(name: &str, project: &impl Sources, done: &impl Finished, check_tests: bool) -> Result<Mistakes> {
    let text = project.source(name);
    let mut ast = scoped_ast(text);
    let refused = project.refused(name).iter().map(|(span, message)| Diagnostic::error(*span, message));
    let mut errors: Vec<_> = refused.collect();
    for e in misread(text, &ast) { if !errors.iter().any(|old| old.span == e.span) { errors.push(e) } }
    let (mut roots, filters) = without_imports(&mut ast, &mut errors);
    errors.sort_by_key(|e| (e.span.start, e.span.end));
    if !errors.is_empty() { return Ok(Mistakes { errors, left_out: vec![] }) }

    let mut skip_spans = Vec::new();
    if !check_tests {
        roots.retain(|&root| {
            let id = leaf(&ast, root).1;
            if ast.is_test(id) {
                skip_spans.push(ast[id].span);
                false
            } else { true }
        });
        skip_spans.sort_unstable_by_key(|s| s.start);
    }

    let spans: Vec<_> = project.unit_opt(name).ok_or_else(|| invalid("not parsed"))?.import_spans.clone();
    let filters: Vec<_> = filters.into_values().collect();
    let imports = project.imports(name);
    let order = import_order(imports, done);
    let (slots, deps) = import_plan(&order, project, done)?;
    let slot_ids = Arc::new(Slots::of(&slots));
    let (_, view) = registry_cache::registered(&order, done, &slot_ids)?;
    let own = all_names(&ast, &roots);
    let mut hidden = vec![];
    let (scope, _) = visibility_of(imports, &filters, &spans, &own.iter().map(String::as_str).collect(), done, &slots, &mut hidden);
    if !hidden.is_empty() {
        return Ok(Mistakes { errors: hidden.into_iter().map(|(span, message)| Diagnostic::error(span, message)).collect(), left_out: vec![] })
    }
    ast.roots.clone_from(&roots);
    let runs = deps.iter().flat_map(|d| &d.segment.meta.runs).map(|(name, tactics)| (name.as_str(), tactics.as_ref()));
    let start = Arc::new(Start::of(text, &ast, runs, &view, scope, &skip_spans));
    let infos: Vec<_> = roots.iter().map(|&root| RootInfo::of(text, &ast, root)).collect();
    let index = lazy::Index::new(&deps, &slots, slot_ids, start.scope.as_ref(), &view)?;
    let (outcome, follows) = index.within_text(name, text, &ast, own.iter().map(String::as_str), &skip_spans, None, |_, m, load| {
        let mut walk = Walk::new(text, &ast, &roots, &infos, m, load, Stop::default());
        let outcome = walk.check(&start, None, None, &mut |_| {}, &|_| {})?;
        Ok((outcome, walk.follows))
    })?.value;
    // Whatever uses a declaration that was left out misses the same one.
    let mut cause: BTreeMap<String, (s::Span, String)> = BTreeMap::new();
    let mut left_out = vec![];
    for (i, info) in infos.iter().enumerate().filter(|(i, _)| outcome.state.roots[*i].failed) {
        let id = leaf(&ast, roots[i]).1;
        let instance = generated(&ast, id).and_then(|req| req.instance())
            .or_else(|| Some(text[ast[instance_type(&ast, id)?].span].to_owned()));
        let name = instance.as_ref().filter(|_| info.name.ends_with("instance")).unwrap_or(&info.name);
        let missed = follows.get(&i).and_then(|used| cause.get(used)).cloned();
        if let Some(missed) = &missed { left_out.push((name.clone(), missed.clone())) }
        let missed = missed.unwrap_or_else(|| (info.span, name.clone()));
        for name in declared_names(&ast, &info.scope, id).into_iter().chain(instance) { cause.insert(name, missed.clone()); }
    }
    let errors = outcome.diagnostics.into_iter().filter(|d| d.severity == Severity::Error).collect();
    Ok(Mistakes { errors, left_out })
}

/// What a check starts from instead of the first declaration.
struct Resume<'a> {
    old: &'a FileState,
    from: &'a Checkpoint,
    /// The first root that changed.
    first: usize,
    /// Nothing else changed than the proof of that one.
    proof_only: bool,
}

impl<'a> Resume<'a> {
    fn plan(old: &'a FileState, new: &[RootInfo]) -> Option<Self> {
        let first = first_change(&old.roots, new);
        let from = old.checkpoints.iter().rfind(|cp| cp.root <= if old.start.needs.grind { 0 } else { first })?;
        let proof_only = old.roots.len() == new.len() && first < new.len()
            && old.roots[first + 1..].iter().zip(&new[first + 1..]).all(|(old, new)| unchanged(old, new))
            && {
                let (was, now) = (&old.roots[first], &new[first]);
                let test_edit = was.is_test && now.is_test && was.slot_delta == 0 && !was.loaded_changed;
                let proof_edit = old.start.proofs_are_private() && was.is_theorem && now.is_theorem
                    && was.sig_hash == now.sig_hash && was.stmt_hash.is_some()
                    && was.slot_delta == 1 && !was.loaded_changed;
                (test_edit || proof_edit)
                    && !old.start.skip.contains(&was.token_hash) && !old.start.skip.contains(&now.token_hash)
            };
        Some(Self { old, from, first, proof_only })
    }
}

struct RootInfo {
    scope: String,
    name: String,
    span: s::Span,
    token_hash: Hash,
    raw_hash: Hash,
    sig_hash: Hash,
    is_theorem: bool,
    is_test: bool,
}

struct Outcome {
    state: FileState,
    diagnostics: Vec<Diagnostic>,
    checked: usize,
    stopped: bool,
}

type Answer = std::result::Result<Vec<Checked>, heather_elab_v2_arena::Error>;

/// On the way through the declarations of a text.
struct Walk<'w> {
    text: &'w str,
    ast: &'w s::Ast<'w>,
    /// The same with one root, and with theorems that are only stated.
    work: s::Ast<'w>,
    roots: &'w [s::DeclId],
    infos: &'w [RootInfo],
    m: &'w mut Module,
    load: &'w mut dyn Load,
    /// The roots that fail because of one that did before, and what they use of it.
    follows: BTreeMap<usize, String>,
    bool_taut: bool,
    stop: Stop,
}

impl<'w> Walk<'w> {
    fn new(text: &'w str, ast: &'w s::Ast<'w>, roots: &'w [s::DeclId], infos: &'w [RootInfo], m: &'w mut Module, load: &'w mut dyn Load, stop: Stop) -> Self {
        Self { text, ast, work: ast.clone(), roots, infos, m, load, follows: BTreeMap::new(), bool_taut: false, stop }
    }

    /// Elaborate one root as it is in `work`. An error that isn't the answer
    /// means that the walk can't go on like this.
    fn root(&mut self, i: usize, explain: bool, stop: &Stop) -> Result<Answer> {
        self.work.roots.clear();
        self.work.roots.push(self.roots[i]);
        self.m.stop_when(Some(stop.clone()));
        self.m.set_format_on_demand(explain);
        self.m.take_missed();
        let answer = attempt(self.m, self.load, |m| {
            let mut batch = vec![];
            Ok(m.extend_in_place(&mut self.work, |d| batch.push(d)).map(|()| batch))
        });
        self.m.set_format_on_demand(false);
        self.m.stop_when(None);
        answer
    }

    fn id(&self, i: usize) -> s::DeclId { leaf(self.ast, self.roots[i]).1 }

    /// Go over a root whose errors are known, or don't matter.
    fn pass_by(&mut self, i: usize, old: Option<&CachedRoot>, start: &Start) -> Result<()> {
        if self.infos[i].is_test { return Ok(()) }
        let stop = self.stop.clone();
        self.bool_taut |= self.infos[i].name == "bool_taut";
        if start.skip.contains(&self.infos[i].token_hash) { return self.leave_out(i).map(drop) }
        if let Some(old) = old && start.proofs_are_private() && old.is_theorem && !old.failed && old.slot_delta == 1 {
            let id = self.id(i);
            state(&mut self.work, id, old.stmt_known.as_ref().map(|(params, ty)| (*params, ty)));
            if self.root(i, false, &stop)?.is_ok() { return Ok(()) }
            self.work.decls[id.0 as usize] = self.ast.decls[id.0 as usize].clone();
        }
        if self.root(i, false, &stop)?.is_err() { self.leave_out(i)?; }
        Ok(())
    }

    /// Go on without a root that failed. Those after it can still use what a
    /// theorem says.
    fn leave_out(&mut self, i: usize) -> Result<Vec<Checked>> {
        if self.infos[i].is_test { return Ok(vec![]) }
        let id = self.id(i);
        if matches!(self.work[id].kind.item, Item::Theorem(..)) {
            state(&mut self.work, id, None);
            let stop = self.stop.clone();
            if let Ok(batch) = self.root(i, false, &stop)? { return Ok(batch) }
        }
        if self.m.leave_out_generated(self.ast, id) { return Ok(vec![]) }
        let instance = instance_type(self.ast, id).map(|ty| (self.ast, ty, &self.text[self.ast[ty].span]));
        self.m.leave_out(declared_names(self.ast, &self.infos[i].scope, id), instance);
        Ok(vec![])
    }

    fn checkpoint(&self, root: usize, spent: Duration) -> Arc<Checkpoint> {
        Arc::new(Checkpoint { root, module: self.m.copy().into(), slots: self.load.slots().to_vec(), bool_taut: self.bool_taut, spent })
    }

    fn check(&mut self, start: &Arc<Start>, plan: Option<&Resume<'_>>, limit: Option<Duration>, on_decl: &mut dyn FnMut(DeclNotice<'_>), save: &dyn Fn(FileState)) -> Result<Outcome> {
        let mut state = FileState { start: start.clone(), checkpoints: vec![], roots: Vec::with_capacity(self.roots.len()) };
        let mut diagnostics = Vec::new();
        let mut spent = Duration::ZERO;
        let mut first = 0;
        if let Some(plan) = plan {
            (self.bool_taut, spent, first) = (plan.from.bool_taut, plan.from.spent, plan.first);
            state.checkpoints.extend(plan.old.checkpoints.iter().take_while(|cp| cp.root <= plan.from.root).cloned());
            self.keep(&mut state.roots, &mut diagnostics, plan.old, 0..first);
            for (i, root) in plan.old.roots.iter().enumerate().take(first).skip(plan.from.root) {
                if self.stop.asked() { return Ok(Outcome { state, diagnostics, checked: 0, stopped: true }) }
                self.pass_by(i, Some(root), start)?;
            }
        } else {
            state.checkpoints.push(self.checkpoint(0, spent));
        }
        let mut saved = Instant::now();
        for i in first..self.roots.len() {
            // `grind` can use everything before it, so no checkpoint will do.
            let after = state.checkpoints.last().unwrap().root;
            if !start.needs.grind && i > after && (i - after >= CHECKPOINT_STRIDE || spent > state.checkpoints.last().unwrap().spent + SLOW) {
                state.checkpoints.push(self.checkpoint(i, spent));
            }
            if saved.elapsed() > PROGRESS && plan.is_none_or(|p| !p.proof_only) {
                save(FileState { start: start.clone(), checkpoints: state.checkpoints.clone(), roots: state.roots.clone() });
                saved = Instant::now();
            }
            let began = Instant::now();
            let info = &self.infos[i];
            on_decl(DeclNotice { hash: info.token_hash, name: &info.name, span: info.span });
            let Some(root) = self.judge(i, start, limit)? else {
                thin(&mut state.checkpoints);
                return Ok(Outcome { state, diagnostics, checked: 0, stopped: true })
            };
            spent += began.elapsed();
            diagnostics.extend(self.placed(&root.diagnostics));
            let others: Vec<_> = root.diagnostics.iter().map(|d| d.0).filter(|&j| j < i).collect();
            state.roots.push(root);
            for j in others { state.roots[j].pointed_at = true; }
            // Nothing after an edited proof or `test theorem` can depend on it,
            // as long as a regular theorem still says the same.
            if let Some(plan) = plan && plan.proof_only && i == plan.first
                && let (old, new) = (&plan.old.roots[i], &state.roots[i])
                && !new.loaded_changed
                && (new.is_test && old.is_test && new.slot_delta == 0
                    || new.slot_delta == 1 && new.stmt_hash.is_some() && new.stmt_hash == old.stmt_hash)
            {
                self.keep(&mut state.roots, &mut diagnostics, plan.old, i + 1..self.roots.len());
                state.checkpoints.extend(plan.old.checkpoints.iter().filter(|cp| cp.root > i).cloned());
                break
            }
        }
        if self.bool_taut { let _ = attempt(self.m, self.load, |m| m.register_bool_taut().map_err(invalid)); }
        thin(&mut state.checkpoints);
        let checked = state.roots.iter().filter(|r| !r.failed).count();
        // The parameters of a `namespace` are read again for each declaration in it.
        let mut told = BTreeSet::new();
        diagnostics.retain(|d| told.insert((d.span.start, d.span.end, d.message.clone())));
        Ok(Outcome { state, diagnostics, checked, stopped: self.stop.asked() })
    }

    fn placed(&self, diagnostics: &[(usize, Diagnostic)]) -> impl Iterator<Item = Diagnostic> {
        diagnostics.iter().map(|(root, d)| {
            let by = self.infos[*root].span.start;
            let notes = d.notes.iter().map(|(ns, m)| {
                let s = if ns.end == 0 { *ns } else { s::Span { start: ns.start.wrapping_add(by), end: ns.end.wrapping_add(by) } };
                (s, m.clone())
            }).collect();
            Diagnostic { span: s::Span { start: d.span.start.wrapping_add(by), end: d.span.end.wrapping_add(by) }, notes, ..d.clone() }
        })
    }

    /// Take over what an earlier check found for these roots.
    fn keep(&self, roots: &mut Vec<CachedRoot>, diagnostics: &mut Vec<Diagnostic>, old: &FileState, which: std::ops::Range<usize>) {
        for i in which {
            diagnostics.extend(self.placed(&old.roots[i].diagnostics));
            roots.push(old.roots[i].clone());
        }
    }

    /// Check one root and find its errors, or nothing if it was interrupted.
    fn judge(&mut self, i: usize, start: &Start, limit: Option<Duration>) -> Result<Option<CachedRoot>> {
        let infos = self.infos;
        let info = &infos[i];
        self.bool_taut |= info.name == "bool_taut";
        let (count, loaded) = (self.m.len(), self.load.slots().to_vec());
        // Some can be left from another question.
        self.m.take_warnings();
        let limited = Stop { deadline: limit.map(|d| Instant::now() + d), ..self.stop.clone() };
        let too_long = |what: &str| Diagnostic::error(info.span, format!("checking `{}` hit the {what} limit; edit it to try again", info.name));
        let answer = if start.skip.contains(&info.token_hash) { Err(vec![too_long("memory or time")]) } else {
            let mut answer = self.root(i, false, &limited)?;
            // The first run doesn't print terms, since most failures there
            // only mean that an import is missing.
            if let Err(e) = &answer && !e.is_resource_error() && !limited.asked() && self.m.told_less() {
                let again = self.root(i, true, &limited)?;
                if again.is_err() { answer = again; }
            }
            // Look at this first: a stopped elaboration fails in any way.
            match answer {
                Ok(batch) => Ok(batch),
                Err(_) if limited.asked() => Err(vec![too_long("time")]),
                Err(e) => Err(self.explain(i, &e, &limited)?),
            }
        };
        if self.stop.asked() { return Ok(None) }
        let (batch, found) = match answer {
            Ok(batch) => (batch, vec![]),
            Err(found) => (self.leave_out(i)?, found),
        };
        let failed = !found.is_empty();
        let said = self.m.take_warnings().into_iter().filter(|_| !failed)
            .map(|w| Diagnostic { span: w.span(), severity: Severity::Error, message: w.message(self.text), notes: Vec::new() });
        if self.stop.asked() { return Ok(None) }
        let slot_delta = self.m.len().saturating_sub(count);
        let (stmt_known, stmt_hash) = if info.is_theorem && slot_delta == 1 { statement(self.m, &batch) } else { (None, None) };
        Ok(Some(CachedRoot {
            token_hash: info.token_hash, raw_hash: info.raw_hash, sig_hash: info.sig_hash, is_theorem: info.is_theorem,
            is_test: info.is_test, stmt_known, stmt_hash, slot_delta,
            failed,
            loaded_changed: self.load.slots() != loaded.as_slice(),
            diagnostics: found.into_iter().chain(said).map(|d| {
                let inside = |j: &usize| { let at = self.infos[*j].span; at.start <= d.span.start && d.span.end <= at.end };
                let root = Some(i).filter(inside).or_else(|| (0..i).find(inside)).unwrap_or(i);
                let by = self.infos[root].span.start;
                let notes = d.notes.into_iter().map(|(ns, m)| {
                    let s = if ns.end == 0 { ns } else { s::Span { start: ns.start.wrapping_sub(by), end: ns.end.wrapping_sub(by) } };
                    (s, m)
                }).collect();
                // The parameters of a `namespace` are before the first one, and in none.
                (root, Diagnostic { span: s::Span { start: d.span.start.wrapping_sub(by), end: d.span.end.wrapping_sub(by) }, notes, ..d })
            }).collect(),
            pointed_at: false,
        }))
    }

    /// The errors of a root, or a hint if it only follows from an earlier one.
    fn explain(&mut self, i: usize, e: &heather_elab_v2_arena::Error, stop: &Stop) -> Result<Vec<Diagnostic>> {
        let infos = self.infos;
        let info = &infos[i];
        let place = |span: s::Span| if span.end == 0 { info.span } else { span };
        let (span, message) = (place(e.span), e.to_string());
        let notes: Vec<_> = e.notes.iter().map(|(ns, m)| (*ns, m.clone())).collect();
        if let Some(broken) = self.m.take_missed() {
            let hint = Diagnostic { span, severity: Severity::Hint, message: format!("depends on broken declaration `{broken}`"), notes: Vec::new() };
            // What is wrong with the parameters of a group is said already.
            if !broken.ends_with("::#arguments") { self.follows.insert(i, broken); }
            return Ok(vec![hint])
        }
        if !e.is_hole() { return Ok(vec![Diagnostic::error_with_notes(span, message, notes)]) }
        // Go on after each hole, as if something of its type was there.
        self.m.list_holes(true);
        let answer = self.root(i, true, stop);
        let holes = self.m.take_holes();
        self.m.list_holes(false);
        let after = answer?.err().filter(|e| !e.is_from_hole());
        let mut found: Vec<_> = holes.into_iter().chain(after).map(|e| Diagnostic::error_with_notes(place(e.span), e.to_string(), e.notes)).collect();
        if !found.iter().any(|d| d.span == span) { found.push(Diagnostic::error_with_notes(span, message, notes)) }
        found.sort_by_key(|d| (d.span.start, d.span.end));
        Ok(found)
    }
}

/// Leave out checkpoints where that costs the least time later.
fn thin(checkpoints: &mut Vec<Arc<Checkpoint>>) {
    while checkpoints.len() > MAX_CHECKPOINTS {
        let gap = |i: usize| (checkpoints[i + 1].spent - checkpoints[i - 1].spent, checkpoints[i + 1].root - checkpoints[i - 1].root);
        let least = (1..checkpoints.len() - 1).min_by_key(|&i| gap(i)).unwrap();
        checkpoints.remove(least);
    }
}

fn statement(m: &Module, batch: &[Checked]) -> (Option<(u16, Expr)>, Option<Hash>) {
    let [Checked::Term(term)] = batch else { return (None, None) };
    let Some(last) = m.len().checked_sub(1) else { return (None, None) };
    let id = last as u32;
    let Ok(ty) = m.arena().decl_type(id) else { return (None, None) };
    let Ok(exported) = m.arena().export(ty) else { return (None, None) };
    let hash = wire::encode(&[Decl::Axiom {
        univ_params: term.univ_params,
        ty: exported.clone(),
    }])
    .ok()
    .map(|bytes| digest(&bytes));
    (Some((term.univ_params, exported)), hash)
}

fn unchanged(old: &CachedRoot, new: &RootInfo) -> bool {
    // An error can be at a place that depends on spaces.
    old.token_hash == new.token_hash && (old.diagnostics.is_empty() && !old.pointed_at || old.raw_hash == new.raw_hash)
}

fn first_change(old: &[CachedRoot], new: &[RootInfo]) -> usize { old.iter().zip(new).take_while(|(old, new)| unchanged(old, new)).count() }

impl RootInfo {
    fn of(text: &str, ast: &s::Ast<'_>, root: s::DeclId) -> Self {
        let (scope, id) = leaf(ast, root);
        let span = ast[root].span;
        let token_hash = root_hash(text, ast, &scope, span);
        let is_test = ast.is_test(id);
        let (is_theorem, sig_hash) = match &ast[id].kind.item {
            Item::Theorem(_, ty, _) if !ast[id].kind.instance && !is_test =>
                (true, root_hash(text, ast, &scope, s::Span { start: span.start, end: ast[*ty].span.end.max(span.start) })),
            _ => (false, token_hash),
        };
        let name = decl_display_name(ast, &scope, id);
        Self { scope, name, span, token_hash, raw_hash: digest(text[span].as_bytes()), sig_hash, is_theorem, is_test }
    }
}

fn fingerprint(files: &[files::Source]) -> Hash {
    let mut bytes = Vec::new();
    for file in files {
        field(&mut bytes, file.name.as_bytes());
        field(&mut bytes, file.text.as_bytes());
    }
    digest(&bytes)
}

fn root_hash(source: &str, ast: &s::Ast<'_>, scope: &str, span: s::Span) -> Hash {
    let start = ast.tokens.partition_point(|t| t.span.start < span.start);
    let end = ast.tokens.partition_point(|t| t.span.start < span.end);
    let mut bytes = Vec::new();
    field(&mut bytes, scope.as_bytes());
    bytes.extend(token_bytes(source, &ast.tokens[start..end]));
    digest(&bytes)
}

fn decl_display_name(ast: &s::Ast<'_>, scope: &str, id: s::DeclId) -> String {
    if let Some(req) = generated(ast, id) { return format!("{scope}{}", req.name()) }
    match &ast[id].kind.item {
        Item::Fn(h, ..)
        | Item::Theorem(h, ..)
        | Item::Axiom(h, ..)
        | Item::Inductive(h, ..)
        | Item::Struct(h, ..)
        | Item::Coinductive(h, ..) => format!("{scope}{}", ast[h.name.kind]),
        Item::Mutual(ids) => ids
            .first()
            .map(|&first| decl_display_name(ast, scope, first))
            .unwrap_or_else(|| "mutual".into()),
        Item::Register(table, _) => format!("register {}", ast[table.kind]),
        Item::LinkedDesignation(op, _) => format!("designation {}", ast[op.kind]),
        _ => "declaration".into(),
    }
}

fn generated(ast: &s::Ast<'_>, id: s::DeclId) -> Option<derive_wire::Request> { derive_wire::request(ast, id).ok()? }

/// What an instance is for, as in `Add<Point>`.
fn instance_type(ast: &s::Ast<'_>, id: s::DeclId) -> Option<s::ExprId> {
    match &ast[id].kind.item {
        Item::Fn(_, ty, _) | Item::Theorem(_, ty, _) | Item::Axiom(_, ty) if ast[id].kind.instance => Some(*ty),
        _ => None,
    }
}

/// The names that a declaration adds. A [Unit] has the same ones as its rows,
/// but only if the whole text is without errors.
fn declared_names(ast: &s::Ast<'_>, scope: &str, id: s::DeclId) -> Vec<String> {
    if ast.is_test(id) { return vec![] }
    let decl = &ast[id].kind;
    if let Some(req) = generated(ast, id) { return vec![req.name()] }
    let names = match &decl.item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
            let name = ast[h.name.kind];
            if decl.instance && name == "instance" { return vec![] }
            let mut names = vec![name.to_owned()];
            if let Item::Fn(_, _, body) = &decl.item && !decl.instance {
                names.extend(Module::loop_names(ast, *body).into_iter().map(|inner| format!("{name}::{inner}")));
            }
            if ast.has_equation(id) {
                names.extend(["#step", "#agrees", "_eq"].map(|end| format!("{name}{end}")));
            }
            names
        }
        Item::Mutual(ids) if ast.is_recursion(id) => {
            let name = |id: s::DeclId| match &ast[id].kind.item {
                Item::Fn(h, ..) | Item::Theorem(h, ..) => Module::qualifier(ast, id).iter().chain([&h.name]).map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"),
                _ => String::new(),
            };
            let members: Vec<_> = ids.iter().map(|&id| name(id)).collect();
            let mut names = members.clone();
            if matches!(ast[ids[0]].kind.item, Item::Fn(..)) {
                names.extend(members.iter().map(|m| format!("{m}_eq")));
                names.extend(["#step", "#agrees", "_eq"].map(|end| format!("{}#all{end}", members[0])));
            }
            names.push(format!("{}#all", members[0]));
            names
        }
        Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..) | Item::Mutual(_) => nominal::names(ast, id).map_or(vec![], |n| n.1),
        _ => vec![],
    };
    names.into_iter().map(|name| format!("{scope}{name}")).collect()
}

/// Conservatively detect direct imports that contribute no referenced names,
/// operators, instances, tactics, or exports to the current clean file.
fn detect_unused_imports(source: &str, ast: &s::Ast<'_>, build: &Build, imports: &[String], filters: &[Filter], spans: &[s::Span]) -> Vec<(String, s::Span)> {
    let tokens: BTreeSet<&str> = ast.tokens.iter().map(|t| &source[t.span]).collect();
    let syms: BTreeSet<&str> = ast.symbols.iter().copied().collect();
    let uses_tactics = Module::uses_tactics(ast, s::Span { start: 0, end: u32::MAX });
    let uses_loops_or_mut = ["while", "for", "decreases", "mut"].iter().any(|k| tokens.contains(k));
    let uses_arith = ast.exprs.iter().any(|e| {
        matches!(
            e.kind,
            s::Expr::Binary(
                s::Binary::Add
                    | s::Binary::Mul
                    | s::Binary::Sub
                    | s::Binary::Div
                    | s::Binary::Rem
                    | s::Binary::Lt
                    | s::Binary::Le
                    | s::Binary::Gt
                    | s::Binary::Ge
                    | s::Binary::Divides,
                ..
            )
        )
    });
    let mut path_strings: BTreeSet<String> = BTreeSet::new();
    for expr in &ast.exprs {
        if let s::Expr::Path(parts) = &expr.kind && parts.len() > 1 {
            path_strings.insert(parts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
        }
    }

    let mut unused = Vec::new();
    for ((dep, filter), &span) in imports.iter().zip(filters).zip(spans) {
        if filter.export {
            continue;
        }
        let Some(seg) = build.modules.get(dep.as_str()) else { continue };
        // Check if any public symbol exported by `dep` (or its transitive chain) is mentioned.
        let mut used = false;
        for sym in seg.public().list() {
            if sym.is_synthetic() {
                continue;
            }
            if let Some(sel) = &filter.selection && !sel.contains(&sym.name) {
                continue;
            }
            let short = sym.name.rsplit("::").next().unwrap_or(&sym.name);
            if syms.contains(short)
                || syms.contains(sym.name.as_str())
                || path_strings.contains(&sym.name)
                || path_strings.contains(&format!("{}::{}", sym.module, sym.name))
            {
                used = true;
                break;
            }
        }
        if used {
            continue;
        }
        // Check registries (operators, instances, tactics, omega/grind rules) in `dep` and its deps.
        for mod_name in std::iter::once(dep).chain(seg.dependencies().iter()) {
            let Some(mseg) = build.modules.get(mod_name.as_str()) else { continue };
            let delta = &mseg.registry_delta;
            if delta.designations.iter().any(|d| tokens.contains(d.op.as_str())) {
                used = true;
                break;
            }
            if !delta.instances.is_empty() && (uses_arith || uses_tactics || uses_loops_or_mut) {
                used = true;
                break;
            }
            if !delta.entries.is_empty() && uses_tactics {
                used = true;
                break;
            }
            if uses_loops_or_mut && (mod_name.ends_with("::loop") || mod_name.ends_with("::condition")) {
                used = true;
                break;
            }
        }
        if !used {
            unused.push((dep.clone(), span));
        }
    }
    unused
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_declares_the_same_names_in_both_paths() {
        let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
        let mut folders: Vec<_> = ["std/core", "std/num", "std/data", "std/algebra", "native/machine"].iter().map(|f| lib.join(f)).collect();
        let mut seen = 0;
        while let Some(folder) = folders.pop() {
            for entry in fs::read_dir(folder).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() { folders.push(path); continue }
                if path.extension().is_none_or(|e| e != "hthr") { continue }
                let source = fs::read_to_string(&path).unwrap();
                let ast = scoped_ast(&source);
                let own: BTreeSet<_> = ast.roots.iter().flat_map(|&root| { let (scope, id) = leaf(&ast, root); declared_names(&ast, &scope, id) }).collect();
                let unit = Unit::parse(&source).unwrap();
                let rows: BTreeSet<_> = unit.rows.iter().map(|row| row.0.clone()).filter(|name| !name.starts_with("$instance")).collect();
                assert_eq!(own, rows, "{}", path.display());
                seen += rows.len();
            }
        }
        assert!(seen > 1000, "{seen}");
    }
}
