//! Modules and name resolution (docs/language/modules-design.md §4–5).
//!
//! Ψ is nameless — a `GlobalVar` is a de Bruijn index into one flat telescope
//! — so a module system lives entirely here: every name table keys
//! `(module, name)`, and a *reference* is resolved against the referring
//! module's visibility (its own declarations, its imports, and the implicitly
//! imported prelude).
//!
//! The regime, in one paragraph, because every function below is a corollary
//! of it: a name that resolves uniquely across everything visible just works,
//! unqualified; a name declared in two visible modules is **ambiguous at
//! use**, an error naming both origins rather than a silent first-match; a
//! file's own declaration beats an unlisted imported name (the file you are
//! reading beats the file you are not); a name written in an `import`'s list
//! is a standing disambiguation, so it beats an unlisted collision and
//! *conflicts* with a local declaration of the same name. Import order never
//! decides anything. The consequence that pays for it: library growth can
//! introduce errors, never reinterpretations.

use std::collections::HashMap;
use heather_kernel::rc::Rc;

use heather_syntax::{Decl, Visibility};

use super::ParamMeta;
use crate::layered::{Layer, Layered, NameMap, NameSet, index_hash};
use crate::module_image::LazyDecl;

thread_local! {
    /// While recording: the last `::` segment of every name and module this
    /// thread looked up, the early cutoff's account of what an elaboration
    /// could have observed of the world's names beyond what its source
    /// spells — an operator's fallback name, a tactic's lemma
    /// (`docs/infrastructure/module-interface-cutoff-design.md` §2).
    ///
    /// Every lookup of every name in a file comes through here, most of them
    /// for a name already in the record, so the question "is it noted" is
    /// one hash of the segment and the record is sorted once, when taken
    /// (`issues/name-lookup-record-cost.md`).
    static QUERIED: std::cell::RefCell<Option<NameSet<String>>> =
        const { std::cell::RefCell::new(None) };
    static RECORDING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The last `::` or `/` segment of `name`: what follows its last `::` or `/`,
/// or all of it. Stopping at `/` too ensures a hierarchical canonical module
/// name (`"regex/dfa"`) records its leaf segment (`"dfa"`), matching
/// `source_identifiers`.
fn last_segment(name: &str) -> &str {
    let bytes = name.as_bytes();
    let mut at = bytes.len();
    while at >= 1 {
        if bytes[at - 1] == b'/' {
            return &name[at..];
        }
        if at >= 2 && bytes[at - 1] == b':' && bytes[at - 2] == b':' {
            // `:` is one byte and never part of another character's encoding.
            return &name[at..];
        }
        at -= 1;
    }
    name
}

#[inline]
fn note(name: &str) {
    if !RECORDING.with(|r| r.get()) {
        return;
    }
    QUERIED.with(|q| {
        if let Some(set) = q.borrow_mut().as_mut() {
            let last = last_segment(name);
            if !set.contains(last) {
                set.insert(last.to_string());
            }
        }
    });
}

/// Start recording this thread's name lookups, dropping any earlier record.
pub fn record_name_lookups() {
    RECORD.with(|r| r.set(r.get() + 1));
    RECORDING.with(|r| r.set(true));
    QUERIED.with(|q| *q.borrow_mut() = Some(Default::default()));
}

/// Stop recording and return what was looked up since
/// [`record_name_lookups`]; `None` when nothing was recording.
pub fn take_name_lookups() -> Option<std::collections::BTreeSet<String>> {
    RECORD.with(|r| r.set(r.get() + 1));
    RECORDING.with(|r| r.set(false));
    QUERIED.with(|q| q.borrow_mut().take()).map(|noted| noted.into_iter().collect())
}

/// Whether this thread is currently recording name lookups.
pub(crate) fn is_recording_name_lookups() -> bool {
    RECORDING.with(|r| r.get())
}

/// Merge a worker thread's recorded name lookups into this thread's active record.
pub(crate) fn merge_name_lookups(names: &std::collections::BTreeSet<String>) {
    if !RECORDING.with(|r| r.get()) {
        return;
    }
    QUERIED.with(|q| {
        if let Some(set) = q.borrow_mut().as_mut() {
            for name in names {
                if !set.contains(name.as_str()) {
                    set.insert(name.clone());
                }
            }
        }
    });
}

thread_local! {
    /// Which record [`QUERIED`] is: stepped whenever one starts or is taken,
    /// so that a lookup answered from a table ([`CommonClosure`]) knows
    /// whether this record already has the names its walk would have noted.
    static RECORD: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The record, the closure and how much of that closure's walk has been
    /// noted in the record ([`CommonClosure::note_walk`]).
    static WALK_NOTED: std::cell::Cell<(u64, u64, usize)> = const { std::cell::Cell::new((0, 0, 0)) };
}

/// Which table a name lives in. Resolution is by name first and kind second —
/// two modules that declare the same name are ambiguous whatever the two
/// declarations *are*, and a module never declares one name twice — so this
/// exists to answer "is this global a global?" after the module is known, and
/// to phrase duplicate-declaration errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NameKind {
    /// A `fn` or `theorem`.
    Global,
    /// An `inductive`/`record` declaration (including a machine-named
    /// skeleton).
    Inductive,
    /// A constructor. Keyed by its *own* name, and qualified by its **type**
    /// (`Option::None`), which is how constructors are already keyed
    /// per-inductive.
    Ctor,
    /// A `meta fn`.
    Meta,
}

/// Convert a surface module path (`"regex::dfa"`) into its canonical internal
/// module name (`"regex/dfa"`). Single-segment names are unchanged.
///
/// Canonical module names use `/` internally while qualified table keys use
/// `::` between module and declaration (`"regex/dfa::Dfa::run"`), keeping
/// [`split_qual`] O(1) and unambiguous everywhere without consulting [`Names`]
/// (`docs/language/module-paths-design.md` §4.1).
pub fn canonical_module_name(surface: &str) -> String {
    if surface.contains("::") {
        surface.replace("::", "/")
    } else {
        surface.to_string()
    }
}

/// Resolve a possibly-relative module path (`self::sub`, `super`, `super::sib`,
/// `super::super::a`) against `current_module`, returning its canonical `/`
/// module name (`issues/package-relative-imports.md`).
///
/// Non-relative paths normalize via [`canonical_module_name`]. Misplaced
/// `self`/`super` segments, bare `self`, or `super` climbing past the package
/// root return an explanatory error.
pub fn resolve_relative_module_name(current_module: &str, written: &str) -> Result<String, String> {
    let canon_cur = canonical_module_name(current_module);
    let segs: Vec<&str> = written.split("::").flat_map(|s| s.split('/')).collect();
    if segs.is_empty() {
        return Ok(String::new());
    }
    if segs[0] == "self" {
        if segs.len() == 1 {
            return Err(
                "a module cannot import `self`: to import a child submodule, write `import self::<sub>;`"
                    .to_string(),
            );
        }
        if let Some(&bad) = segs[1..].iter().find(|&&s| s == "self" || s == "super") {
            return Err(format!(
                "relative segment `{bad}` is only allowed at the start of a module path (`{written}`)"
            ));
        }
        let mut out = canon_cur;
        for seg in &segs[1..] {
            out.push('/');
            out.push_str(seg);
        }
        return Ok(out);
    }
    if segs[0] == "super" {
        let ups = segs.iter().take_while(|&&s| s == "super").count();
        let tail = &segs[ups..];
        if let Some(&bad) = tail.iter().find(|&&s| s == "self" || s == "super") {
            return Err(format!(
                "relative segment `{bad}` is only allowed at the start of a module path (`{written}`)"
            ));
        }
        let cur_segs: Vec<&str> = canon_cur.split('/').collect();
        if ups >= cur_segs.len() {
            if cur_segs.len() == 1 {
                return Err(format!(
                    "cannot use `super` from top-level module `{}`: there is no enclosing package",
                    surface_module_name(&canon_cur),
                ));
            }
            return Err(format!(
                "cannot resolve `{written}` from `{}`: too many `super::` segments above package root `{}`",
                surface_module_name(&canon_cur),
                cur_segs[0],
            ));
        }
        let mut parts: Vec<&str> = cur_segs[..cur_segs.len() - ups].to_vec();
        parts.extend_from_slice(tail);
        return Ok(parts.join("/"));
    }
    if let Some(&bad) = segs[1..].iter().find(|&&s| s == "self" || s == "super") {
        return Err(format!(
            "relative segment `{bad}` is only allowed at the start of a module path (`{written}`)"
        ));
    }
    Ok(canonical_module_name(written))
}

/// Resolve a module-path prefix appearing in a qualified expression/written
/// path (`self::x`, `self::sub::x`, `super::x`, `super::sib::x`) against
/// `current_module`. Unlike [`resolve_relative_module_name`], bare `"self"`
/// resolves to `current_module` itself so `self::decl` qualifies a local
/// declaration; invalid relative prefixes return `None`.
pub fn resolve_relative_prefix(current_module: &str, written_prefix: &str) -> Option<String> {
    if written_prefix == "self" {
        return Some(canonical_module_name(current_module));
    }
    resolve_relative_module_name(current_module, written_prefix).ok()
}

/// Convert a canonical internal module name (`"regex/dfa"`) into its surface
/// spelling (`"regex::dfa"`).
pub fn surface_module_name(canonical: &str) -> String {
    if canonical.contains('/') {
        canonical.replace('/', "::")
    } else {
        canonical.to_string()
    }
}

/// The leaf segment of a canonical module name (`"dfa"` for `"regex/dfa"`,
/// `"nat"` for `"nat"`): the default short qualifier bound in scope by a
/// direct import (`docs/language/module-paths-design.md` §4.2).
pub fn module_leaf(canonical: &str) -> &str {
    canonical.rsplit('/').next().unwrap_or(canonical)
}

/// The enclosing package root of a canonical module name (`"regex"` for both
/// `"regex"` and `"regex/dfa"`, `"nat"` for `"nat"`).
pub fn package_of(canonical: &str) -> &str {
    canonical.split('/').next().unwrap_or(canonical)
}

/// Whether a declaration owned by `owner` with visibility `vis` may be
/// referenced from `viewer`.
pub(crate) fn vis_allows(vis: Visibility, owner: &str, viewer: &str) -> bool {
    match vis {
        Visibility::Public => true,
        Visibility::Package => package_of(owner) == package_of(viewer),
        Visibility::Private => owner == viewer,
    }
}

/// User-facing diagnostic when a name is declared in an imported/reached module
/// but inaccessible due to `priv` or `pkg` visibility.
pub(crate) fn inaccessible_msg(name: &str, owner: &str, vis: Visibility, viewer: &str) -> String {
    match vis {
        Visibility::Private => format!(
            "`{name}` is `priv` in `{}` and cannot be accessed from `{}`",
            surface_module_name(owner),
            surface_module_name(viewer),
        ),
        Visibility::Package => format!(
            "`{name}` is `pkg`-private to package `{}` (declared in `{}`) and cannot be accessed from `{}`",
            package_of(owner),
            surface_module_name(owner),
            surface_module_name(viewer),
        ),
        Visibility::Public => format!("`{name}` is inaccessible"),
    }
}

/// User-facing diagnostic when an external module tries to import or reference
/// a `pkg module;` submodule from outside its package.
pub(crate) fn pkg_module_msg(target: &str, viewer: &str) -> String {
    let pkg = package_of(target);
    format!(
        "module `{}` is `pkg`-private to package `{pkg}` and cannot be accessed from `{}` (import `{pkg}` instead)",
        surface_module_name(target),
        surface_module_name(viewer),
    )
}

/// Format an internal qualified key (`"regex/dfa::Dfa::run"`) for user-facing
/// diagnostics (`"regex::dfa::Dfa::run"`).
pub fn display_key(key: &str) -> String {
    if key.contains('/') {
        key.replace('/', "::")
    } else {
        key.to_string()
    }
}

/// One import of one module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ImportSpec {
    /// Canonical module name (`"nat"`, `"regex/dfa"`).
    pub module: String,
    /// Optional explicit local qualifier alias (`import regex::dfa as rdfa;`).
    /// When `None`, [`module_leaf(&self.module)`] is the short qualifier in scope.
    pub alias: Option<String>,
    /// The `::{…}` list, if written. Empty for a plain `import m;`.
    pub listed: Vec<String>,
    /// Selected public names, including constructors of selected inductives.
    pub exported: Vec<String>,
    /// `import m hiding instances;`: suppress ambient instances from `m`
    /// (and from transitive dependencies only reached through hiding edges).
    pub hide_instances: bool,
    /// `import m hiding instances::ClassName;` / `instances::{C1, C2}`:
    /// suppress ambient instances of the listed classes from `m`.
    pub hide_instance_classes: Vec<String>,
    /// `import m hiding designations;`: suppress ambient operator designations
    /// from `m` (and from transitive dependencies only reached through hiding edges).
    pub hide_designations: bool,
    /// `import m hiding evidence;`: suppress ambient `evidence theorem` rules
    /// from `m` (and from transitive dependencies only reached through hiding edges).
    pub hide_evidence: bool,
}

impl ImportSpec {
    /// The short qualifier this direct import binds in scope: its explicit
    /// `as` alias if given, else the leaf segment of its module path.
    pub(crate) fn short_qualifier(&self) -> &str {
        self.alias.as_deref().unwrap_or_else(|| module_leaf(&self.module))
    }
}

/// The visibility of the module currently being elaborated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scope {
    pub module: String,
    /// True when this module opens with `pkg module;` — external packages
    /// cannot import it or reference it via written paths.
    pub pkg_private: bool,
    pub(crate) imports: Vec<ImportSpec>,
    /// The modules the source's paths name without importing them
    /// (`fs::read`, docs/language/modules-design.md §3.8): in this module's
    /// closure, qualified only, and not passed on to its importers, so not
    /// stored in its image.
    pub paths: Vec<String>,
    /// Its tactic-only imports (`import m for tactics;`,
    /// issues/tactic-only-imports.md): visible, with their closures, only
    /// while a `by`'s tactic expression is elaborated ([`Scope::for_tactics`]),
    /// and never walked by an importer. Stored in its image apart from
    /// `imports`, which a client reads.
    pub tactics: Vec<String>,
}

impl Scope {
    pub fn new(module: impl Into<String>) -> Self {
        Scope {
            module: module.into(),
            pkg_private: false,
            imports: Vec::new(),
            paths: Vec::new(),
            tactics: Vec::new(),
        }
    }

    /// The scope a `by`'s tactic expression is elaborated in: this one with
    /// its tactic-only imports read as ordinary imports. `None` when it has
    /// none, and the scope is the module's own.
    pub fn for_tactics(&self) -> Option<Scope> {
        if self.tactics.is_empty() {
            return None;
        }
        let mut scope = self.clone();
        for m in &self.tactics {
            if !scope.imports_module(m) {
                scope.imports.push(ImportSpec {
                    module: m.clone(),
                    alias: None,
                    listed: Vec::new(),
                    exported: Vec::new(),
                    hide_instances: false,
                    hide_instance_classes: Vec::new(),
                    hide_designations: false,
                    hide_evidence: false,
                });
            }
        }
        scope.tactics.clear();
        Some(scope)
    }

    /// Every module a *reference* here may reach, own module first. The
    /// prelude is an implicit import of every module and is appended by the
    /// caller (it is not in `imports`, so that a file's written imports stay
    /// exactly what it wrote).
    pub fn imports_module(&self, m: &str) -> bool {
        self.imports.iter().any(|i| i.module == m)
    }
}

/// The module a name was declared in, plus what kind of declaration it was.
#[derive(Clone, Debug)]
struct NameEntry {
    module: String,
    /// Canonical declaration module; `module` may be a reexporting facade.
    origin: String,
    kind: NameKind,
    vis: Visibility,
}

impl NameEntry {
    fn observation(&self) -> (String, String, u8) {
        let kind = match self.kind {
            NameKind::Global => 0,
            NameKind::Inductive => 1,
            NameKind::Ctor => 2,
            NameKind::Meta => 3,
        };
        let vis_bits = match self.vis {
            Visibility::Public => 0,
            Visibility::Package => 1,
            Visibility::Private => 2,
        };
        (self.module.clone(), self.origin.clone(), kind | (vis_bits << 4))
    }
}

/// Name → every declaration of it, across all modules elaborated so far.
///
/// The tables themselves stay keyed by the qualified string `module::name`
/// ([`qkey`]); this is the index that makes "which modules declare `sub`?" a
/// lookup rather than a scan, and it is the only place ambiguity is visible.
#[derive(Clone, Default)]
struct NameIndex {
    by_name: NameMap<String, Vec<NameEntry>>,
}

/// One module-sized name-registry delta. Sealed layers are immutable and
/// shared; only the current layer is detached when a suffix commits a name.
#[derive(Clone, Default)]
struct NameLayer {
    module_scopes: NameMap<String, Scope>,
    index: NameIndex,
    globals: NameMap<String, GlobalInfo>,
    by_abs: NameMap<u32, String>,
    member_bases: NameSet<String>,
    surface_decls: NameMap<String, Rc<LazyDecl>>,
}

/// [`NameLayer`]'s tables, as the layer index numbers them.
const SCOPES: usize = 0;
const NAMES: usize = 1;
const GLOBALS: usize = 2;
const BY_ABS: usize = 3;
const MEMBER_BASES: usize = 4;
const SURFACE: usize = 5;

impl Layer for NameLayer {
    const TABLES: usize = 6;

    fn keys(&self, table: usize, out: &mut dyn FnMut(u64)) {
        match table {
            SCOPES => self.module_scopes.keys().for_each(|k| out(index_hash(k.as_str()))),
            NAMES => self.index.by_name.keys().for_each(|k| out(index_hash(k.as_str()))),
            GLOBALS => self.globals.keys().for_each(|k| out(index_hash(k.as_str()))),
            BY_ABS => self.by_abs.keys().for_each(|k| out(index_hash(k))),
            MEMBER_BASES => self.member_bases.iter().for_each(|k| out(index_hash(k.as_str()))),
            SURFACE => self.surface_decls.keys().for_each(|k| out(index_hash(k.as_str()))),
            _ => unreachable!("NameLayer has {} tables", Self::TABLES),
        }
    }

    #[inline]
    fn table_is_empty(&self, table: usize) -> bool {
        match table {
            SCOPES => self.module_scopes.is_empty(),
            NAMES => self.index.by_name.is_empty(),
            GLOBALS => self.globals.is_empty(),
            BY_ABS => self.by_abs.is_empty(),
            MEMBER_BASES => self.member_bases.is_empty(),
            SURFACE => self.surface_decls.is_empty(),
            _ => unreachable!("NameLayer has {} tables", Self::TABLES),
        }
    }

    #[inline]
    fn should_seal_on_cow(&self) -> bool {
        self.globals.len() >= 16
    }
}

impl NameLayer {
    fn is_empty(&self) -> bool {
        self.module_scopes.is_empty()
            && self.index.by_name.is_empty()
            && self.globals.is_empty()
            && self.by_abs.is_empty()
            && self.member_bases.is_empty()
            && self.surface_decls.is_empty()
    }
}

/// Committed ordinary declarations and the indexes that make them nameable.
///
/// These tables are one invariant, not four independent caches: a global is
/// visible only when its ambiguity entry, Ψ coordinate, member fast-path and
/// restatable surface signature have landed together. Keeping the fields
/// private makes [`Names::commit_global`] the only way to create that state.
#[derive(Clone)]
pub(crate) struct Names {
    scope: Scope,
    tables: Layered<NameLayer>,
    /// The common prelude's import closure as [`common_reaches`] walks it,
    /// made at the first asking. It is a function of the module scopes, so
    /// [`Names::enter_scope`], their one writer, drops it when it writes one;
    /// a snapshot carries the closure of the tables it carries.
    common: std::sync::OnceLock<Rc<CommonClosure>>,
    /// The current scope's own import closure, walked as [`common_reaches`]
    /// walks the prelude's, for [`closure_reaches`]: kept for the scope
    /// that was current when it was made, and dropped with `common`.
    closure: ClosureCell,
    /// Cached ambient registry visibility (instances & designations) for the
    /// last queried scope, respecting `import M hiding ...;`. Invalidated
    /// whenever any module scope changes.
    registry_vis: RegistryVisCell,
}

/// Cached per-scope visible module sets for ambient instances, designations,
/// and evidence rules, plus per-class instance hiding sets.
struct RegistryVisibility {
    visible_instances: std::collections::BTreeSet<String>,
    /// For each class filter written in a `hiding instances::<Class>` clause
    /// on any direct import of this scope, the set of modules whose instances
    /// of that class remain visible.
    visible_instances_by_class: Vec<(String, std::collections::BTreeSet<String>)>,
    visible_designations: std::collections::BTreeSet<String>,
    visible_evidence: std::collections::BTreeSet<String>,
}

/// Does a class filter written in `hiding instances::<filter>` match `class_key`
/// (e.g. `"algebra::Monoid"` or `"std/algebra::Monoid"`)?
pub(crate) fn class_filter_matches(filter: &str, class_key: &str) -> bool {
    if filter == class_key {
        return true;
    }
    if let Some((fmod, fname)) = filter.rsplit_once("::") {
        let canon = format!("{}::{fname}", canonical_module_name(fmod));
        if canon == class_key {
            return true;
        }
        // Also allow matching by leaf module name (`algebra::Monoid` vs `std/algebra::Monoid`).
        if let Some((cmod, cname)) = class_key.rsplit_once("::")
            && cname == fname
            && module_leaf(cmod) == fmod
        {
            return true;
        }
        false
    } else {
        class_key.rsplit("::").next() == Some(filter)
    }
}

impl RegistryVisibility {
    fn compute(names: &Names, scope: &Scope) -> Self {
        let mut class_filters: Vec<String> = Vec::new();
        for imp in &scope.imports {
            for cls in &imp.hide_instance_classes {
                if !class_filters.contains(cls) {
                    class_filters.push(cls.clone());
                }
            }
        }
        let visible_instances_by_class = class_filters
            .into_iter()
            .map(|cls| {
                let set = Self::walk(names, scope, |i| {
                    i.hide_instances || i.hide_instance_classes.iter().any(|c| c == &cls)
                });
                (cls, set)
            })
            .collect();
        RegistryVisibility {
            visible_instances: Self::walk(names, scope, |i| i.hide_instances),
            visible_instances_by_class,
            visible_designations: Self::walk(names, scope, |i| i.hide_designations),
            visible_evidence: Self::walk(names, scope, |i| i.hide_evidence),
        }
    }

    fn walk(
        names: &Names,
        scope: &Scope,
        is_hidden: impl Fn(&ImportSpec) -> bool,
    ) -> std::collections::BTreeSet<String> {
        let mut explicitly_hidden: std::collections::BTreeSet<&str> =
            std::collections::BTreeSet::new();
        for imp in &scope.imports {
            if is_hidden(imp) {
                explicitly_hidden.insert(imp.module.as_str());
            }
        }
        let mut visible: std::collections::BTreeSet<String> =
            std::collections::BTreeSet::new();
        visible.insert(PRELUDE_MODULE.to_string());
        let mut stack: Vec<String> = Vec::new();
        for imp in &scope.imports {
            if !is_hidden(imp) && !visible.contains(&imp.module) {
                stack.push(imp.module.clone());
            }
        }
        for p in &scope.paths {
            if !explicitly_hidden.contains(p.as_str()) && !visible.contains(p) {
                stack.push(p.clone());
            }
        }
        while let Some(m) = stack.pop() {
            if !visible.insert(m.clone()) {
                continue;
            }
            let Some(s) = names.tables.find(SCOPES, m.as_str(), |layer| layer.module_scopes.get(m.as_str())) else {
                continue;
            };
            for imp in &s.imports {
                if !is_hidden(imp) && !visible.contains(&imp.module) {
                    stack.push(imp.module.clone());
                }
            }
        }
        for h in explicitly_hidden {
            visible.remove(h);
        }
        visible
    }
}

#[derive(Default)]
struct RegistryVisCell(std::sync::Mutex<Option<(Scope, Rc<RegistryVisibility>)>>);

impl Clone for RegistryVisCell {
    fn clone(&self) -> Self {
        RegistryVisCell(std::sync::Mutex::new(
            self.0.lock().unwrap_or_else(|e| e.into_inner()).clone(),
        ))
    }
}

/// [`Names::closure`]: the last scope [`closure_reaches`] walked, and its
/// walk. Replaced when another scope asks; a clone of the tables carries a
/// copy, never a share, since the closure is a function of their scopes.
#[derive(Default)]
struct ClosureCell(std::sync::Mutex<Option<(Scope, Rc<CommonClosure>)>>);

impl Clone for ClosureCell {
    fn clone(&self) -> Self {
        ClosureCell(std::sync::Mutex::new(self.0.lock().unwrap_or_else(|e| e.into_inner()).clone()))
    }
}

/// The walk of the common prelude's import closure, kept
/// ([`Names::common`]): which modules it pops, in order, and for each module
/// some popped module imports, how many had been popped when it was first
/// met. That is everything [`common_reaches`] reads off the walk, the names
/// it notes included.
struct CommonClosure {
    id: u64,
    popped: Vec<String>,
    met_after: NameMap<String, usize>,
}

impl CommonClosure {
    /// The walk [`common_reaches`] did per asking, done once, to its end.
    fn walk(names: &Names) -> CommonClosure {
        Self::walk_from(names, COMMON_MODULE, None)
    }

    /// The same walk from `root`; with `scope`, `root`'s imports are read
    /// off that scope rather than the tables (the scope being elaborated
    /// need not be in them yet).
    fn walk_from(names: &Names, root: &str, scope: Option<&Scope>) -> CommonClosure {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let mut popped: Vec<String> = Vec::new();
        let mut met_after: NameMap<String, usize> = NameMap::default();
        let mut seen: NameSet<&str> = NameSet::default();
        seen.insert(root);
        let mut stack: Vec<&str> = vec![root];
        while let Some(m) = stack.pop() {
            popped.push(m.to_string());
            let s = match scope {
                Some(s) if m == root => s,
                _ => match names.tables.find(SCOPES, m, |layer| layer.module_scopes.get(m)) {
                    Some(s) => s,
                    None => continue,
                },
            };
            // The root's written paths join its imports here (§3.8); another
            // module's do not reach its importers.
            let paths: &[String] = if m == root { &s.paths } else { &[] };
            for i in s.imports.iter().map(|i| &i.module).chain(paths) {
                // The root is never met: asked for, it is the answer only if
                // a module of the closure imports it.
                if i == root {
                    met_after.entry(i.clone()).or_insert(popped.len());
                }
                if seen.insert(i) {
                    met_after.entry(i.clone()).or_insert(popped.len());
                    stack.push(i);
                }
            }
        }
        CommonClosure { id: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed), popped, met_after }
    }

    /// Note the first `upto` modules of the walk in the record, as the walk
    /// would have: once per record, since a noted name stays noted.
    fn note_walk(&self, upto: usize) {
        QUERIED.with(|q| {
            let mut q = q.borrow_mut();
            let Some(set) = q.as_mut() else { return };
            let record = RECORD.with(|r| r.get());
            let done = match WALK_NOTED.with(|n| n.get()) {
                (r, id, done) if r == record && id == self.id => done,
                _ => 0,
            };
            for m in self.popped.iter().take(upto).skip(done) {
                let last = last_segment(m);
                if !set.contains(last) {
                    set.insert(last.to_string());
                }
            }
            WALK_NOTED.with(|n| n.set((record, self.id, done.max(upto))));
        });
    }
}

/// A callable global's Ψ coordinate and surface parameter metadata.
///
/// Functions and theorems are both referenced as `u^δ`; their Ψ binding says
/// whether a body is transparent, while this registry supplies only the
/// coordinate and the surface calling convention.
#[derive(Clone)]
pub(crate) struct GlobalInfo {
    pub(crate) abs: u32,
    pub(crate) params: Rc<Vec<ParamMeta>>,
}

/// Everything the name registry installs for one ordinary declaration.
#[derive(Clone)]
pub(crate) struct GlobalRegistration {
    pub(crate) name: String,
    pub(crate) key: String,
    pub(crate) params: Rc<Vec<ParamMeta>>,
    pub(crate) member_base: Option<String>,
    pub(crate) surface: Rc<LazyDecl>,
    pub(crate) vis: Visibility,
}

/// The result of resolving one written name against one scope.
pub(crate) enum NameRes {
    /// The module the name resolves to. The table lookup is
    /// `qkey(module, base)`.
    Found(String),
    /// Declared in two or more visible modules and not disambiguated: an
    /// error at the *use*, listing origins.
    Ambiguous(Vec<String>),
    /// Nothing visible declares it.
    NotFound,
    /// Written `m::n` where `m` is neither a visible module nor a visible
    /// type: the diagnostic wants to say which half is wrong.
    NoSuchQualifier(String),
    /// A name the surface does not have, with the sentence that says so: a
    /// generated name written in user source, or an access path naming no
    /// declaration (`access.rs`,
    /// `docs/native/repr-access-spellings-design.md` §6). Never produced by
    /// [`resolve`] — the elaborator decides it before consulting the tables,
    /// because the name may well *be* in them.
    Restricted(String),
}

/// The key every name table uses: `module::name`. Deliberately the same
/// string the surface writes for a qualified reference, so a table dump and a
/// diagnostic read alike.
///
/// Built by hand, at its final size: `format!` goes through the formatting
/// machinery and grows the string as it writes, and every keyed lookup
/// builds one of these.
pub(crate) fn qkey(module: &str, name: &str) -> String {
    let mut key = String::with_capacity(module.len() + 2 + name.len());
    key.push_str(module);
    key.push_str("::");
    key.push_str(name);
    key
}

/// Split a written reference into its qualifier and base name. `None` for an
/// unqualified name.
///
/// The split is at the **first** `::`, and that is the whole reading of a
/// three-segment name: module names are single-segment, so `int::Le::Decide`
/// is the module `int` and the declared name `Le::Decide` — which is exactly
/// how a member of a type's namespace was already keyed
/// (`Elaborator::key_of_declared_kinds`). The lexer joins a chain as of
/// 2026-08-17 (`docs/elaborator/instance-resolved-key-design.md` §5); nothing here had to
/// move for it.
///
/// A byte scan, not `split_once("::")`: a two-byte pattern builds a
/// `StrSearcher` (the two-way algorithm's preprocessing) per call, which
/// costs more than reading a name of this length does, and resolution asks
/// this of every name it keys.
pub(crate) fn split_qual(name: &str) -> Option<(&str, &str)> {
    let at = name.as_bytes().windows(2).position(|w| w == b"::")?;
    Some((&name[..at], &name[at + 2..]))
}

impl NameIndex {
    pub fn insert(&mut self, module: &str, name: &str, kind: NameKind, vis: Visibility) {
        self.by_name
            .entry(name.to_string())
            .or_default()
            .push(NameEntry {
                module: module.to_string(),
                origin: module.to_string(),
                kind,
                vis,
            });
    }

    pub fn entries(&self, name: &str) -> &[NameEntry] {
        self.by_name.get(name).map(|v| v.as_slice()).unwrap_or(&[])
    }
}

impl Names {
    pub(crate) fn new(module: impl Into<String>) -> Self {
        Names {
            scope: Scope::new(module),
            tables: Layered::default(),
            common: std::sync::OnceLock::new(),
            closure: ClosureCell::default(),
            registry_vis: RegistryVisCell::default(),
        }
    }

    pub(crate) fn scope(&self) -> &Scope {
        &self.scope
    }

    pub(crate) fn module(&self) -> &str {
        &self.scope.module
    }

    pub(crate) fn module_scope(&self, module: &str) -> Option<&Scope> {
        note(module);
        self.tables.find(SCOPES, module, |layer| layer.module_scopes.get(module))
    }

    /// Latest scope per module, independent of layer order and hash seeds.
    pub(crate) fn replay_scopes(&self) -> impl Iterator<Item = &Scope> {
        let mut scopes = std::collections::BTreeMap::new();
        for layer in self.tables.layers() {
            for (name, scope) in &layer.module_scopes {
                scopes.entry(name).or_insert(scope);
            }
        }
        scopes.into_values()
    }

    /// The demand index only resolves names declared inside its own graph.
    /// Include aliases as well as original entries from already loaded imports.
    pub(crate) fn external_candidates<'a>(
        &'a self,
        name: &'a str,
        scope: &Scope,
        index: &crate::demand_index::DemandIndex,
    ) -> Vec<(&'a str, &'a str, u8, u8)> {
        let mut candidates: Vec<_> = self.entries(name)
            .filter(|e| !index.by_name.contains_key(&e.origin)
                && (scope.imports_module(&e.module) || scope.paths.contains(&e.module)
                    || scope.tactics.contains(&e.module)))
            .map(|e| (e.module.as_str(), e.origin.as_str(), e.kind as u8, e.vis as u8))
            .collect();
        candidates.sort_unstable();
        candidates.dedup();
        candidates
    }

    pub(crate) fn has_module(&self, module: &str) -> bool {
        self.module_scope(module).is_some()
    }

    pub(crate) fn is_pkg_private_module(&self, module: &str) -> bool {
        self.module_scope(module).is_some_and(|s| s.pkg_private)
    }

    fn registry_visibility_for(&self, scope: &Scope) -> Rc<RegistryVisibility> {
        let mut cell = self.registry_vis.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((cached_scope, vis)) = cell.as_ref()
            && cached_scope == scope
        {
            return Rc::clone(vis);
        }
        let vis = Rc::new(RegistryVisibility::compute(self, scope));
        *cell = Some((scope.clone(), Rc::clone(&vis)));
        vis
    }

    /// Whether an instance declared in `owner` with visibility `vis` is visible
    /// in `scope` (respecting `priv`/`pkg` and `import M hiding instances;`).
    pub(crate) fn instance_visible_in(&self, scope: &Scope, owner: &str, vis: Visibility) -> bool {
        if owner == scope.module {
            return true;
        }
        if !vis_allows(vis, owner, &scope.module) {
            return false;
        }
        self.registry_visibility_for(scope).visible_instances.contains(owner)
    }

    /// Like [`Self::instance_visible_in`], also respecting per-class hiding
    /// (`import M hiding instances::<Class>;`).
    pub(crate) fn instance_visible_in_for_class(
        &self,
        scope: &Scope,
        owner: &str,
        vis: Visibility,
        class_key: &str,
    ) -> bool {
        if owner == scope.module {
            return true;
        }
        if !vis_allows(vis, owner, &scope.module) {
            return false;
        }
        let rv = self.registry_visibility_for(scope);
        if !rv.visible_instances.contains(owner) {
            return false;
        }
        for (filter, visible) in &rv.visible_instances_by_class {
            if class_filter_matches(filter, class_key) && !visible.contains(owner) {
                return false;
            }
        }
        true
    }

    /// Whether an operator designation declared in `owner` with visibility `vis`
    /// is visible in `scope` (respecting `priv`/`pkg` and `import M hiding designations;`).
    pub(crate) fn designation_visible_in(
        &self,
        scope: &Scope,
        owner: &str,
        vis: Visibility,
    ) -> bool {
        if owner == scope.module {
            return true;
        }
        if !vis_allows(vis, owner, &scope.module) {
            return false;
        }
        self.registry_visibility_for(scope).visible_designations.contains(owner)
    }

    /// Whether an `evidence theorem` declared in `owner` is visible in `scope`
    /// (respecting `import M hiding evidence;`).
    pub(crate) fn evidence_visible_in(&self, scope: &Scope, owner: &str) -> bool {
        if owner == scope.module {
            return true;
        }
        self.registry_visibility_for(scope).visible_evidence.contains(owner)
    }

    /// Is `module` this file's own, or in its import closure: imported, or
    /// imported by a module it reaches? What decides whether a declaration
    /// the file never names can still be cited on its behalf, as an evidence
    /// rule the search found is (`Elaborator::resolve_declared_kinds`).
    pub(crate) fn reaches(&self, module: &str) -> bool {
        if self.scope.module == module || self.scope.imports_module(module) {
            return true;
        }
        let mut seen: Vec<&str> = self.scope.imports.iter().map(|i| i.module.as_str()).collect();
        let mut stack = seen.clone();
        while let Some(m) = stack.pop() {
            let Some(s) = self.module_scope(m) else { continue };
            for i in &s.imports {
                if i.module == module {
                    return true;
                }
                if !seen.contains(&i.module.as_str()) {
                    seen.push(&i.module);
                    stack.push(&i.module);
                }
            }
        }
        false
    }

    /// Is `module` reached only through the current module's tactic-only
    /// imports (issues/tactic-only-imports.md): in the closure of one of
    /// them, and neither this module nor in its ordinary closure, its
    /// written paths or the prelude's. A declaration of it is in the world a
    /// `by` runs its tactic in, and in no world the module is checked in.
    pub(crate) fn tactic_only(&self, module: &str) -> bool {
        if self.scope.tactics.is_empty()
            || module == self.scope.module
            || module == PRELUDE_MODULE
            || self.scope.paths.iter().any(|p| p == module)
            || self.reaches(module)
        {
            return false;
        }
        let mut seen: Vec<&str> = self.scope.tactics.iter().map(String::as_str).collect();
        let mut stack = seen.clone();
        while let Some(m) = stack.pop() {
            if m == module {
                return true;
            }
            let Some(s) = self.module_scope(m) else { continue };
            for i in &s.imports {
                if !seen.contains(&i.module.as_str()) {
                    seen.push(&i.module);
                    stack.push(&i.module);
                }
            }
        }
        false
    }

    pub(crate) fn enter_scope(&mut self, scope: Scope) {
        // Re-entering the same module is an additive source chunk (a REPL and
        // many tests rely on this). Keep one delta for all of its chunks;
        // otherwise lookup depth would grow with declarations submitted one
        // at a time rather than with modules in the import closure.
        if scope.module != self.scope.module {
            self.seal_current();
        }
        if self.module_scope(&scope.module) != Some(&scope) {
            self.tables.current_mut()
                .module_scopes
                .insert(scope.module.clone(), scope.clone());
            self.common = std::sync::OnceLock::new();
            self.closure = ClosureCell::default();
            self.registry_vis = RegistryVisCell::default();
        }
        // Publish aliases only in the visibility index: global coordinates,
        // nominal tags, signatures and proof provenance stay at their origin.
        for import in &scope.imports {
            for name in &import.exported {
                let entries: Vec<_> = self.entries(name)
                    .filter(|e| e.module == import.module).cloned().collect();
                for mut entry in entries {
                    if self.entries(name).any(|e| e.module == scope.module
                        && e.origin == entry.origin && e.kind == entry.kind) { continue; }
                    entry.module = scope.module.clone();
                    self.tables.current_mut().index.by_name
                        .entry(name.clone()).or_default().push(entry);
                }
            }
        }
        self.scope = scope;
    }

    /// Register a module's `Scope` in `module_scopes` and publish any re-export
    /// aliases from already-committed modules, without changing `self.scope` or
    /// sealing layers (used to pre-register all members of a cyclic SCC before
    /// interleaving item elaboration across them).
    pub(crate) fn register_module_scope(&mut self, scope: Scope) {
        if self.module_scope(&scope.module) != Some(&scope) {
            self.tables
                .current_mut()
                .module_scopes
                .insert(scope.module.clone(), scope.clone());
            self.common = std::sync::OnceLock::new();
            self.closure = ClosureCell::default();
            self.registry_vis = RegistryVisCell::default();
        }
        for import in &scope.imports {
            for name in &import.exported {
                self.publish_reexport_alias(&scope.module, &import.module, name);
            }
        }
    }

    /// Switch the active elaboration scope to an already-registered SCC module
    /// without sealing the SCC's shared delta layer.
    pub(crate) fn switch_scope(&mut self, scope: Scope) {
        self.scope = scope;
    }

    /// Seal the current delta layer explicitly (e.g. before/after a cyclic SCC).
    pub(crate) fn finish_layer(&mut self) {
        self.seal_current();
    }

    /// Publish visibility aliases under `facade_mod` for `name` as exported by
    /// `from_mod`. Safe to call repeatedly (idempotent per `(facade, origin, kind)`).
    pub(crate) fn publish_reexport_alias(
        &mut self,
        facade_mod: &str,
        from_mod: &str,
        name: &str,
    ) {
        let entries: Vec<_> = self
            .entries(name)
            .filter(|e| e.module == from_mod)
            .cloned()
            .collect();
        for mut entry in entries {
            if self.entries(name).any(|e| {
                e.module == facade_mod && e.origin == entry.origin && e.kind == entry.kind
            }) {
                continue;
            }
            entry.module = facade_mod.to_string();
            self.tables
                .current_mut()
                .index
                .by_name
                .entry(name.to_string())
                .or_default()
                .push(entry);
        }
    }

    /// Freeze the current module delta and start an empty suffix layer without
    /// copying any declaration-sized table.
    pub(crate) fn semantic_snapshot(&self) -> Self {
        let mut names = self.clone();
        names.seal_current();
        names
    }

    fn seal_current(&mut self) {
        if self.tables.current().is_empty() {
            return;
        }
        self.tables.seal_current();
    }

    fn entries<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a NameEntry> + 'a {
        note(name);
        self.tables
            .candidates(NAMES, name)
            .flat_map(move |layer| layer.index.entries(name))
    }

    /// Is `name` visible in `scope` only through the import of `via` (and not
    /// declared by the module itself, nor reached by any other import)?
    pub(crate) fn seen_only_through(&self, scope: Option<&Scope>, name: &str, via: &str) -> bool {
        let scope = scope.unwrap_or(&self.scope);
        let mut seen = false;
        for e in self.entries(name) {
            if e.module == scope.module || e.module == PRELUDE_MODULE {
                return false;
            }
            if scope.imports_module(&e.module) {
                if e.module != via {
                    return false;
                }
                seen = true;
            }
        }
        seen
    }

    /// Every public name `module` makes visible bare to an importer: its own
    /// public declarations and the names it reexports, sorted. What `export
    /// import module;` reexports (docs/language/modules-design.md §3.7).
    pub(crate) fn visible_from(&self, module: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for layer in self.tables.layers() {
            for (name, entries) in &layer.index.by_name {
                if entries.iter().any(|e| e.module == module && e.vis == Visibility::Public) {
                    out.push(name.clone());
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    pub(crate) fn declares(&self, module: &str, name: &str) -> bool {
        self.entries(name).any(|e| e.module == module)
    }

    /// Split a qualified key — either canonical (`"regex/dfa::Regex::seq_same"`)
    /// or surface (`"regex::dfa::Regex::seq_same"`) — into `(canonical_module,
    /// base)` where `canonical_module` is reached by this scope and declares
    /// `base` (or `accept` returns true for `qkey(&canon, base)`).
    pub(crate) fn split_reached_key<'a>(
        &self,
        name: &'a str,
        accept: impl Fn(&str, &str) -> bool,
    ) -> Option<(String, &'a str)> {
        if let Some((module, base)) = split_qual(name)
            && self.reaches(module)
            && (self.declares(module, base) || accept(module, base))
        {
            return Some((module.to_string(), base));
        }
        let bytes = name.as_bytes();
        let mut splits = Vec::new();
        let mut i = 0;
        while i + 2 <= bytes.len() {
            if bytes[i] == b':' && bytes[i + 1] == b':' {
                splits.push(i);
                i += 2;
            } else {
                i += 1;
            }
        }
        for &at in splits.iter().rev() {
            let Some(canon) = resolve_relative_prefix(&self.scope.module, &name[..at]) else {
                continue;
            };
            let base = &name[at + 2..];
            if self.reaches(&canon) && (self.declares(&canon, base) || accept(&canon, base)) {
                return Some((canon, base));
            }
        }
        None
    }

    /// Given a written name (bare, short-qualified, or multi-segment
    /// module-qualified like `"regex::dfa::Dfa::run"`) that resolved to origin
    /// `module` (`"regex/dfa"`), return the declared base name inside `module`
    /// (`"Dfa::run"`).
    pub(crate) fn resolved_base<'a>(&self, module: &str, written: &'a str) -> &'a str {
        if !written.contains("::") || self.declares(module, written) {
            return written;
        }
        let bytes = written.as_bytes();
        let mut i = 0;
        while i + 2 <= bytes.len() {
            if bytes[i] == b':' && bytes[i + 1] == b':' {
                let rest = &written[i + 2..];
                if self.declares(module, rest) {
                    return rest;
                }
                i += 2;
            } else {
                i += 1;
            }
        }
        written.rsplit_once("::").map_or(written, |(_, b)| b)
    }

    /// Original owner of a name declared in or reexported by `module`.
    pub(crate) fn origin(&self, module: &str, name: &str) -> Option<&str> {
        note(name);
        self.tables.find(NAMES, name, |layer| layer.index.entries(name).iter()
            .find(|e| e.module == module).map(|e| e.origin.as_str()))
    }

    /// Batch the import usage pass's `origin(module, name) == Some(owner)`
    /// probes. Usually only the owner itself exposes the name, so even a
    /// long import list needs one index walk and no allocation.
    pub(crate) fn exposes_from<'a>(
        &'a self,
        name: &'a str,
        owner: &'a str,
    ) -> impl Fn(&str) -> bool + 'a {
        let mut entries = self.entries(name);
        let first = entries.next();
        let rest: Vec<_> = entries.collect();
        move |module| {
            let matches = |e: &NameEntry| e.origin == owner && e.module == module;
            if rest.is_empty() {
                return first.is_some_and(matches);
            }
            // Entries run oldest first. Confirm candidates with the ordinary
            // newest-layer lookup in case a later layer shadows a facade.
            (first.is_some_and(matches) || rest.iter().any(|e| matches(e)))
                && self.origin(module, name) == Some(owner)
        }
    }

    /// `(origin, visibility)` of `name` as declared in or reexported by `module`.
    pub(crate) fn visibility_in(&self, module: &str, name: &str) -> Option<(&str, Visibility)> {
        note(name);
        self.tables.find(NAMES, name, |layer| layer.index.entries(name).iter()
            .find(|e| e.module == module).map(|e| (e.origin.as_str(), e.vis)))
    }

    /// Replay must validate aliases against the already accepted dependency world.
    pub(crate) fn valid_exports(&self, scope: &Scope) -> bool {
        let mut exported = HashMap::new();
        for import in &scope.imports {
            for name in &import.exported {
                if import.module == scope.module { return false; }
                let Some((origin, vis)) = self.visibility_in(&import.module, name) else { return false; };
                if vis != Visibility::Public { return false; }
                if let Some(previous) = exported.insert(name, origin)
                    && previous != origin { return false; }
                if let Some(previous) = self.origin(&scope.module, name)
                    && previous != origin { return false; }
            }
        }
        true
    }

    /// Does *any* module, visible from the current scope or not, declare
    /// `name` with one of `kinds`? The scope-free question a route asks before
    /// paying for evidence it could only use if some such declaration exists.
    pub(crate) fn declares_any_as(&self, name: &str, kinds: &[NameKind]) -> bool {
        self.entries(name).any(|e| kinds.contains(&e.kind))
    }

    pub(crate) fn declares_as(&self, module: &str, name: &str, kinds: &[NameKind]) -> bool {
        self.entries(name)
            .any(|e| e.module == module && kinds.contains(&e.kind))
    }

    /// Declared *by* `module`, not merely visible through it: a reexported
    /// alias is not the module's own declaration, so a facade that also
    /// declares the name gets the listed-collision diagnostic, not "duplicate".
    pub(crate) fn declares_own(&self, module: &str, name: &str, kinds: &[NameKind]) -> bool {
        self.entries(name)
            .any(|e| e.module == module && e.origin == module && kinds.contains(&e.kind))
    }

    pub(crate) fn visible_entries_are(
        &self,
        scope: Option<&Scope>,
        name: &str,
        kinds: &[NameKind],
    ) -> bool {
        let scope = scope.unwrap_or(&self.scope);
        self.entries(name).all(|e| {
            let visible = e.module == scope.module
                || scope.imports_module(&e.module)
                || e.module == PRELUDE_MODULE;
            !visible || kinds.contains(&e.kind)
        })
    }

    pub(crate) fn insert_current(&mut self, name: &str, kind: NameKind, vis: Visibility) {
        let current = self.tables.current_mut();
        current.index.insert(&self.scope.module, name, kind, vis);
        // A record declared in a type's namespace, `record Target::Held(…)`,
        // is reached through a receiver as a `fn Target::m` is
        // (issues/record-in-type-namespace.md). Read off the name, so a module
        // image replaying this event restores it with no field of its own.
        if kind == NameKind::Inductive
            && let Some((_, base)) = split_qual(name)
        {
            current.member_bases.insert(base.to_string());
        }
    }

    pub(crate) fn resolve_kinds(
        &self,
        scope: Option<&Scope>,
        name: &str,
        kinds: &[NameKind],
        is_ctor_of: impl Fn(&str, &str, &str) -> bool,
    ) -> NameRes {
        let scope = scope.unwrap_or(&self.scope);
        resolve_kinds(self, scope, name, kinds, is_ctor_of)
    }

    /// An exact spelling can use the existing index. Avoid scanning
    /// every name in the import closure once per generator.
    pub(crate) fn observe_spelling(&self, name: &str) -> Vec<(String, String, u8)> {
        let mut entries: Vec<_> = self.tables.candidates(NAMES, name)
            .flat_map(|layer| layer.index.entries(name))
            .map(NameEntry::observation)
            .collect();
        entries.sort();
        entries.dedup();
        entries
    }

    /// Every name `wanted` accepts, with its entries as `(module, origin,
    /// kind)`, sorted and deduplicated: what a lookup of that name could see
    /// (`NameWorld::observations`).
    pub(crate) fn observe(
        &self,
        wanted: &dyn Fn(&str) -> bool,
    ) -> std::collections::BTreeMap<String, Vec<(String, String, u8)>> {
        let mut out: std::collections::BTreeMap<String, Vec<(String, String, u8)>> = Default::default();
        for layer in self.tables.layers() {
            for (name, entries) in &layer.index.by_name {
                if !wanted(name) {
                    continue;
                }
                let seen = out.entry(name.clone()).or_default();
                seen.extend(entries.iter().map(NameEntry::observation));
            }
        }
        for entries in out.values_mut() {
            entries.sort();
            entries.dedup();
        }
        out
    }

    pub(crate) fn global(&self, key: &str) -> Option<&GlobalInfo> {
        note(key);
        self.tables.find(GLOBALS, key, |layer| layer.globals.get(key))
    }

    /// Look up a global by qualified key without recording a name-lookup
    /// observation (for untrusted evaluator acceleration tables such as
    /// `csimp` that do not affect elaboration semantics).
    pub(crate) fn global_unnoted(&self, key: &str) -> Option<&GlobalInfo> {
        self.tables.find(GLOBALS, key, |layer| layer.globals.get(key))
    }

    pub(crate) fn global_name_at(&self, abs: u32) -> Option<&str> {
        self.tables.find(BY_ABS, &abs, |layer| layer.by_abs.get(&abs).map(String::as_str))
    }

    pub(crate) fn params_at(&self, abs: u32) -> Option<Rc<Vec<ParamMeta>>> {
        let key = self.global_name_at(abs)?;
        Some(Rc::clone(&self.global(key)?.params))
    }

    /// Whether some type's member `name` leaves a parameter to a search that
    /// reads its context (`inside: … := bv_omega`): what the `decreases`
    /// lowering asks before it elaborates a method call to learn its found
    /// proofs (`measure::lift_found`).
    pub(crate) fn has_searched_member_base(&self, name: &str) -> bool {
        self.has_member_base(&searched_member_base(name))
    }

    pub(crate) fn has_member_base(&self, name: &str) -> bool {
        note(name);
        self.tables
            .find(MEMBER_BASES, name, |layer| layer.member_bases.contains(name).then_some(()))
            .is_some()
    }

    /// The qualified name of the global at `abs` when it is a `spec fn`
    /// (docs/language/spec-functions-design.md): what a compiler reaching
    /// it computationally refuses, with [`spec_refusal`]'s message.
    pub(crate) fn spec_at(&self, abs: u32) -> Option<&str> {
        let qname = self.global_name_at(abs)?;
        let decl = match split_qual(qname) {
            Some((m, base)) => self.surface_decl_in(m, base),
            None => self.surface_decl(qname),
        }?;
        decl.is_spec.then_some(qname)
    }

    pub(crate) fn surface_decl(&self, name: &str) -> Option<&Decl> {
        note(name);
        self.tables
            .find(SURFACE, name, |layer| layer.surface_decls.get(name))
            .map(|d| d.get())
    }

    pub(crate) fn surface_lazy(&self, name: &str) -> Option<&LazyDecl> {
        note(name);
        self.tables
            .find(SURFACE, name, |layer| layer.surface_decls.get(name))
            .map(Rc::as_ref)
    }

    /// The surface declaration of the global `module`'s `name`, read off the
    /// layer that registered it (so a same-named declaration of another
    /// module is never consulted).
    pub(crate) fn surface_decl_in(&self, module: &str, name: &str) -> Option<&Decl> {
        self.registering_layer(module, name)
            .and_then(|layer| layer.surface_decls.get(name))
            .map(|d| d.get())
    }

    pub(crate) fn surface_lazy_in(&self, module: &str, name: &str) -> Option<&LazyDecl> {
        self.registering_layer(module, name)
            .and_then(|layer| layer.surface_decls.get(name))
            .map(Rc::as_ref)
    }

    /// The layer that registered the global `module`'s `name`.
    fn registering_layer(&self, module: &str, name: &str) -> Option<&NameLayer> {
        let key = qkey(module, name);
        self.tables.find(GLOBALS, key.as_str(), |layer| layer.globals.contains_key(&key).then_some(layer))
    }

    /// Is the global `module`'s `name` a `def` used as a value: a
    /// [`Decl::value`] whose parameters, if any, are all implicit
    /// (docs/metaprogramming/value-definitions-design.md §2.3)? Read off the layer that
    /// registered it, so a same-named declaration of another module is never
    /// consulted.
    pub(crate) fn is_value(&self, module: &str, name: &str) -> bool {
        self.registering_layer(module, name)
            .and_then(|layer| layer.surface_decls.get(name))
            .is_some_and(|d| d.is_value_def())
    }

    pub(crate) fn commit_global(&mut self, abs: u32, reg: GlobalRegistration) {
        let GlobalRegistration {
            name,
            key,
            params,
            member_base,
            surface,
            vis,
        } = reg;
        debug_assert!(self.global(&key).is_none());
        debug_assert!(self.global_name_at(abs).is_none());
        let current = self.tables.current_mut();
        current
            .index
            .insert(&self.scope.module, &name, NameKind::Global, vis);
        current.by_abs.insert(abs, key.clone());
        if let Some(base) = &member_base
            && params.iter().any(|p| p.searches_context())
        {
            current.member_bases.insert(searched_member_base(base));
        }
        current.globals.insert(key, GlobalInfo { abs, params });
        if let Some(base) = member_base {
            current.member_bases.insert(base);
        }
        current.surface_decls.insert(name, surface);
    }
}

/// The prelude's module name. Implicitly imported by every module and by
/// nothing else special: it is an ordinary module that happens to be
/// elaborated first (docs/language/modules-design.md §3.2).
pub(crate) const PRELUDE_MODULE: &str = "prelude";
/// The library's common prelude (`lib/std/common.hthr`): a facade that every
/// module later than it in a run's order imports implicitly, by name only
/// (its `export` lists). The modules it exports from come before it, so they
/// never see it (issues/std-prelude-facade.md).
pub(crate) const COMMON_MODULE: &str = "common";

/// The module name a bare `check_source`/`elab_source` call elaborates into —
/// the degenerate one-module program every test and every pre-modules caller
/// was already writing.
pub(crate) const DEFAULT_MODULE: &str = "main";

/// Resolve one written name against one scope, by the §4 regime, with the
/// candidate set optionally restricted by declaration kind.
///
/// Every kind — the unfiltered candidate set.
pub(crate) const ANY_KIND: &[NameKind] = &[];

/// `is_ctor_of` answers "does the inductive `t` (already resolved) have a
/// constructor `c`?", which is what makes `Option::None` a *type*-qualified
/// constructor rather than a module path. It is a callback because the
/// inductive table lives on the elaborator and this function must stay
/// testable on its own.
///
/// `kinds` restricts the candidate set; [`ANY_KIND`] is the unfiltered
/// regime every caller but one uses.
///
/// The one caller is *type position* (`kinds = [Inductive]`), and the licence
/// is impossibility rather than preference: a constructor is not a type, so a
/// `TyKind::Named` that resolved to one could never have elaborated. Dropping
/// it from the candidate set is therefore a **shrink** and not a
/// reinterpretation — the invariant `docs/language/modules-design.md` §8 states for the
/// expected-type route, applied to the syntactic position instead of the
/// checked type.
///
/// Expression position deliberately does **not** get this treatment, and the
/// asymmetry is the whole point: there a type name and a constructor are
/// *both* legal readings, so shrinking would be choosing.
fn resolve_kinds(
    names: &Names,
    scope: &Scope,
    name: &str,
    kinds: &[NameKind],
    is_ctor_of: impl Fn(&str, &str, &str) -> bool,
) -> NameRes {
    let Some((qual, base)) = split_qual(name) else {
        return resolve_bare_kinds(names, scope, name, kinds);
    };
    let is_visible = |m: &str| {
        !(names.is_pkg_private_module(m) && package_of(m) != package_of(&scope.module))
            && (m == scope.module
                || scope.imports_module(m)
                || m == PRELUDE_MODULE
                || common_reaches(names, scope, m)
                || closure_reaches(names, scope, m))
    };
    let mut saw_visible_module = false;
    let mut restricted: Option<String> = None;

    // 1a. Multi-segment full module paths (`regex::dfa::Dfa::run`,
    // `c0::k0_5::conv::step`): test prefixes from longest to shortest so
    // nested submodules win over an outer facade and the remaining suffix
    // keeps `Type::member` intact (docs/language/module-paths-design.md §4.2).
    if base.contains("::") {
        let bytes = name.as_bytes();
        let mut splits: Vec<usize> = Vec::new();
        let mut i = 0;
        while i + 2 <= bytes.len() {
            if bytes[i] == b':' && bytes[i + 1] == b':' {
                splits.push(i);
                i += 2;
            } else {
                i += 1;
            }
        }
        // Skip index 0 (the single-segment split handled below).
        for &at in splits[1..].iter().rev() {
            let prefix = &name[..at];
            let rest = &name[at + 2..];
            let Some(canon) = resolve_relative_prefix(&scope.module, prefix) else {
                continue;
            };
            if is_visible(&canon) {
                saw_visible_module = true;
                if let Some((origin, vis)) = names.visibility_in(&canon, rest) {
                    if !vis_allows(vis, origin, &scope.module) {
                        return NameRes::Restricted(inaccessible_msg(name, origin, vis, &scope.module));
                    }
                    return NameRes::Found(origin.to_string());
                }
            } else if names.is_pkg_private_module(&canon)
                && package_of(&canon) != package_of(&scope.module)
            {
                restricted.get_or_insert_with(|| pkg_module_msg(&canon, &scope.module));
            }
        }
    }

    // 1b. Single-segment module path (`nat::add`, `self::x`, `super::x`,
    // internal canonical `regex/dfa::Dfa::run`) or direct-import short
    // qualifier (leaf segment `dfa::Dfa::run`, or explicit `as` alias
    // `rdfa::Dfa::run`).
    let rel_qual = (qual == "self" || qual == "super")
        .then(|| resolve_relative_prefix(&scope.module, qual))
        .flatten();
    let qual_target: &str = rel_qual.as_deref().unwrap_or(qual);
    let mut short_mods: Vec<&str> = Vec::new();
    let exact_visible = is_visible(qual_target);
    if exact_visible {
        short_mods.push(qual_target);
    } else if names.is_pkg_private_module(qual_target)
        && package_of(qual_target) != package_of(&scope.module)
    {
        restricted.get_or_insert_with(|| pkg_module_msg(qual_target, &scope.module));
    }
    for imp in &scope.imports {
        if imp.short_qualifier() == qual && !short_mods.contains(&imp.module.as_str()) {
            short_mods.push(&imp.module);
        }
    }
    if module_leaf(&scope.module) == qual && !short_mods.contains(&scope.module.as_str()) {
        short_mods.push(&scope.module);
    }
    // If an explicit `import pkg::sub as alias;` chose `alias` and `qual` is
    // `sub`, `imp.short_qualifier()` is `alias` so `pkg/sub` was not added
    // above. Conversely, if two direct imports share the short qualifier
    // `qual` (e.g. `import a::sound; import b::sound;`), `short_mods` holds
    // both and `sound::x` is ambiguous at use rather than silently shadowed.
    if short_mods.len() == 1 {
        let m = short_mods[0];
        saw_visible_module = true;
        if let Some((origin, vis)) = names.visibility_in(m, base) {
            if !vis_allows(vis, origin, &scope.module) {
                restricted.get_or_insert_with(|| inaccessible_msg(name, origin, vis, &scope.module));
            } else {
                // ... unless a visible module also declares the whole string as a
                // member — `f::pos` of a function `f` named like the module `f`
                // (issues/function-owned-members.md). A function shares a module's
                // lower-case spelling, so the module path winning here would let the
                // module growing a `pos` silently reinterpret a member reference. Two
                // readings are an ambiguity, as everywhere else; the member's own
                // module comes first so the advice's `m::f::pos` reaches it.
                if let NameRes::Found(mm) = resolve_bare_kinds(names, scope, name, kinds) {
                    return NameRes::Ambiguous(vec![mm, m.to_string()]);
                }
                return NameRes::Found(origin.to_string());
            }
        }
    } else if short_mods.len() > 1 {
        saw_visible_module = true;
        // Deduplicate by resolved origin when every candidate names the exact
        // same declaration; otherwise report the short-qualifier ambiguity
        // naming all candidate modules (preserving the growth invariant: a
        // module gaining a name later cannot turn a hit into another hit).
        let mut distinct_origins: Vec<&str> = Vec::new();
        for &m in &short_mods {
            if let Some((origin, vis)) = names.visibility_in(m, base) {
                if !vis_allows(vis, origin, &scope.module) {
                    restricted.get_or_insert_with(|| inaccessible_msg(name, origin, vis, &scope.module));
                    continue;
                }
                if !distinct_origins.contains(&origin) {
                    distinct_origins.push(origin);
                }
            }
        }
        if !distinct_origins.is_empty() {
            return NameRes::Ambiguous(short_mods.into_iter().map(str::to_string).collect());
        }
    }
    // `Option::None` — a constructor qualified by its *type*. The type name is
    // itself resolved by the same regime, so `Option` may come from an import.
    // Reused by the facade and closure-member checks below.
    let qual_origin = match resolve_bare(names, scope, qual) {
        NameRes::Found(m) => Some(m),
        _ => None,
    };
    if let Some(ref m) = qual_origin
        && is_ctor_of(m, qual, base)
    {
        return NameRes::Found(qual_origin.unwrap());
    }
    // `List::nth` — a *member* of a type's namespace
    // (issues/type-owned-members-receiver-slice.md). The whole written string
    // is the declared name, so the §4 regime applies to it unchanged: locals
    // beat unlisted imports, and two visible modules attaching the same member
    // to the same type are ambiguous at use with both origins named. Tried
    // after the module-path and constructor readings, so nothing that resolved
    // before can be reinterpreted by one.
    match resolve_bare_kinds(names, scope, name, kinds) {
        NameRes::Found(m) => return NameRes::Found(m),
        NameRes::Ambiguous(origins) => return NameRes::Ambiguous(origins),
        NameRes::Restricted(msg) => {
            restricted.get_or_insert(msg);
        }
        NameRes::NotFound | NameRes::NoSuchQualifier(_) => {}
    }
    // `List::map` where `List` is visible only through a facade's export
    // (`common`'s `export list::{List}`): exporting a type exports the
    // members its own module declares on it, as it exports its constructors
    // (issues/std-prelude-facade.md). Read here, at the lookup, and not
    // materialized at the export, so a member added later is reached without
    // the facade being elaborated again, and the lookup records the member's
    // name as every other lookup does.
    if let Some(ref origin) = qual_origin
        && names.entries(qual).any(|e| e.origin == *origin && e.module != *origin && scope.imports_module(&e.module))
    {
        for e in names.entries(name) {
            if e.module == *origin && e.origin == *origin && (kinds.is_empty() || kinds.contains(&e.kind)) {
                if vis_allows(e.vis, &e.origin, &scope.module) {
                    return NameRes::Found(origin.clone());
                }
                restricted.get_or_insert_with(|| inaccessible_msg(name, &e.origin, e.vis, &scope.module));
            }
        }
    }
    // `List::byte_within` where `List` is visible and the member is declared
    // in a module only the closure reaches (`rt`, imported by `runtime`): a
    // type's members follow the import closure, as qualified names do
    // (docs/language/modules-design.md §3.7). Asked only when no directly
    // visible declaration answered, so nothing that resolved before changes;
    // two closure modules attaching the same member are ambiguous.
    if CLOSURE_MEMBERS.with(|c| c.get()) && qual_origin.is_some() {
        let mut first: Option<(&str, &str)> = None;
        let mut extra: Vec<(&str, &str)> = Vec::new();
        for e in names.entries(name) {
            if (kinds.is_empty() || kinds.contains(&e.kind))
                && e.module == e.origin
                && first.is_none_or(|(o, _)| o != e.origin)
                && !extra.iter().any(|(o, _)| *o == e.origin)
                && closure_reaches(names, scope, &e.module)
            {
                if !vis_allows(e.vis, &e.origin, &scope.module) {
                    restricted.get_or_insert_with(|| inaccessible_msg(name, &e.origin, e.vis, &scope.module));
                    continue;
                }
                let pair = (e.origin.as_str(), e.module.as_str());
                if first.is_none() {
                    first = Some(pair);
                } else {
                    extra.push(pair);
                }
            }
        }
        match first {
            None => {}
            Some((origin, _)) if extra.is_empty() => return NameRes::Found(origin.to_string()),
            Some((_, m)) => {
                let mut out = Vec::with_capacity(1 + extra.len());
                out.push(m.to_string());
                out.extend(extra.into_iter().map(|(_, m)| m.to_string()));
                return NameRes::Ambiguous(out);
            }
        }
    }
    if let Some(msg) = restricted {
        return NameRes::Restricted(msg);
    }
    if saw_visible_module {
        return NameRes::NotFound;
    }
    NameRes::NoSuchQualifier(qual.to_string())
}

thread_local! {
    /// Whether [`resolve_kinds`] reads a type's members through the import
    /// closure (§3.7); off inside [`without_closure_members`].
    static CLOSURE_MEMBERS: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// `body` with a type's members read only from the modules visible
/// directly: how a caller asks whether a member it found came only through
/// the closure.
pub(crate) fn without_closure_members<T>(body: impl FnOnce() -> T) -> T {
    let before = CLOSURE_MEMBERS.with(|c| c.replace(false));
    let out = body();
    CLOSURE_MEMBERS.with(|c| c.set(before));
    out
}

/// Is `module` in the common prelude's closure, in a scope that imports the
/// prelude? Such a module is visible **qualified only** there: `list::x`
/// resolves, a bare `x` does not unless the prelude exports it. That is what
/// the elaborator's own spellings need — an instance's global
/// (`list::List::CollectionLiteral`), a designated operation
/// (`bool::Bool::and`) — and it keeps the core's lemma names out of the bare
/// namespace (issues/std-prelude-facade.md,
/// issues/feature-implicit-module-dependencies.md). Read off the prelude's
/// own scope, so nothing about it is stored in the importer's.
///
/// Asked of every qualified name whose qualifier is not a module the scope
/// imports, which is every `Type::member`, and for those the answer is no
/// only after the whole closure has been walked. So the walk is done once
/// ([`CommonClosure`]) and an asking reads it: whether `module` was met, and
/// how far the walk had got, which is how many of its modules the asking
/// notes ([`note`], the early cutoff's account).
fn common_reaches(names: &Names, scope: &Scope, module: &str) -> bool {
    if scope.module == COMMON_MODULE || !scope.imports_module(COMMON_MODULE) {
        return false;
    }
    let closure = names.common.get_or_init(|| Rc::new(CommonClosure::walk(names)));
    #[cfg(debug_assertions)]
    if crate::readback::sampled() {
        let (found, popped) = common_walk_per_asking(names, module);
        let kept = closure.met_after.get(module).copied();
        assert!(
            found == kept.is_some() && popped.iter().eq(closure.popped.iter().take(kept.unwrap_or(usize::MAX))),
            "the kept walk of the prelude's closure is not the walk for `{module}`"
        );
    }
    match closure.met_after.get(module) {
        Some(&popped) => {
            closure.note_walk(popped);
            true
        }
        None => {
            closure.note_walk(closure.popped.len());
            false
        }
    }
}

/// Is `module` in this scope's import closure? Such a module is visible
/// **qualified only**, as [`common_reaches`] makes the prelude's closure:
/// `bitvec_div::BitVec::udiv` resolves wherever `bitvec_div` is imported by
/// something this module imports, and a bare `udiv` does not. That is what a
/// designation reached through the closure emits, what a tactic spells its
/// lemmas with (`bitvec_omega::add_form`), and what a generator looks up; a
/// writer may spell it too. The walk is kept for the current scope and noted
/// as the prelude's is, so the early cutoff sees the modules it read.
fn closure_reaches(names: &Names, scope: &Scope, module: &str) -> bool {
    // Most qualifiers that get here are types (`List::map`): a name no
    // loaded module has is answered without a walk.
    if names.tables.find(SCOPES, module, |layer| layer.module_scopes.get(module)).is_none() {
        return false;
    }
    // Kept for the scope it was walked from: a scope entered without its
    // tables changing (a session's next module over the same world) keeps
    // the cell, so the key is checked, not assumed.
    let closure = {
        let mut kept = names.closure.0.lock().unwrap_or_else(|e| e.into_inner());
        match &*kept {
            Some((at, closure)) if at == scope => closure.clone(),
            _ => {
                let closure = Rc::new(CommonClosure::walk_from(names, &scope.module, Some(scope)));
                *kept = Some((scope.clone(), closure.clone()));
                closure
            }
        }
    };
    match closure.met_after.get(module) {
        Some(&popped) => {
            closure.note_walk(popped);
            true
        }
        None => {
            closure.note_walk(closure.popped.len());
            false
        }
    }
}

/// [`common_reaches`]' walk as it was done per asking, for the debug check
/// and the tests: the answer, and the modules it popped, each of which it
/// noted.
#[cfg(any(debug_assertions, test))]
fn common_walk_per_asking<'a>(names: &'a Names, module: &str) -> (bool, Vec<&'a str>) {
    let mut popped: Vec<&str> = Vec::new();
    let mut seen: Vec<&str> = vec![COMMON_MODULE];
    let mut stack: Vec<&str> = vec![COMMON_MODULE];
    while let Some(m) = stack.pop() {
        popped.push(m);
        let Some(s) = names.tables.find(SCOPES, m, |layer| layer.module_scopes.get(m)) else { continue };
        for i in &s.imports {
            if i.module == module {
                return (true, popped);
            }
            if !seen.contains(&i.module.as_str()) {
                seen.push(&i.module);
                stack.push(&i.module);
            }
        }
    }
    (false, popped)
}

fn resolve_bare(names: &Names, scope: &Scope, name: &str) -> NameRes {
    resolve_bare_kinds(names, scope, name, ANY_KIND)
}

fn resolve_bare_kinds(names: &Names, scope: &Scope, name: &str, kinds: &[NameKind]) -> NameRes {
    // One pass over `names.entries(name)` (issues/name-resolution-reads-entries-four-times.md),
    // keeping listed, local, and unlisted-visible candidates without heap
    // allocation on the non-ambiguous fast path.
    let mut listed_first: Option<(&str, &str)> = None;
    let mut listed_extra: Vec<(&str, &str)> = Vec::new();
    let mut local_origin: Option<&str> = None;
    let mut hit_first: Option<(&str, &str)> = None;
    let mut hit_extra: Vec<(&str, &str)> = Vec::new();
    let mut first_restricted: Option<(&str, Visibility)> = None;

    for e in names.entries(name) {
        if !kinds.is_empty() && !kinds.contains(&e.kind) {
            continue;
        }
        let mut imported = false;
        let mut is_listed = false;
        for i in &scope.imports {
            if i.module == e.module {
                imported = true;
                if i.listed.iter().any(|n| n == name) {
                    is_listed = true;
                    break;
                }
            }
        }
        if !vis_allows(e.vis, &e.origin, &scope.module) {
            if imported {
                first_restricted.get_or_insert((e.origin.as_str(), e.vis));
            }
            continue;
        }
        if is_listed {
            let pair = (e.origin.as_str(), e.module.as_str());
            match listed_first {
                None => listed_first = Some(pair),
                Some(first) => {
                    if first.0 != pair.0 && !listed_extra.iter().any(|(o, _)| *o == pair.0) {
                        listed_extra.push(pair);
                    }
                }
            }
            continue;
        }
        if listed_first.is_some() {
            continue;
        }
        if e.module == scope.module {
            local_origin.get_or_insert(e.origin.as_str());
            continue;
        }
        if local_origin.is_some() {
            continue;
        }
        if imported || e.module == PRELUDE_MODULE {
            let pair = (e.origin.as_str(), e.module.as_str());
            match hit_first {
                None => hit_first = Some(pair),
                Some(first) => {
                    if first.0 != pair.0 && !hit_extra.iter().any(|(o, _)| *o == pair.0) {
                        hit_extra.push(pair);
                    }
                }
            }
        }
    }

    if let Some(first) = listed_first {
        if listed_extra.is_empty() {
            return NameRes::Found(first.0.to_string());
        }
        listed_extra.push(first);
        listed_extra.sort_by(|a, b| a.0.cmp(&b.0));
        return NameRes::Ambiguous(listed_extra.into_iter().map(|(_, m)| m.to_string()).collect());
    }
    if let Some(origin) = local_origin {
        return NameRes::Found(origin.to_string());
    }
    match hit_first {
        None => match first_restricted {
            Some((origin, vis)) => NameRes::Restricted(inaccessible_msg(name, origin, vis, &scope.module)),
            None => NameRes::NotFound,
        },
        Some(first) if hit_extra.is_empty() => NameRes::Found(first.0.to_string()),
        Some(first) => {
            let mut out = Vec::with_capacity(1 + hit_extra.len());
            out.push(first.1.to_string());
            out.extend(hit_extra.into_iter().map(|(_, m)| m.to_string()));
            NameRes::Ambiguous(out)
        }
    }
}

/// The ambiguity message: both origins named, and the fix spelled out.
pub(crate) fn ambiguity_msg(name: &str, origins: &[String]) -> String {
    let list = origins
        .iter()
        .map(|m| format!("`{}`", surface_module_name(m)))
        .collect::<Vec<_>>()
        .join(" and ");
    let first = origins
        .first()
        .map(|m| surface_module_name(m))
        .unwrap_or_else(|| "m".to_string());
    if let Some((qual, rest)) = split_qual(name)
        && origins.iter().any(|m| m.contains('/') && module_leaf(m) == qual)
    {
        format!(
            "`{name}` is ambiguous: qualifier `{qual}` matches {list} — qualify with the full \
             module path (`{first}::{rest}`) or bind an `as` alias (`import {first} as …;`)"
        )
    } else {
        format!(
            "`{name}` is ambiguous: it is declared in {list} — qualify it (`{first}::{name}`) \
             or list it in the import (`import {first}::{{{name}}};`)"
        )
    }
}

/// Where a name resolution went wrong, as a sentence. Used by every site that
/// only wanted an `Option` and has to report the miss: an ambiguous name must
/// not be reported as an unknown one.
pub(crate) fn miss_msg(res: &NameRes, name: &str, fallback: String) -> Option<String> {
    match res {
        NameRes::Ambiguous(origins) => Some(ambiguity_msg(name, origins)),
        NameRes::NoSuchQualifier(q) => Some(format!(
            "`{name}` is qualified by `{q}`, which is neither an imported module nor a \
             type or function in scope here with a member by that name{}",
            // The one name the parser writes on the reader's behalf: `∑` and
            // `∏` desugar to it, so say where it comes from.
            if name == "MonoidRel::range" {
                ". A `∑`/`∏` big operator is a call to `MonoidRel::range`: write \
                 `import big_operator;`"
            } else {
                ""
            }
        )),
        NameRes::Restricted(msg) => Some(msg.clone()),
        NameRes::NotFound => Some(fallback),
        NameRes::Found(_) => None,
    }
}

#[cfg(test)]
mod layered_tests {
    use super::*;

    /// `split_qual` is `split_once("::")`, written as a scan: the first `::`
    /// splits, whatever is around it.
    #[test]
    fn a_name_splits_at_its_first_double_colon() {
        for name in [
            "", ":", "::", ":::", "a", "a:", "a:b", "a::b", "a::b::c", "::a", "a::", "a:::b",
            "int::Le::Decide", "naïve::é", "é::naïve::x", "x#1::y", "a: :b",
        ] {
            assert_eq!(split_qual(name), name.split_once("::"), "{name:?}");
        }
    }

    /// `last_segment` is `rsplit("::").next()`, written as a scan: what
    /// follows the last `::`.
    #[test]
    fn a_names_last_segment_follows_its_last_double_colon() {
        for name in [
            "", ":", "::", ":::", "::::", "a", "a:", "a:b", "a::b", "a::b::c", "::a", "a::", "a:::b",
            "int::Le::Decide", "naïve::é", "é::naïve::x", "x#1::y", "a: :b", "a::b:", "a::b:c",
        ] {
            assert_eq!(Some(last_segment(name)), name.rsplit("::").next(), "{name:?}");
        }
    }

    /// The record is what was looked up, by last segment, each once and in
    /// order, whatever order the lookups came in.
    #[test]
    fn the_lookup_record_is_the_sorted_last_segments() {
        record_name_lookups();
        for name in ["list::List::map", "zeta", "nat::Nat", "map", "alpha::zeta", "Nat", "b::"] {
            note(name);
        }
        let noted: Vec<String> = take_name_lookups().expect("recording").into_iter().collect();
        assert_eq!(noted, ["", "Nat", "map", "zeta"]);
        note("unrecorded");
        assert_eq!(take_name_lookups(), None, "nothing records after the record is taken");
    }

    #[test]
    fn batched_import_probes_agree_with_individual_origins_across_layers() {
        let mut names = Names::new("a");
        names.insert_current("unique", NameKind::Global, Visibility::Public);
        names.insert_current("shared", NameKind::Global, Visibility::Public);
        names.publish_reexport_alias("facade", "a", "shared");
        names.enter_scope(Scope::new("b"));
        names.insert_current("shared", NameKind::Global, Visibility::Public);
        names.publish_reexport_alias("facade", "b", "shared");
        names.publish_reexport_alias("other", "a", "shared");

        for world in [&names, &names.semantic_snapshot()] {
            for name in ["unique", "shared", "missing"] {
                for owner in ["a", "b", "facade"] {
                    let exposes = world.exposes_from(name, owner);
                    for module in ["a", "b", "facade", "other", "unrelated"] {
                        assert_eq!(exposes(module), world.origin(module, name) == Some(owner),
                            "{module}::{name} from {owner}");
                    }
                }
            }
        }
    }

    fn scope(module: &str, imports: &[&str]) -> Scope {
        Scope {
            module: module.to_string(),
            imports: imports
                .iter()
                .map(|m| ImportSpec {
                    module: m.to_string(),
                    alias: None,
                    listed: Vec::new(),
                    exported: Vec::new(),
                    hide_instances: false,
                    hide_instance_classes: Vec::new(),
                    hide_designations: false,
                    hide_evidence: false,
                })
                .collect(),
            paths: Vec::new(),
            tactics: Vec::new(),
            pkg_private: false,
        }
    }

    /// The prelude's closure is walked once and read at each asking: the
    /// answer and the names noted are the per-asking walk's, for a module in
    /// the closure, one outside it, one never entered and the root; a record
    /// started later is told again; and entering a scope makes a new walk.
    #[test]
    fn the_preludes_closure_is_walked_once_and_reads_as_the_walk() {
        let mut names = Names::new(DEFAULT_MODULE);
        // A diamond with a cycle back to the top, a module imported and never
        // entered, and one the prelude does not reach.
        names.enter_scope(scope("d", &["b", "ghost"]));
        names.enter_scope(scope("b", &["d"]));
        names.enter_scope(scope("c", &["d", "b"]));
        names.enter_scope(scope("apart", &["d"]));
        names.enter_scope(scope(COMMON_MODULE, &["b", "c"]));
        let user = scope("user", &[COMMON_MODULE]);
        names.enter_scope(user.clone());

        let asked = ["b", "c", "d", "ghost", "apart", "user", COMMON_MODULE, "Nat"];
        let noted = |names: &Names, module: &str| {
            record_name_lookups();
            let found = common_reaches(names, &user, module);
            (found, take_name_lookups().expect("recording"))
        };
        for module in asked {
            let (found, popped) = common_walk_per_asking(&names, module);
            let (kept, record) = noted(&names, module);
            assert_eq!(kept, found, "{module}");
            assert_eq!(record, popped.iter().map(|m| m.to_string()).collect(), "{module}");
            // The same record, asked twice, and then for the whole walk.
            record_name_lookups();
            assert_eq!(common_reaches(&names, &user, module), found);
            assert_eq!(common_reaches(&names, &user, module), found);
            assert!(!common_reaches(&names, &user, "Nat"));
            let whole = common_walk_per_asking(&names, "Nat").1;
            assert_eq!(take_name_lookups().expect("recording"), whole.iter().map(|m| m.to_string()).collect());
        }
        assert!(common_reaches(&names, &user, "d") && !common_reaches(&names, &user, "apart"));
        assert!(!common_reaches(&names, &scope("other", &[]), "d"), "a scope that does not import the prelude");

        // A snapshot keeps the walk of its own tables; the registry that
        // enters a scope walks again.
        let before = names.clone();
        names.enter_scope(scope("d", &["b", "ghost", "apart"]));
        names.enter_scope(user.clone());
        assert!(common_reaches(&names, &user, "apart"));
        assert!(!common_reaches(&before, &user, "apart"));
        assert_eq!(noted(&names, "apart").1, common_walk_per_asking(&names, "apart").1.iter().map(|m| m.to_string()).collect());
    }

    #[test]
    fn semantic_snapshot_seals_modules_and_suffix_mutates_only_an_empty_delta() {
        let mut names = Names::new(DEFAULT_MODULE);
        for i in 0..64 {
            let module = format!("m{i}");
            names.enter_scope(Scope::new(&module));
            names.insert_current("shared", NameKind::Global, Visibility::Public);
            names.insert_current(&format!("only_{i}"), NameKind::Global, Visibility::Public);
        }

        let image = names.semantic_snapshot();
        assert_eq!(image.tables.sealed_len(), 64);
        assert_eq!(image.tables.run_count(), 1);
        assert!(image.tables.current().is_empty());
        for i in 0..64 {
            assert!(image.declares(&format!("m{i}"), "shared"));
            assert!(image.declares(&format!("m{i}"), &format!("only_{i}")));
        }

        let mut suffix = image.clone();
        suffix.enter_scope(Scope::new("m63"));
        assert!(image.tables.shares_sealed_with(&suffix.tables));
        suffix.insert_current("suffix", NameKind::Global, Visibility::Public);
        assert!(image.tables.shares_sealed_with(&suffix.tables));
        assert!(image.tables.current().is_empty());
        assert_eq!(suffix.tables.current().index.entries("suffix").len(), 1);
        assert!(!image.declares(image.module(), "suffix"));
        assert!(suffix.declares(suffix.module(), "suffix"));
    }
}

/// The entry of the member-base set that says a member of this base name has
/// a parameter defaulted to a context-reading search. `#` is in no source
/// name, so it is no member's own base.
fn searched_member_base(base: &str) -> String {
    format!("{base}#searched")
}

/// Why compiled code may not compute with the `spec fn` `qname`
/// (docs/language/spec-functions-design.md §3): one wording for every
/// compiler that refuses it.
pub(crate) fn spec_refusal(qname: &str) -> String {
    format!(
        "`{qname}` is a `spec fn`: it exists for types, theorems and proof arguments, and \
         compiled code may not compute with it. Use it only in an erased position (a type, \
         a proof, a `∥…∥` argument), or compute with an executable function and relate the \
         two by a theorem (docs/language/spec-functions-design.md §3)"
    )
}
