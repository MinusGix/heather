//! Heather in the browser: a checking session over modules held in memory
//! (issues/wasm-build.md, docs/infrastructure/web-build-design.md).
//!
//! The CLI's loader reads files and the LSP's overlays one buffer on them;
//! a page has no filesystem, so here the modules *are* the session: the page
//! sets the text of each module it has (`set_file`), and a check resolves the
//! root's import closure among them by name, as the loader resolves it among
//! files (one module per name, the name a file's stem; docs/language/modules-design.md §3).
//!
//! A check elaborates the closure in dependency order on a fresh elaborator
//! with the prelude, as the LSP does. The elaborator after the closure's
//! *imports* is kept and cloned for the next check of the same imports, so
//! re-checking an edited buffer re-elaborates the buffer, not its library.
//!
//! Nothing here is WebAssembly-specific: the session and the world format
//! are tested natively (`tests/`), and `exports.rs`, the only part a native
//! build leaves out, is the thin layer that moves bytes across the wasm
//! boundary to [`host::Host`].

use std::collections::{BTreeMap, BTreeSet, HashMap};

use heather_elab::{ElabError, Elaborator, GoalReport, InfoItem, LintProfile, Span, Warning};

pub mod host;
pub mod inventory;
mod images;
pub mod json;
pub mod world;

#[cfg(target_family = "wasm")]
mod exports;

use json::Json;
pub use world::{Level, World, WorldError, parse_world, words_of};
pub use heather_elab::Interrupt;

/// The name a check gives a buffer that has none of its own (a level, a
/// playground scratch file).
pub const SCRATCH_MODULE: &str = "main";

#[derive(Default)]
pub struct Session {
    files: BTreeMap<String, String>,
    /// The elaborator after a closure's imports, and those imports' names
    /// and sources: reused while they are unchanged.
    prefix: Option<Prefix>,
    /// Semantic images of modules, by name ([`Self::set_image`]).
    images: BTreeMap<String, Vec<u8>>,
    /// Modules' imports as the CLI's loader resolved them
    /// ([`Self::set_imports`]), in place of reading them from the source.
    imports: BTreeMap<String, Vec<String>>,
    /// How the last prefix built loaded each import ([`Self::loads`]).
    loads: Vec<ModuleLoad>,
    /// The last buffer checked, with its info tree: what [`Self::goal_at`]
    /// and [`Self::type_at`] read.
    last: Option<Checked>,
    /// Record no info tree ([`Self::set_info_tree`]).
    no_info: bool,
    /// Asked during every check ([`Self::set_interrupt`]).
    interrupt: Option<Interrupt>,
    /// Replay images without the kernel's re-check ([`Self::set_trust_images`]).
    trust_images: bool,
}

/// The elaborator after a closure's imports ([`Session::prefix_for`]),
/// kept for the next check of the same imports.
struct Prefix {
    /// The imports' names and sources.
    imports: Vec<(String, String)>,
    /// Whether it trusted its images.
    trusted: bool,
    elab: Elaborator,
    diagnostics: Vec<Diagnostic>,
    loads: Vec<ModuleLoad>,
}

/// [`Session::verify`]'s answer.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Verification {
    /// Every image of the modules replayed, the kernel re-checking it.
    pub verified: bool,
    /// Modules known only by their manifest entry, to fetch first (as
    /// [`Report::missing`]); nothing was replayed.
    pub missing: Vec<String>,
    /// How each module was loaded; an image refused here has its reason.
    pub loads: Vec<ModuleLoad>,
}

/// A checked buffer's text and what the elaborator knew at each span of it.
struct Checked {
    src: String,
    info: Vec<InfoItem>,
}

/// The type at a cursor, for hover ([`Session::type_at`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeInfo {
    pub start: Position,
    pub end: Position,
    /// The type the expression synthesized, where it was inferred.
    pub inferred: Option<String>,
    /// The type it was checked against, where it was checked.
    pub expected: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

/// A position in a module's text: the byte offset (what spans are), the
/// UTF-16 offset (what a JavaScript string and an editor index by), and the
/// 1-based line and character column (what a person reads).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Position {
    pub byte: usize,
    pub utf16: usize,
    pub line: usize,
    pub column: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Goal {
    pub name: String,
    pub statement: String,
    /// The hypotheses in scope, `(name, type)`, outermost first.
    pub context: Vec<(String, String)>,
    pub origin: Option<String>,
    pub start: Position,
    pub end: Position,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    /// The module the diagnostic is in: the root, or one it imports.
    pub module: String,
    pub start: Position,
    pub end: Position,
    pub message: String,
    /// The lint's name, for a warning.
    pub lint: Option<String>,
    /// For unsolved goals: each goal, with its context.
    pub goals: Vec<Goal>,
}

/// How a check's prefix loaded one import ([`Session::loads`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleLoad {
    pub module: String,
    /// Replayed from its image, rather than elaborated from source.
    pub replayed: bool,
    /// Why its image was not used, when it had one.
    pub refused: Option<String>,
    /// Replayed without the kernel's re-check ([`Session::set_trust_images`]).
    pub trusted: bool,
    /// How long it took, in microseconds: for an image, decoding it, moving
    /// it into this world, and replaying it (which re-checks it in the
    /// kernel); for a module checked from source, `[0, 0, elaborating]`
    /// (after any refused image's phases, which are lost).
    pub micros: [u64; 3],
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    /// The modules checked, in order; the root last.
    pub modules: Vec<String>,
    /// The interrupt stopped this check ([`Session::set_interrupt`]): its
    /// diagnostics are partial and belong to text a newer check replaces.
    pub interrupted: bool,
    /// Modules of the closure the session knows only by their manifest
    /// entry ([`Session::set_imports`]), with no source yet, in dependency
    /// order: nothing was checked. The page fetches them and checks again
    /// (`web/src/heather.js`, `HeatherHost`).
    pub missing: Vec<String>,
    /// The imports replayed from images the kernel did not re-check
    /// ([`Session::set_trust_images`]): this report stands only once
    /// [`Session::verify`] in another session vouches for them.
    pub trusted: Vec<String>,
}

impl Report {
    pub fn errors(&self) -> impl Iterator<Item = &Diagnostic> {
        self.diagnostics.iter().filter(|d| d.severity == Severity::Error)
    }

    /// The check finished, with no errors.
    pub fn ok(&self) -> bool {
        !self.interrupted && self.missing.is_empty() && self.errors().next().is_none()
    }
}

impl Session {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_file(&mut self, name: &str, src: &str) {
        self.files.insert(name.to_string(), src.to_string());
    }

    pub fn remove_file(&mut self, name: &str) {
        self.files.remove(name);
    }

    /// Offer `bytes`, a semantic image of module `name` as `heather check
    /// --cache` writes it (shipped by `heather web-bundle`), in place of
    /// elaborating that module from source when a check imports it. Used
    /// only when it was built over exactly the modules loaded before it and
    /// from the source the session holds for `name`, and re-checked in the
    /// kernel all the same (`images.rs`); otherwise the source is checked.
    pub fn set_image(&mut self, name: &str, bytes: Vec<u8>) {
        self.images.insert(name.to_string(), bytes);
        self.prefix = None;
    }

    /// The modules `name` imports, as `heather web-bundle`'s manifest lists
    /// them (the CLI's loader resolved them): used in place of reading them
    /// from its source, which can only approximate the loader's rules.
    ///
    /// A module given its imports but no source ([`Self::set_file`]) is one
    /// the page can fetch: it resolves imports and qualified paths as a
    /// session module does, and a check whose closure reaches it answers
    /// [`Report::missing`] instead of checking, listing every such module
    /// of the closure at once (the manifest's imports name theirs, so none
    /// needs its source to be walked).
    pub fn set_imports(&mut self, name: &str, imports: Vec<String>) {
        self.imports.insert(name.to_string(), imports);
        self.prefix = None;
    }

    /// How the last prefix built loaded each import, in order: replayed or
    /// checked from source, and why an image was refused.
    pub fn loads(&self) -> &[ModuleLoad] {
        &self.loads
    }

    /// Replay images without the kernel's re-check, so the first check of
    /// a library-heavy buffer answers in about a tenth of the time: about
    /// nine tenths of a replay is the re-check
    /// (docs/infrastructure/web-build-design.md §5). Off by default. A
    /// report then lists what it [`Report::trusted`], and it is the
    /// caller's to have [`Self::verify`], in another session, re-check
    /// those modules before it calls the report's verdict final. Checks of
    /// the buffer itself go through the kernel either way.
    pub fn set_trust_images(&mut self, on: bool) {
        if self.trust_images != on {
            self.trust_images = on;
            self.prefix = None;
        }
    }

    /// Load `modules`, a closure in dependency order (a report's
    /// [`Report::modules`] without its root), with every image re-checked
    /// in the kernel, as a check that imports them would, and say whether
    /// every image passed. The session keeps the result as a check's import
    /// prefix, so verifying the same modules again, or checking a buffer
    /// over them, costs nothing more.
    pub fn verify(&mut self, modules: &[String]) -> Verification {
        let mut imports = Vec::new();
        let mut missing = Vec::new();
        for module in modules {
            match self.files.get(module) {
                Some(src) => imports.push((module.clone(), src.clone())),
                None => missing.push(module.clone()),
            }
        }
        if !missing.is_empty() {
            return Verification { verified: false, missing, loads: Vec::new() };
        }
        if self.prefix_for(&imports, false).is_err() {
            return Verification::default();
        }
        let verified = self.loads.len() == modules.len()
            && self.loads.iter().all(|load| load.replayed || !self.images.contains_key(&load.module));
        Verification { verified, missing, loads: self.loads.clone() }
    }

    pub fn clear(&mut self) {
        self.files.clear();
        self.images.clear();
        self.imports.clear();
        self.loads.clear();
        self.prefix = None;
        self.last = None;
    }

    pub fn file(&self, name: &str) -> Option<&str> {
        self.files.get(name).map(String::as_str)
    }

    pub fn file_names(&self) -> impl Iterator<Item = &str> {
        self.files.keys().map(String::as_str)
    }

    /// Check the module `root` the session holds.
    pub fn check(&mut self, root: &str) -> Report {
        match self.files.get(root).cloned() {
            Some(src) => self.check_text(root, &src),
            None => Report {
                diagnostics: vec![plain(root, "", format!("no module `{root}` in this session"))],
                ..Report::default()
            },
        }
    }

    /// Check `src` as the module `name`, its imports taken from the session.
    /// A session module of the same name is shadowed by `src`, not changed.
    pub fn check_text(&mut self, name: &str, src: &str) -> Report {
        self.check_source(name, src, true)
    }

    /// [`Self::check_text`], giving `src` the loader's implicit imports
    /// (the modules its qualified paths name, and the common prelude) only
    /// when `implicit` says so, and the session modules it imports with it.
    /// (A library module's imports are its manifest's either way.)
    fn check_source(&mut self, name: &str, src: &str, implicit: bool) -> Report {
        let (imports, missing) = match self.closure(name, src, implicit) {
            Ok(closure) => closure,
            Err(diagnostic) => return Report { diagnostics: vec![diagnostic], ..Report::default() },
        };
        if !missing.is_empty() {
            let list: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
            let message = format!("the library modules this imports are not loaded yet: {}", list.join(", "));
            return Report { diagnostics: vec![plain(name, src, message)], missing, ..Report::default() };
        }
        let mut diagnostics = Vec::new();
        let elab = match self.prefix_for(&imports, self.trust_images) {
            Ok((elab, prefix_diagnostics)) => {
                diagnostics.extend(prefix_diagnostics);
                elab
            }
            Err(diagnostic) => return Report { diagnostics: vec![diagnostic], ..Report::default() },
        };
        let mut elab = elab;
        let mut modules: Vec<String> = imports.into_iter().map(|(n, _)| n).collect();
        modules.push(name.to_string());
        let trusted: Vec<String> = self.loads.iter().filter(|load| load.trusted).map(|load| load.module.clone()).collect();
        if elab.interrupted() {
            return Report { diagnostics, modules, interrupted: true, missing: Vec::new(), trusted };
        }
        elab.set_lint_profile(LintProfile::Default);
        elab.set_info_tree(!self.no_info);
        let errors = elab.check_module_source(name, src);
        if elab.interrupted() {
            // Partial, and about text a newer check replaces: the last
            // complete check's info tree stays what queries read.
            return Report { diagnostics, modules, interrupted: true, missing: Vec::new(), trusted };
        }
        let warnings = elab.take_warnings();
        self.last = Some(Checked { src: src.to_string(), info: elab.take_info() });
        diagnostics.extend(errors.iter().map(|e| error_diagnostic(name, src, e)));
        diagnostics.extend(warnings.iter().map(|w| warning_diagnostic(name, src, w)));
        Report { diagnostics, modules, interrupted: false, missing: Vec::new(), trusted }
    }

    /// Ask `interrupted` during every check whether to stop
    /// (`Elaborator::set_interrupt`): once it answers `true` the check
    /// returns soon with [`Report::interrupted`] set, and an import prefix
    /// it was building is not kept. The page's worker reads a flag the page
    /// sets when a newer edit supersedes the check.
    pub fn set_interrupt(&mut self, interrupted: Option<Interrupt>) {
        self.interrupt = interrupted;
    }

    /// Whether checks record the info tree ([`Self::goal_at`],
    /// [`Self::type_at`]): on by default. Only the buffer a check is asked
    /// about records it, never its imports.
    pub fn set_info_tree(&mut self, on: bool) {
        self.no_info = !on;
    }

    /// The goal at UTF-16 offset `utf16` of the last buffer checked: the
    /// expected type of the innermost checked expression there, in the
    /// context of the latest statement before it (`heather_elab::goal_at`).
    /// `name` is empty and `start`..`end` is that expression.
    pub fn goal_at(&self, utf16: usize) -> Option<Goal> {
        let last = self.last.as_ref()?;
        let at = heather_elab::goal_at(&last.info, byte_of_utf16(&last.src, utf16))?;
        Some(Goal {
            name: String::new(),
            statement: at.goal.to_string(),
            context: at.context.to_vec(),
            origin: None,
            start: position(&last.src, at.span.start),
            end: position(&last.src, at.span.end),
        })
    }

    /// The type of the innermost expression at UTF-16 offset `utf16` of the
    /// last buffer checked.
    pub fn type_at(&self, utf16: usize) -> Option<TypeInfo> {
        let last = self.last.as_ref()?;
        let at = heather_elab::type_at(&last.info, byte_of_utf16(&last.src, utf16))?;
        Some(TypeInfo {
            start: position(&last.src, at.span.start),
            end: position(&last.src, at.span.end),
            inferred: at.inferred.map(str::to_string),
            expected: at.expected.map(str::to_string),
        })
    }

    /// How many info items the last check recorded (for tests and probes).
    pub fn info_len(&self) -> usize {
        self.last.as_ref().map_or(0, |last| last.info.len())
    }

    /// Check a body for a tutorial level: the level's prefix, its header,
    /// `body`, and `}`, as the module [`SCRATCH_MODULE`]. Positions in the
    /// report are the assembled text's; [`LevelReport::body_at`] says where
    /// the body starts in it.
    ///
    /// A level imports what its world's `import` lines name and nothing
    /// else: not the common prelude a library bundle gives every other
    /// buffer, and not a module a qualified path names, which a player
    /// could otherwise write in a body (`omega::…`). A world that builds
    /// its own numbers from nothing teaches with the prelude's tactics
    /// alone, and none of the library's lemmas or automation solves a level
    /// the world has not taught yet. The same holds for a world it imports
    /// (the session file of that name): a world builds on another by
    /// importing it, and gets its lemmas and nothing besides. (A world that
    /// imports a library module gets that module's own closure, `common`
    /// included, as on the command line.)
    pub fn check_level(&mut self, level: &Level, body: &str) -> LevelReport {
        let (text, at) = level.assemble(body);
        let mut report = self.check_source(SCRATCH_MODULE, &text, false);
        let shape = level.shape_error(&text);
        if let Some(msg) = &shape {
            report.diagnostics.push(plain(SCRATCH_MODULE, &text, msg.clone()));
        }
        let restricted = level.restriction_errors(body);
        for (span, why) in &restricted {
            let span = Span { start: at + span.start, end: at + span.end };
            report.diagnostics.push(spanned(SCRATCH_MODULE, &text, span, why.clone()));
        }
        let solved = report.ok() && shape.is_none() && restricted.is_empty();
        LevelReport { report, body_at: position(&text, at), solved }
    }

    /// The import closure of `root` (whose source is `src`) among the
    /// session's modules, in dependency order, without `root` itself; and
    /// the modules of it the session has no source for yet
    /// ([`Report::missing`]), also in dependency order.
    fn closure(&self, root: &str, src: &str, implicit: bool) -> Result<(Vec<(String, String)>, Vec<String>), Diagnostic> {
        let mut walk = Walk {
            stack: vec![root.to_string()],
            implicit,
            done: BTreeSet::new(),
            order: Vec::new(),
            missing: Vec::new(),
        };
        self.visit(root, src, &mut walk)?;
        Ok((walk.order, walk.missing))
    }

    /// Whether `module` is one the session holds or can fetch.
    fn known(&self, module: &str) -> bool {
        self.files.contains_key(module) || self.imports.contains_key(module)
    }

    fn visit(&self, name: &str, src: &str, walk: &mut Walk) -> Result<(), Diagnostic> {
        for (module, span) in self.imports_of(name, src, walk.implicit) {
            if walk.done.contains(&module) {
                continue;
            }
            if walk.stack.contains(&module) {
                // A written path naming a module this one is imported by is
                // that module's function or type, not an import (`loader.rs`).
                let Some(span) = span else { continue };
                let mut cycle = walk.stack.clone();
                cycle.push(module);
                return Err(spanned(name, src, span, format!("import cycle: {}", cycle.join(" → "))));
            }
            let dep = match self.files.get(&module) {
                Some(dep) => Some(dep.clone()),
                // Known by its manifest entry: walked through its imports,
                // which `imports_of` reads from there, not from a source.
                None if self.imports.contains_key(&module) => None,
                None => match span {
                    Some(span) => return Err(spanned(name, src, span, format!("no module `{module}` in this session"))),
                    None => continue,
                },
            };
            walk.stack.push(module.clone());
            self.visit(&module, dep.as_deref().unwrap_or(""), walk)?;
            walk.stack.pop();
            walk.done.insert(module.clone());
            match dep {
                Some(dep) => walk.order.push((module, dep)),
                None => walk.missing.push(module),
            }
        }
        Ok(())
    }

    /// The modules `name` (source `src`) imports, each with the span of its
    /// import, or `None` for one it loads without writing an import. From
    /// [`Self::set_imports`] when given; otherwise by the CLI loader's rules
    /// (`crates/cli/src/loader.rs`): the leading imports, then each module
    /// of the session a qualified path names (visible qualified only,
    /// docs/language/modules-design.md §3.8), and the common prelude ahead
    /// of all, for a module outside its closure. With `implicit` false, the
    /// leading imports alone.
    fn imports_of(&self, name: &str, src: &str, implicit: bool) -> Vec<(String, Option<Span>)> {
        if let Some(imports) = self.imports.get(name) {
            return imports.iter().map(|m| (m.clone(), None)).collect();
        }
        let mut imports: Vec<(String, Option<Span>)> = heather_syntax::leading_imports(src)
            .into_iter()
            .filter(|i| i.module != heather_elab::PRELUDE_MODULE)
            .map(|i| (i.module, Some(i.module_span)))
            .collect();
        if !implicit {
            return imports;
        }
        for written in heather_syntax::written_paths(src) {
            if written != name
                && written != heather_elab::PRELUDE_MODULE
                && self.known(&written)
                && !imports.iter().any(|(m, _)| *m == written)
            {
                imports.push((written, None));
            }
        }
        let common = heather_elab::COMMON_MODULE;
        if name != common
            && self.known(common)
            && !imports.iter().any(|(m, _)| m == common)
            && !self.common_closure().contains(name)
        {
            imports.insert(0, (common.to_string(), None));
        }
        imports
    }

    /// The common prelude's closure, by name: the modules that do not
    /// import it implicitly.
    fn common_closure(&self) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![heather_elab::COMMON_MODULE.to_string()];
        while let Some(module) = todo.pop() {
            if !seen.insert(module.clone()) {
                continue;
            }
            if let Some(imports) = self.imports.get(&module) {
                todo.extend(imports.iter().cloned());
            } else if let Some(src) = self.files.get(&module) {
                todo.extend(heather_syntax::leading_imports(src).into_iter().map(|i| i.module));
                todo.extend(heather_syntax::written_paths(src).into_iter().filter(|m| self.known(m)));
            }
        }
        seen
    }

    /// Manifest edges include back edges. A group of mutually importing
    /// sources must be checked together, never as independent images.
    fn import_groups(&self, imports: &[(String, String)]) -> Vec<Vec<usize>> {
        let names: Vec<_> = imports.iter().map(|(n, _)| n.as_str()).collect();
        let positions: HashMap<_, _> = names.iter().enumerate().map(|(i, &n)| (n, i)).collect();
        let edges: Vec<Vec<usize>> = names.iter().map(|&name| {
            self.imports.get(name).into_iter().flatten()
                .filter_map(|dep| positions.get(dep.as_str()).copied()).collect()
        }).collect();
        heather_elab::import_graph::tarjan_sccs(names.len(), &edges, &names)
    }

    /// An elaborator that has checked the prelude and `imports`, from the
    /// cache when the imports are the ones it holds, and the diagnostics
    /// those imports raised. With `trust`, images replay without the
    /// kernel's re-check ([`Self::set_trust_images`]); a prefix built
    /// without it serves either way.
    fn prefix_for(&mut self, imports: &[(String, String)], trust: bool) -> Result<(Elaborator, Vec<Diagnostic>), Diagnostic> {
        if let Some(prefix) = &self.prefix
            && prefix.imports.as_slice() == imports
            && (trust || !prefix.trusted)
        {
            self.loads = prefix.loads.clone();
            let mut elab = prefix.elab.clone();
            elab.set_interrupt(self.interrupt.clone());
            return Ok((elab, prefix.diagnostics.clone()));
        }
        let mut elab = Elaborator::with_prelude()
            .map_err(|e| plain("prelude", "", format!("the Heather prelude failed to check: {e}")))?;
        // No threads: one worker checks in line (crates/elab/src/pool.rs).
        elab.set_kernel_workers(1);
        elab.set_interrupt(self.interrupt.clone());
        let mut diagnostics = Vec::new();
        let prelude = elab.psi().bindings.len();
        let mut placed = HashMap::new();
        self.loads.clear();
        for group in self.import_groups(imports) {
            let [i] = group.as_slice() else {
                let sources: Vec<_> = group.iter().map(|&i| {
                    (imports[i].0.as_str(), imports[i].1.as_str())
                }).collect();
                elab.set_lint_profile(LintProfile::Default);
                let clock = std::time::Instant::now();
                let result = elab.elab_cyclic_modules(&sources);
                let _ = elab.take_warnings();
                if elab.interrupted() { return Ok((elab, diagnostics)); }
                if let Err((i, error)) = result {
                    return Err(error_diagnostic(sources[i].0, sources[i].1, &error));
                }
                // The declarations may interleave, so there is no contiguous
                // range to insert in the single-module relocation table.
                let elapsed = u64::try_from(clock.elapsed().as_micros()).unwrap_or(u64::MAX);
                for (i, (module, _)) in sources.into_iter().enumerate() {
                    self.loads.push(ModuleLoad {
                        module: module.to_owned(), replayed: false, trusted: false,
                        refused: self.images.contains_key(module).then(|| "mutual imports require source checking".into()),
                        micros: [0, 0, if i == 0 { elapsed } else { 0 }],
                    });
                }
                continue;
            };
            let (name, src) = &imports[*i];
            let start = elab.psi().bindings.len();
            let mut refused = None;
            if let Some(bytes) = self.images.get(name) {
                let mut micros = [0; 3];
                match images::replay(&mut elab, name, src, bytes, prelude, &placed, &mut micros, trust) {
                    Ok(interface) => {
                        let len = elab.psi().bindings.len() - start;
                        placed.insert(name.clone(), images::Placed { start, len, interface: Some(interface) });
                        self.loads.push(ModuleLoad { module: name.clone(), replayed: true, refused: None, trusted: trust, micros });
                        continue;
                    }
                    Err(why) => refused = Some(why),
                }
            }
            elab.set_lint_profile(LintProfile::Default);
            let clock = std::time::Instant::now();
            let errors = elab.check_module_source(name, src);
            let micros = [0, 0, u64::try_from(clock.elapsed().as_micros()).unwrap_or(u64::MAX)];
            self.loads.push(ModuleLoad { module: name.clone(), replayed: false, refused, trusted: false, micros });
            let len = elab.psi().bindings.len() - start;
            placed.insert(name.clone(), images::Placed { start, len, interface: None });
            // An import's warnings are its own author's business.
            let _ = elab.take_warnings();
            if elab.interrupted() {
                // Half-built: never kept, and the caller sees the interrupt.
                return Ok((elab, diagnostics));
            }
            diagnostics.extend(errors.iter().map(|e| error_diagnostic(name, src, e)));
        }
        let mut kept = elab.clone();
        kept.set_interrupt(None);
        let trusted = self.loads.iter().any(|load| load.trusted);
        self.prefix = Some(Prefix { imports: imports.to_vec(), trusted, elab: kept, diagnostics: diagnostics.clone(), loads: self.loads.clone() });
        Ok((elab, diagnostics))
    }
}

/// A closure walk's state ([`Session::closure`]).
struct Walk {
    /// The modules being visited, the root first: an import of one is a cycle.
    stack: Vec<String>,
    /// Whether the walk's modules get the loader's implicit imports. A
    /// level's walk does not: neither the level nor a world it imports
    /// gets the common prelude. A module the session knows by its manifest
    /// entry (a library module) has its imports from there either way.
    implicit: bool,
    done: BTreeSet<String>,
    order: Vec<(String, String)>,
    missing: Vec<String>,
}

/// [`Session::check_level`]'s answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LevelReport {
    pub report: Report,
    /// Where the player's body starts in the assembled text.
    pub body_at: Position,
    /// The body checks and stays inside the level's declaration.
    pub solved: bool,
}

/// The byte offset of UTF-16 offset `utf16` in `src`: the start of the
/// character it falls in, or the end of `src`.
pub fn byte_of_utf16(src: &str, utf16: usize) -> usize {
    let mut units = 0;
    for (byte, c) in src.char_indices() {
        if units + c.len_utf16() > utf16 {
            return byte;
        }
        units += c.len_utf16();
    }
    src.len()
}

/// The position of byte `byte` in `src` (clamped to a character boundary).
pub fn position(src: &str, byte: usize) -> Position {
    let mut byte = byte.min(src.len());
    while !src.is_char_boundary(byte) {
        byte -= 1;
    }
    let before = &src[..byte];
    let line_start = before.rfind('\n').map_or(0, |nl| nl + 1);
    Position {
        byte,
        utf16: before.encode_utf16().count(),
        line: before.matches('\n').count() + 1,
        column: src[line_start..byte].chars().count() + 1,
    }
}

fn spanned(module: &str, src: &str, span: Span, message: String) -> Diagnostic {
    Diagnostic {
        severity: Severity::Error,
        module: module.to_string(),
        start: position(src, span.start),
        end: position(src, span.end.max(span.start)),
        message,
        lint: None,
        goals: Vec::new(),
    }
}

fn plain(module: &str, src: &str, message: String) -> Diagnostic {
    spanned(module, src, Span { start: 0, end: 0 }, message)
}

fn error_span(error: &ElabError) -> Span {
    error.span().unwrap_or(Span { start: 0, end: 0 })
}

fn goal(src: &str, g: &GoalReport) -> Goal {
    Goal {
        name: g.name.clone(),
        statement: g.statement.clone(),
        context: g.context.clone(),
        origin: g.origin.clone(),
        start: position(src, g.span.start),
        end: position(src, g.span.end.max(g.span.start)),
    }
}

fn error_diagnostic(module: &str, src: &str, error: &ElabError) -> Diagnostic {
    let mut d = spanned(module, src, error_span(error), error.to_string().trim_end().to_string());
    if let ElabError::UnsolvedGoals { goals, .. } = error {
        d.goals = goals.iter().map(|g| goal(src, g)).collect();
    }
    d
}

fn warning_diagnostic(module: &str, src: &str, warning: &Warning) -> Diagnostic {
    let mut d = spanned(module, src, warning.span, warning.msg.clone());
    d.severity = Severity::Warning;
    d.lint = Some(warning.lint.name().to_string());
    d
}

impl Position {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("byte", Json::Num(self.byte as u64)),
            ("utf16", Json::Num(self.utf16 as u64)),
            ("line", Json::Num(self.line as u64)),
            ("column", Json::Num(self.column as u64)),
        ])
    }
}

impl Goal {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("name", Json::str(&self.name)),
            ("statement", Json::str(&self.statement)),
            (
                "context",
                Json::Arr(self.context.iter().map(|(n, t)| Json::Arr(vec![Json::str(n), Json::str(t)])).collect()),
            ),
            ("origin", Json::opt_str(self.origin.as_deref())),
            ("start", self.start.to_json()),
            ("end", self.end.to_json()),
        ])
    }
}

impl Diagnostic {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("severity", Json::str(match self.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            })),
            ("module", Json::str(&self.module)),
            ("start", self.start.to_json()),
            ("end", self.end.to_json()),
            ("message", Json::str(&self.message)),
            ("lint", Json::opt_str(self.lint.as_deref())),
            ("goals", Json::Arr(self.goals.iter().map(Goal::to_json).collect())),
        ])
    }
}

impl Report {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("ok", Json::Bool(self.ok())),
            ("modules", Json::Arr(self.modules.iter().map(Json::str).collect())),
            ("diagnostics", Json::Arr(self.diagnostics.iter().map(Diagnostic::to_json).collect())),
            ("interrupted", Json::Bool(self.interrupted)),
            ("missing", Json::Arr(self.missing.iter().map(Json::str).collect())),
            ("trusted", Json::Arr(self.trusted.iter().map(Json::str).collect())),
        ])
    }
}

impl TypeInfo {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("start", self.start.to_json()),
            ("end", self.end.to_json()),
            ("inferred", Json::opt_str(self.inferred.as_deref())),
            ("expected", Json::opt_str(self.expected.as_deref())),
        ])
    }
}

impl LevelReport {
    pub fn to_json(&self) -> Json {
        let Json::Obj(mut fields) = self.report.to_json() else { unreachable!("a report is an object") };
        fields.push(("solved", Json::Bool(self.solved)));
        fields.push(("body_at", self.body_at.to_json()));
        Json::Obj(fields)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_count_utf16_and_characters() {
        // `a`, the two-unit `🙂`, `b`, the newline: `λ` is UTF-16 unit 5.
        let p = position("a🙂b\nλx", 7);
        assert_eq!((p.utf16, p.line, p.column), (5, 2, 1));
        let p = position("a🙂b\nλx", 9);
        assert_eq!((p.utf16, p.line, p.column), (6, 2, 2));
        // Inside a character: clamped back to its start.
        assert_eq!(position("🙂", 2).byte, 0);
    }

    #[test]
    fn utf16_offsets_map_back_to_bytes() {
        let src = "a🙂b\nλx";
        for byte in [0, 1, 5, 6, 7, 9, 10] {
            assert_eq!(byte_of_utf16(src, position(src, byte).utf16), byte);
        }
        // Inside the surrogate pair: the character's start; past the end: the end.
        assert_eq!(byte_of_utf16(src, 2), 1);
        assert_eq!(byte_of_utf16(src, 99), src.len());
    }
}
