//! A small Language Server Protocol frontend for Heather.
//!
//! The compiler remains the source of truth: an opened buffer is overlaid on
//! its on-disk import closure, then every module is checked in dependency
//! order. The elaborator after the buffer's *imports* is kept and cloned for
//! the next check with the same imports, so re-checking an edited buffer
//! elaborates the buffer alone (the web session does the same,
//! `crates/web/src/lib.rs`).
//!
//! Messages are read on a thread of their own and handled in batches: every
//! message that arrived while the last batch was handled is taken at once,
//! and the buffers it changed are checked once at its end. Typing therefore
//! coalesces into one check per batch rather than one per keystroke.
//!
//! The buffer's check records the elaborator's info tree
//! (docs/elaborator/info-tree-design.md), which answers hover (the type
//! under the cursor and the goal there) and `heather/goal`, the goal at a
//! position as data for an infoview.

use std::collections::{BTreeSet, HashMap};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};

use heather_cache::decl_cache::{IncrementalDeclProvider, PsiHashIndex};
use heather_cli::loader;
use heather_elab::gate::KernelGate;
use heather_elab::{
    ElabError, Elaborator, ImportExplanation, InfoItem, LintProfile, Span, Warning,
    canonical_module_name,
};
use heather_syntax::{DatareprBody, Decl, DeclKind, InductiveDecl, InstanceBody, Item, parse_file};
use serde_json::{Value, json};

mod code_actions;
mod completions;
mod demand;
mod import_hover;

use completions::MemberCatalog;
use demand::{
    DemandPrefix, DemandReuseResult, DemandRunResult, VerdictStorePool,
    load_cyclic_partner_bundles, resolve_cache_dirs, run_demand_upstream_check,
    select_cache_dir_acyclic, select_cache_dir_cyclic,
};

fn main() {
    if let Err(error) = Server::new().run() {
        eprintln!("heather-lsp: {error}");
        std::process::exit(1);
    }
}

struct Server {
    output: BufWriter<io::Stdout>,
    root: Option<PathBuf>,
    documents: HashMap<String, String>,
    /// Buffers changed since their last check, in the order they changed.
    dirty: Vec<String>,
    /// Each buffer's last check: the text checked, its info tree, warnings,
    /// import explanation, and visible type-member catalog.
    checked: HashMap<String, Checked>,
    /// Last successfully parsed buffer-local member catalog per URI, so
    /// completions stay available even while the current edit fails to parse.
    buffer_members: HashMap<String, MemberCatalog>,
    /// The elaborator and parsed member catalog after a closure's imports,
    /// reused across edits while those imports are unchanged.
    prefix: Option<PrefixCache>,
    /// Read-only handle to the on-disk kernel verdict store for vouching
    /// replayed `DeclRecord` bindings.
    verdicts: VerdictStorePool,
    /// Set by the reader thread when an edit (or a close, or the end)
    /// arrives, and cleared as each batch is taken: a check running while
    /// it is set is about text that is gone, and stops
    /// (`Elaborator::set_interrupt`).
    superseded: Arc<AtomicBool>,
    shutdown: bool,
}

enum PrefixCache {
    /// Full upstream elaboration (every upstream module/SCC elaborated).
    Full {
        package: String,
        imports: Vec<(String, String)>,
        elab: Elaborator,
        catalog: MemberCatalog,
    },
    /// Demand-first upstream replay from `DeclRecordCache` (only demanded
    /// upstream declarations committed, all upstream scopes registered).
    Demand(DemandPrefix),
}

impl PrefixCache {
    fn matching_catalog(&self, package: &str, imports: &[(String, String)]) -> Option<MemberCatalog> {
        match self {
            PrefixCache::Full { package: p, imports: imps, catalog, .. }
                if p == package && imps.as_slice() == imports =>
            {
                Some(catalog.clone())
            }
            PrefixCache::Demand(dp)
                if dp.package == package && dp.upstream_key.as_slice() == imports =>
            {
                Some(dp.catalog.clone())
            }
            _ => None,
        }
    }
}

enum LoadedClosure {
    Acyclic {
        modules: Vec<loader::Module>,
        target_idx: usize,
    },
    Cyclic {
        cyclic: loader::CyclicGraph,
        target_idx: usize,
    },
}

/// A message that makes a running check's answer moot: an edit, a close,
/// or the end of the session.
fn supersedes(message: &Value) -> bool {
    matches!(
        message.get("method").and_then(Value::as_str),
        Some("textDocument/didChange" | "textDocument/didClose" | "shutdown" | "exit")
    )
}

/// What a check of a buffer left for the position requests.
pub(crate) struct Checked {
    pub(crate) text: String,
    pub(crate) info: Vec<InfoItem>,
    pub(crate) warnings: Vec<Warning>,
    pub(crate) import_explanation: Option<ImportExplanation>,
    pub(crate) members: MemberCatalog,
}

/// What [`Server::handle`] says about the loop.
enum Flow {
    Continue,
    Exit,
}

impl Server {
    fn new() -> Self {
        Self {
            output: BufWriter::new(io::stdout()),
            root: None,
            documents: HashMap::new(),
            dirty: Vec::new(),
            checked: HashMap::new(),
            buffer_members: HashMap::new(),
            prefix: None,
            verdicts: VerdictStorePool::default(),
            superseded: Arc::new(AtomicBool::new(false)),
            shutdown: false,
        }
    }

    fn run(&mut self) -> Result<(), String> {
        let (sender, messages) = mpsc::channel();
        let superseded = self.superseded.clone();
        std::thread::spawn(move || {
            let mut input = BufReader::new(io::stdin());
            loop {
                let message = read_message(&mut input);
                let end = !matches!(message, Ok(Some(_)));
                if end || message.as_ref().is_ok_and(|m| m.as_ref().is_some_and(supersedes)) {
                    superseded.store(true, Ordering::Relaxed);
                }
                if sender.send(message).is_err() || end {
                    break;
                }
            }
        });
        while let Ok(first) = messages.recv() {
            let mut batch = vec![first];
            batch.extend(messages.try_iter());
            // Cleared once the batch is taken, so it never stands for a
            // message already in hand (a check it stopped would wait for a
            // message that never comes). One the reader flagged but had not
            // yet sent loses only its interrupt: the next batch has it.
            self.superseded.store(false, Ordering::Relaxed);
            for message in batch {
                let Some(message) = message? else { return Ok(()) };
                if let Flow::Exit = self.handle(&message)? {
                    return Ok(());
                }
            }
            for uri in std::mem::take(&mut self.dirty) {
                self.check(&uri)?;
            }
        }
        Ok(())
    }

    fn handle(&mut self, message: &Value) -> Result<Flow, String> {
        let method = message.get("method").and_then(Value::as_str).map(str::to_string);
        let id = message.get("id").cloned();
        match (method.as_deref(), id) {
            (Some("initialize"), Some(id)) => {
                self.initialize(message.get("params").unwrap_or(&Value::Null));
                self.respond(id, json!({
                    "capabilities": {
                        "textDocumentSync": {
                            "openClose": true,
                            "change": 1,
                            "save": { "includeText": true }
                        },
                        "documentSymbolProvider": true,
                        "workspaceSymbolProvider": true,
                        "hoverProvider": true,
                        "codeActionProvider": { "codeActionKinds": ["quickfix"] },
                        "completionProvider": { "triggerCharacters": [".", ":"] },
                        "experimental": { "goalProvider": "heather/goal" }
                    },
                    "serverInfo": { "name": "heather-lsp", "version": env!("CARGO_PKG_VERSION") }
                }))?;
            }
            (Some("shutdown"), Some(id)) => {
                self.shutdown = true;
                self.respond(id, Value::Null)?;
            }
            (Some("textDocument/documentSymbol"), Some(id)) => {
                let uri = pointer_str(message, "/params/textDocument/uri");
                let symbols = uri
                    .and_then(|uri| self.source(uri).map(|source| document_symbols(uri, source)))
                    .unwrap_or_default();
                self.respond(id, Value::Array(symbols))?;
            }
            (Some("workspace/symbol"), Some(id)) => {
                let query = pointer_str(message, "/params/query").unwrap_or_default();
                self.respond(id, Value::Array(self.workspace_symbols(query)))?;
            }
            (Some("textDocument/hover"), Some(id)) => {
                let answer = self.at_position(message)?.map_or(Value::Null, |(checked, at)| hover(checked, at));
                self.respond(id, answer)?;
            }
            (Some("textDocument/codeAction"), Some(id)) => {
                let actions = self.code_actions_request(message)?;
                self.respond(id, Value::Array(actions))?;
            }
            (Some("textDocument/completion"), Some(id)) => {
                let items = self.completion_request(message)?;
                self.respond(id, Value::Array(items))?;
            }
            (Some("heather/goal"), Some(id)) => {
                let answer = self.at_position(message)?.map_or(Value::Null, |(checked, at)| goal(checked, at));
                self.respond(id, answer)?;
            }
            (Some(method), Some(id)) => {
                self.error(id, -32601, &format!("method not found: {method}"))?;
            }
            (Some("initialized"), None) => {}
            (Some("exit"), None) => return Ok(Flow::Exit),
            (Some("textDocument/didOpen"), None) => self.did_open(message),
            (Some("textDocument/didChange"), None) => self.did_change(message),
            (Some("textDocument/didSave"), None) => self.did_save(message),
            (Some("textDocument/didClose"), None) => self.did_close(message)?,
            // A request is answered within its batch, so there is nothing
            // to cancel; configuration changes need no work. Unknown
            // notifications are legal.
            (Some(_), None) | (None, _) => {}
        }
        Ok(Flow::Continue)
    }

    /// A buffer changed: check it at the end of the batch.
    fn touch(&mut self, uri: &str) {
        if !self.dirty.iter().any(|dirty| dirty == uri) {
            self.dirty.push(uri.to_string());
        }
    }

    /// Ensure `uri` has been checked if it is currently marked dirty.
    fn ensure_checked(&mut self, uri: &str) -> Result<(), String> {
        if self.dirty.iter().any(|dirty| dirty == uri) {
            self.dirty.retain(|dirty| dirty != uri);
            self.check(uri)?;
        }
        Ok(())
    }

    /// A position request's buffer, checked if it changed, and the byte
    /// the position names in it.
    fn at_position(&mut self, message: &Value) -> Result<Option<(&Checked, usize)>, String> {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri").map(str::to_string) else { return Ok(None) };
        let line = message.pointer("/params/position/line").and_then(Value::as_u64);
        let character = message.pointer("/params/position/character").and_then(Value::as_u64);
        let (Some(line), Some(character)) = (line, character) else { return Ok(None) };
        self.ensure_checked(&uri)?;
        let Some(checked) = self.checked.get(&uri) else { return Ok(None) };
        let at = byte_at(&checked.text, line as usize, character as usize);
        Ok(Some((checked, at)))
    }

    fn code_actions_request(&mut self, message: &Value) -> Result<Vec<Value>, String> {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri").map(str::to_string) else {
            return Ok(Vec::new());
        };
        self.ensure_checked(&uri)?;
        let Some(checked) = self.checked.get(&uri) else { return Ok(Vec::new()) };
        if self.documents.get(&uri).is_some_and(|doc| doc != &checked.text) {
            return Ok(Vec::new());
        }
        Ok(code_actions::code_actions(
            &uri,
            checked,
            message.get("params").unwrap_or(&Value::Null),
        ))
    }

    fn completion_request(&mut self, message: &Value) -> Result<Vec<Value>, String> {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri").map(str::to_string) else {
            return Ok(Vec::new());
        };
        let line = message.pointer("/params/position/line").and_then(Value::as_u64);
        let character = message.pointer("/params/position/character").and_then(Value::as_u64);
        let (Some(line), Some(character)) = (line, character) else { return Ok(Vec::new()) };
        self.ensure_checked(&uri)?;
        let checked = self.checked.get(&uri);
        let live_text = self
            .documents
            .get(&uri)
            .map(String::as_str)
            .or_else(|| checked.map(|c| c.text.as_str()));
        let Some(live_text) = live_text else { return Ok(Vec::new()) };
        let at = byte_at(live_text, line as usize, character as usize);
        Ok(completions::complete(live_text, checked, self.buffer_members.get(&uri), at))
    }

    fn initialize(&mut self, params: &Value) {
        let root_uri = params
            .get("rootUri")
            .and_then(Value::as_str)
            .or_else(|| params.pointer("/workspaceFolders/0/uri").and_then(Value::as_str));
        self.root = root_uri.and_then(path_from_uri);
    }

    fn did_open(&mut self, message: &Value) {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri") else { return };
        let Some(text) = pointer_str(message, "/params/textDocument/text") else { return };
        self.documents.insert(uri.to_string(), text.to_string());
        self.touch(uri);
    }

    fn did_change(&mut self, message: &Value) {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri") else { return };
        let Some(text) = message
            .pointer("/params/contentChanges")
            .and_then(Value::as_array)
            .and_then(|changes| changes.last())
            .and_then(|change| change.get("text"))
            .and_then(Value::as_str)
        else { return };
        self.documents.insert(uri.to_string(), text.to_string());
        self.touch(uri);
    }

    /// A save re-checks even an unchanged buffer: a module it imports may
    /// have changed on disk.
    fn did_save(&mut self, message: &Value) {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri") else { return };
        if let Some(text) = message.pointer("/params/text").and_then(Value::as_str) {
            self.documents.insert(uri.to_string(), text.to_string());
        }
        self.touch(uri);
    }

    fn did_close(&mut self, message: &Value) -> Result<(), String> {
        let Some(uri) = pointer_str(message, "/params/textDocument/uri") else { return Ok(()) };
        self.documents.remove(uri);
        self.checked.remove(uri);
        self.buffer_members.remove(uri);
        self.dirty.retain(|dirty| dirty != uri);
        self.publish(uri, Vec::new())
    }

    fn source(&self, uri: &str) -> Option<&str> {
        self.documents.get(uri).map(String::as_str)
    }

    fn check(&mut self, uri: &str) -> Result<(), String> {
        let Some(source) = self.documents.get(uri).cloned() else { return Ok(()) };
        let Some(path) = path_from_uri(uri) else {
            return self.publish(uri, vec![plain_diagnostic("Heather only supports file:// documents")]);
        };
        let target = match path.canonicalize() {
            Ok(path) => path,
            Err(error) => {
                self.invalidate_check_metadata(uri);
                return self.publish(uri, vec![plain_diagnostic(&format!("cannot read `{}`: {error}", path.display()))]);
            }
        };
        let search = self.search_paths(&target);
        let (overlays, dirty_upstream_overlays) = self.collect_overlays(uri, &target, &source);
        let closure = match self.load_closure(&target, &search, &source, &overlays, &dirty_upstream_overlays) {
            Ok(closure) => closure,
            Err(message) => {
                self.invalidate_check_metadata(uri);
                return self.publish(uri, vec![plain_diagnostic(&message)]);
            }
        };

        let stdlib_dir = self.stdlib_dir();
        let (target_mod, target_profile, other_pairs) = match &closure {
            LoadedClosure::Acyclic { modules, target_idx } => {
                let target_mod = &modules[*target_idx];
                let target_profile = target_mod.lint_profile_with(stdlib_dir.as_deref());
                let other_pairs: Vec<(String, String)> = modules[..*target_idx]
                    .iter()
                    .map(|m| (m.name.clone(), m.src.clone()))
                    .collect();
                (target_mod.clone(), target_profile, other_pairs)
            }
            LoadedClosure::Cyclic { cyclic, target_idx } => {
                let target_mod = &cyclic.graph.modules[*target_idx];
                let target_profile = target_mod.lint_profile_with(stdlib_dir.as_deref());
                let other_pairs: Vec<(String, String)> = cyclic
                    .sccs
                    .iter()
                    .flatten()
                    .copied()
                    .filter(|&i| i != *target_idx)
                    .map(|i| {
                        let m = &cyclic.graph.modules[i];
                        (m.name.clone(), m.src.clone())
                    })
                    .collect();
                (target_mod.clone(), target_profile, other_pairs)
            }
        };
        let current_package = completions::package_of(&canonical_module_name(&target_mod.name)).to_string();

        // Fast path: a buffer with a parse error needs zero upstream elaboration.
        // Preserve upstream + last known local `MemberCatalog` so half-typed
        // completions (`Foo::`, `p.`) answer immediately.
        let target_file = match parse_file(&source) {
            Ok(file) => {
                let mut local = MemberCatalog::default();
                local.index_file(&target_mod.name, &source, &file, true, &current_package);
                self.buffer_members.insert(uri.to_string(), local);
                file
            }
            Err(parse_err) => {
                let mut members = self
                    .prefix
                    .as_ref()
                    .and_then(|p| p.matching_catalog(&current_package, &other_pairs))
                    .unwrap_or_else(|| MemberCatalog::for_imports(&other_pairs, &current_package));
                if let Some(local) = self.buffer_members.get(uri) {
                    members.merge(local);
                }
                let diag = error_diagnostic(&ElabError::Parse(parse_err), &source);
                self.checked.insert(
                    uri.to_string(),
                    Checked {
                        text: source,
                        info: Vec::new(),
                        warnings: Vec::new(),
                        import_explanation: None,
                        members,
                    },
                );
                return self.publish(uri, vec![diag]);
            }
        };

        let superseded = self.superseded.clone();
        let interrupt: heather_elab::Interrupt =
            std::rc::Rc::new(move || superseded.load(Ordering::Relaxed));

        // Check whether `target` sits inside a multi-module cyclic SCC of its own.
        let target_multi_scc = match &closure {
            LoadedClosure::Acyclic { .. } => None,
            LoadedClosure::Cyclic { cyclic, target_idx } => {
                let scc_pos = cyclic
                    .sccs
                    .iter()
                    .position(|scc| scc.contains(target_idx))
                    .expect("target in an SCC");
                let scc = &cyclic.sccs[scc_pos];
                let is_multi =
                    scc.len() > 1 || cyclic.graph.imports[*target_idx].contains(target_idx);
                is_multi.then_some(scc_pos)
            }
        };

        if let Some(scc_pos) = target_multi_scc {
            let LoadedClosure::Cyclic { cyclic, target_idx } = &closure else {
                unreachable!("multi-module SCC only exists in Cyclic closure");
            };
            return self.check_target_in_cyclic_scc(
                uri,
                source,
                cyclic,
                *target_idx,
                scc_pos,
                stdlib_dir.as_deref(),
                &current_package,
                &other_pairs,
                &dirty_upstream_overlays,
                interrupt,
            );
        }

        // Singleton target (either acyclic closure, or cyclic upstream closure
        // such as `std`/`common` or `user -> a <-> b`).
        let lint_profiles: Vec<LintProfile> = match &closure {
            LoadedClosure::Acyclic { modules, .. } => modules
                .iter()
                .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
                .collect(),
            LoadedClosure::Cyclic { cyclic, .. } => cyclic
                .graph
                .modules
                .iter()
                .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
                .collect(),
        };

        let upstream_sccs: Vec<Vec<(&loader::Module, LintProfile)>> = match &closure {
            LoadedClosure::Acyclic { modules, target_idx } => modules[..*target_idx]
                .iter()
                .enumerate()
                .map(|(i, m)| vec![(m, lint_profiles[i])])
                .collect(),
            LoadedClosure::Cyclic { cyclic, target_idx } => cyclic
                .sccs
                .iter()
                .filter(|scc| !scc.contains(target_idx))
                .map(|scc| {
                    scc.iter()
                        .map(|&i| (&cyclic.graph.modules[i], lint_profiles[i]))
                        .collect()
                })
                .collect(),
        };
        let ordered_upstream: Vec<(&loader::Module, LintProfile)> =
            upstream_sccs.iter().flatten().copied().collect();
        let upstream_pairs: Vec<(String, String)> = ordered_upstream
            .iter()
            .map(|(m, _)| (m.name.clone(), m.src.clone()))
            .collect();
        let upstream_has_dirty_overlay = ordered_upstream
            .iter()
            .any(|(m, _)| dirty_upstream_overlays.contains(&m.path));

        // 1. If we already hold a warm full upstream prefix for these exact
        //    imports, reuse it directly in RAM.
        let full_prefix_hit = matches!(
            &self.prefix,
            Some(PrefixCache::Full { package, imports, .. })
                if package == &current_package && imports.as_slice() == upstream_pairs.as_slice()
        );

        let cache_dirs = resolve_cache_dirs(self.root.as_deref());

        // 2. Otherwise, when upstream is on-disk (no dirty upstream overlay)
        //    and backed by a warm cache, run demand-first `DeclRecordCache` replay.
        if !full_prefix_hit && !upstream_has_dirty_overlay && !ordered_upstream.is_empty() {
            let selected_cache = match &closure {
                LoadedClosure::Acyclic { modules, target_idx } => {
                    select_cache_dir_acyclic(&cache_dirs, modules, &lint_profiles, *target_idx)
                }
                LoadedClosure::Cyclic { cyclic, target_idx } => {
                    select_cache_dir_cyclic(&cache_dirs, cyclic, &lint_profiles, *target_idx)
                        .map(|(dir, _)| dir)
                }
            };
            if let Some(cache_dir) = selected_cache {
                let verdict_gate = self.verdicts.fork_for(&cache_dir);
                if let Some(PrefixCache::Demand(dp)) = &self.prefix {
                    match dp.try_reuse(
                        &current_package,
                        &upstream_pairs,
                        &cache_dir,
                        &target_mod.name,
                        &target_mod.src,
                        &target_file,
                        target_profile,
                        Arc::clone(&verdict_gate),
                        interrupt.clone(),
                    ) {
                        DemandReuseResult::Hit { elab, errors } => {
                            let import_members = dp.catalog.clone();
                            return self.finish_target_check(
                                uri,
                                source,
                                &target_mod.name,
                                elab,
                                errors,
                                import_members,
                            );
                        }
                        DemandReuseResult::Interrupted => return Ok(self.interrupted(uri)),
                        DemandReuseResult::Miss => {}
                    }
                }
                let import_members = self
                    .prefix
                    .as_ref()
                    .and_then(|p| p.matching_catalog(&current_package, &upstream_pairs))
                    .unwrap_or_else(|| MemberCatalog::for_imports(&upstream_pairs, &current_package));
                match run_demand_upstream_check(
                    &cache_dir,
                    verdict_gate,
                    &ordered_upstream,
                    (&target_mod, target_profile),
                    &target_file,
                    &current_package,
                    import_members,
                    interrupt.clone(),
                ) {
                    Ok(DemandRunResult::Checked { elab, errors, prefix, .. }) => {
                        let import_members = prefix.catalog.clone();
                        self.prefix = Some(PrefixCache::Demand(prefix));
                        return self.finish_target_check(
                            uri,
                            source,
                            &target_mod.name,
                            elab,
                            errors,
                            import_members,
                        );
                    }
                    Ok(DemandRunResult::Interrupted) => return Ok(self.interrupted(uri)),
                    Ok(DemandRunResult::FallbackToFull) => {}
                    Err(error) => {
                        self.invalidate_check_metadata(uri);
                        let message = format!("the Heather prelude failed to check: {error}");
                        return self.publish(uri, vec![plain_diagnostic(&message)]);
                    }
                }
            }
        }

        // 3. Cold / dirty-upstream / full fallback path: elaborate upstream SCCs
        //    (reusing in-memory `PrefixCache::Full` when imports are unchanged),
        //    then check `target` fresh.
        let verdict_gate = cache_dirs.first().map(|dir| self.verdicts.fork_for(dir));
        let (mut elab, import_members) = match self.prefix_for_sccs(
            &upstream_sccs,
            &upstream_pairs,
            &current_package,
            verdict_gate,
            interrupt,
        ) {
            Ok(Some(pair)) => pair,
            Ok(None) => return Ok(self.interrupted(uri)),
            Err(error) => {
                self.invalidate_check_metadata(uri);
                let message = format!("the Heather prelude failed to check: {error}");
                return self.publish(uri, vec![plain_diagnostic(&message)]);
            }
        };
        elab.set_lint_profile(target_profile);
        elab.set_info_tree(true);
        let errors = elab.check_module_source(&target_mod.name, &target_mod.src);
        if elab.interrupted() {
            return Ok(self.interrupted(uri));
        }
        self.finish_target_check(uri, source, &target_mod.name, elab, errors, import_members)
    }

    fn finish_target_check(
        &mut self,
        uri: &str,
        source: String,
        module_name: &str,
        mut elab: Elaborator,
        errors: Vec<ElabError>,
        import_members: MemberCatalog,
    ) -> Result<(), String> {
        let warnings = elab.take_warnings();
        let import_explanation = if errors.is_empty() {
            Some(elab.last_import_explanation(module_name, &source))
        } else {
            None
        };
        let mut members = import_members;
        if let Some(local) = self.buffer_members.get(uri) {
            members.merge(local);
        }
        let mut diagnostics: Vec<Value> =
            errors.iter().map(|error| error_diagnostic(error, &source)).collect();
        diagnostics.extend(warnings.iter().map(|warning| warning_diagnostic(warning, &source)));
        self.checked.insert(
            uri.to_string(),
            Checked {
                text: source,
                info: elab.take_info(),
                warnings,
                import_explanation,
                members,
            },
        );
        self.publish(uri, diagnostics)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_target_in_cyclic_scc(
        &mut self,
        uri: &str,
        source: String,
        cyclic: &loader::CyclicGraph,
        target_idx: usize,
        scc_pos: usize,
        stdlib_dir: Option<&Path>,
        current_package: &str,
        other_pairs: &[(String, String)],
        dirty_upstream_overlays: &BTreeSet<PathBuf>,
        interrupt: heather_elab::Interrupt,
    ) -> Result<(), String> {
        let lint_profiles: Vec<LintProfile> = cyclic
            .graph
            .modules
            .iter()
            .map(|m| m.lint_profile_with(stdlib_dir))
            .collect();
        let upstream_sccs: Vec<Vec<(&loader::Module, LintProfile)>> = cyclic.sccs[..scc_pos]
            .iter()
            .map(|scc| {
                scc.iter()
                    .map(|&i| (&cyclic.graph.modules[i], lint_profiles[i]))
                    .collect()
            })
            .collect();
        let upstream_pairs: Vec<(String, String)> = upstream_sccs
            .iter()
            .flatten()
            .map(|(m, _)| (m.name.clone(), m.src.clone()))
            .collect();

        let cache_dirs = resolve_cache_dirs(self.root.as_deref());
        let verdict_gate = cache_dirs.first().map(|dir| self.verdicts.fork_for(dir));
        let (mut elab, _) = match self.prefix_for_sccs(
            &upstream_sccs,
            &upstream_pairs,
            current_package,
            verdict_gate,
            interrupt,
        ) {
            Ok(Some(pair)) => pair,
            Ok(None) => return Ok(self.interrupted(uri)),
            Err(error) => {
                self.invalidate_check_metadata(uri);
                let message = format!("the Heather prelude failed to check: {error}");
                return self.publish(uri, vec![plain_diagnostic(&message)]);
            }
        };

        let scc = &cyclic.sccs[scc_pos];
        let target_pos_in_scc = scc
            .iter()
            .position(|&i| i == target_idx)
            .expect("target in scc");
        let scc_specs: Vec<(&str, &str, LintProfile)> = scc
            .iter()
            .map(|&i| {
                let m = &cyclic.graph.modules[i];
                (m.name.as_str(), m.src.as_str(), lint_profiles[i])
            })
            .collect();

        // Allow clean cyclic partners (not dirty in `self.documents` and not
        // the target buffer itself) to replay cached `DeclRecord`s while the
        // target buffer always elaborates fresh.
        let clean_partners: Vec<&str> = scc
            .iter()
            .copied()
            .filter(|&i| i != target_idx && !dirty_upstream_overlays.contains(&cyclic.graph.modules[i].path))
            .map(|i| cyclic.graph.modules[i].name.as_str())
            .collect();
        let partner_bundles = if !clean_partners.is_empty() {
            cache_dirs
                .iter()
                .find_map(|dir| {
                    let loaded = load_cyclic_partner_bundles(dir, &clean_partners);
                    (!loaded.is_empty()).then_some(loaded)
                })
                .unwrap_or_default()
        } else {
            Vec::new()
        };

        elab.set_info_tree(true);
        let mut psi_index = PsiHashIndex::new();
        let outcome = if partner_bundles.is_empty() {
            elab.elab_cyclic_modules_cached(&scc_specs, None, false)
        } else {
            let refs: Vec<_> = partner_bundles.iter().collect();
            let mut prov = IncrementalDeclProvider::from_bundles(refs, &mut psi_index);
            elab.elab_cyclic_modules_cached(&scc_specs, Some(&mut prov), false)
        };
        if elab.interrupted() {
            return Ok(self.interrupted(uri));
        }

        let mut members = MemberCatalog::for_imports(other_pairs, current_package);
        if let Some(local) = self.buffer_members.get(uri) {
            members.merge(local);
        }

        let (warnings, diagnostics) = match outcome {
            Ok(out) => {
                let warns = out.warnings.get(target_pos_in_scc).cloned().unwrap_or_default();
                let diags = warns.iter().map(|w| warning_diagnostic(w, &source)).collect();
                (warns, diags)
            }
            Err((fail_pos, err)) => {
                let _ = elab.take_warnings();
                let diags = if fail_pos == target_pos_in_scc {
                    vec![error_diagnostic(&err, &source)]
                } else {
                    let partner_name = scc
                        .get(fail_pos)
                        .map(|&i| cyclic.graph.modules[i].name.as_str())
                        .unwrap_or("cyclic dependency");
                    vec![plain_diagnostic(&format!(
                        "cyclic dependency `{partner_name}` failed to check: {}",
                        err.to_string().trim_end()
                    ))]
                };
                (Vec::new(), diags)
            }
        };

        self.checked.insert(
            uri.to_string(),
            Checked {
                text: source,
                info: elab.take_info(),
                warnings,
                import_explanation: None,
                members,
            },
        );
        self.publish(uri, diagnostics)
    }

    /// Collect in-memory overlays for `target` and any other open buffer whose
    /// contents differ from disk, returning `(overlays, dirty_upstream_paths)`.
    fn collect_overlays(
        &self,
        uri: &str,
        target: &Path,
        source: &str,
    ) -> (HashMap<PathBuf, String>, BTreeSet<PathBuf>) {
        let mut overlays = HashMap::new();
        let mut dirty_upstream = BTreeSet::new();
        overlays.insert(target.to_path_buf(), source.to_string());
        for (other_uri, other_text) in &self.documents {
            if other_uri == uri {
                continue;
            }
            let Some(other_path) = path_from_uri(other_uri).and_then(|p| p.canonicalize().ok())
            else {
                continue;
            };
            if other_path == target {
                continue;
            }
            let matches_disk =
                std::fs::read_to_string(&other_path).ok().as_deref() == Some(other_text.as_str());
            if !matches_disk {
                overlays.insert(other_path.clone(), other_text.clone());
                dirty_upstream.insert(other_path);
            }
        }
        (overlays, dirty_upstream)
    }

    fn load_closure(
        &self,
        target: &Path,
        search: &[PathBuf],
        source: &str,
        overlays: &HashMap<PathBuf, String>,
        dirty_upstream_overlays: &BTreeSet<PathBuf>,
    ) -> Result<LoadedClosure, String> {
        if dirty_upstream_overlays.is_empty() {
            match loader::load_overlay(target, search, source) {
                Ok(modules) => {
                    let target_idx = modules
                        .iter()
                        .position(|m| m.path == target)
                        .ok_or_else(|| "the buffer is not in its own import closure".to_string())?;
                    return Ok(LoadedClosure::Acyclic { modules, target_idx });
                }
                Err(error) if error.code() == "load/import-cycle" => {}
                Err(error) => return Err(error.msg),
            }
        }
        let cyclic =
            loader::load_cyclic_graph_with_overlays(&[target], search, overlays)
                .map_err(|e| e.msg)?;
        if !cyclic.has_cycles() {
            let modules: Vec<loader::Module> = cyclic
                .sccs
                .iter()
                .map(|scc| cyclic.graph.modules[scc[0]].clone())
                .collect();
            let target_idx = modules
                .iter()
                .position(|m| m.path == target)
                .ok_or_else(|| "the buffer is not in its own import closure".to_string())?;
            Ok(LoadedClosure::Acyclic { modules, target_idx })
        } else {
            let target_idx = cyclic
                .graph
                .modules
                .iter()
                .position(|m| m.path == target)
                .ok_or_else(|| "the buffer is not in its own import closure".to_string())?;
            Ok(LoadedClosure::Cyclic { cyclic, target_idx })
        }
    }

    /// Clear stale warnings and import explanations when loading fails before
    /// elaboration, while keeping the last known member catalog for completions.
    fn invalidate_check_metadata(&mut self, uri: &str) {
        if let Some(checked) = self.checked.get_mut(uri) {
            checked.warnings.clear();
            checked.import_explanation = None;
        }
    }

    /// A clone of the elaborator and parsed member catalog after `upstream_sccs`,
    /// from the cache when they are the cached ones. Supports both singleton
    /// modules and multi-module cyclic SCCs. An import's own errors are not
    /// reported here: the buffer's check says what they leave unbound, and
    /// opening the import reports them.
    ///
    /// `None` when an edit interrupted it: a half-built prefix is never kept.
    fn prefix_for_sccs(
        &mut self,
        upstream_sccs: &[Vec<(&loader::Module, LintProfile)>],
        imports: &[(String, String)],
        current_package: &str,
        verdict_gate: Option<Arc<dyn KernelGate>>,
        interrupt: heather_elab::Interrupt,
    ) -> Result<Option<(Elaborator, MemberCatalog)>, ElabError> {
        if let Some(PrefixCache::Full { package, imports: cached, elab, catalog }) = &self.prefix
            && package == current_package
            && cached.as_slice() == imports
        {
            let mut elab = elab.clone();
            if let Some(gate) = verdict_gate {
                elab.set_gate(gate);
            }
            elab.set_interrupt(Some(interrupt));
            return Ok(Some((elab, catalog.clone())));
        }
        let mut elab = Elaborator::with_prelude()?;
        elab.set_kernel_workers(1);
        if let Some(gate) = verdict_gate {
            elab.set_gate(gate);
        }
        elab.set_interrupt(Some(interrupt));
        for scc in upstream_sccs {
            if scc.len() == 1 {
                let (m, profile) = scc[0];
                elab.set_lint_profile(profile);
                let _ = elab.check_module_source(&m.name, &m.src);
                let _ = elab.take_warnings();
            } else {
                let specs: Vec<(&str, &str, LintProfile)> = scc
                    .iter()
                    .map(|(m, profile)| (m.name.as_str(), m.src.as_str(), *profile))
                    .collect();
                let _ = elab.elab_cyclic_modules_with_profiles(&specs);
                let _ = elab.take_warnings();
            }
            if elab.interrupted() {
                return Ok(None);
            }
        }
        let catalog = self
            .prefix
            .as_ref()
            .and_then(|p| p.matching_catalog(current_package, imports))
            .unwrap_or_else(|| MemberCatalog::for_imports(imports, current_package));
        let mut kept = elab.clone();
        kept.set_interrupt(None);
        self.prefix = Some(PrefixCache::Full {
            package: current_package.to_string(),
            imports: imports.to_vec(),
            elab: kept,
            catalog: catalog.clone(),
        });
        Ok(Some((elab, catalog)))
    }

    /// A check an edit interrupted: nothing is published or kept, and the
    /// buffer is checked again after the batch that edit arrives in (if the
    /// edit was to another buffer, this one still needs its check).
    fn interrupted(&mut self, uri: &str) {
        if !self.dirty.iter().any(|dirty| dirty == uri) {
            self.dirty.push(uri.to_string());
        }
    }

    fn search_paths(&self, path: &Path) -> Vec<PathBuf> {
        let mut paths = Vec::new();
        let start = path.parent().unwrap_or(path);
        if let Some(project) = heather_cli::project::current(start) {
            let ws = heather_cli::config::workspace(start);
            for candidate in project.search_roots(start, ws.as_ref()) {
                if !paths.contains(&candidate) {
                    paths.push(candidate);
                }
            }
        }
        if let Some(root) = &self.root {
            // Not the root itself: the loader also searches below every
            // search directory, and below a workspace root lie build trees
            // and scratch copies of the library (docs/language/modules-design.md §3.2).
            for candidate in [root.join("lib/std"), root.join("lib")] {
                if candidate.is_dir() && !paths.contains(&candidate) {
                    paths.push(candidate);
                }
            }
        }
        if let Some(found) = heather_cli::toolchain::discover_lib_root(start, true) {
            for candidate in heather_cli::toolchain::lib_search_roots(&found.root) {
                if !paths.contains(&candidate) {
                    paths.push(candidate);
                }
            }
        }
        if let Some(parent) = path.parent()
            && !paths.iter().any(|candidate| candidate == parent)
        {
            paths.push(parent.to_path_buf());
        }
        paths
    }

    fn stdlib_dir(&self) -> Option<PathBuf> {
        self.root
            .as_ref()
            .and_then(|root| root.join(loader::STDLIB_DIR).canonicalize().ok())
            .or_else(|| {
                let cwd = std::env::current_dir().unwrap_or_default();
                heather_cli::toolchain::stdlib_dir(&cwd)
            })
    }

    fn workspace_symbols(&self, query: &str) -> Vec<Value> {
        let query = query.to_lowercase();
        let mut out = Vec::new();
        for (uri, source) in &self.documents {
            let module = module_name(uri);
            let Ok(file) = parse_file(source) else { continue };
            for symbol in item_symbols(source, &file.items) {
                let name = symbol.get("name").and_then(Value::as_str).unwrap_or_default();
                let qualified = format!("{module}::{name}");
                if !query.is_empty() && !qualified.to_lowercase().contains(&query) {
                    continue;
                }
                out.push(json!({
                    "name": qualified,
                    "kind": symbol.get("kind").cloned().unwrap_or(json!(13)),
                    "location": {
                        "uri": uri,
                        "range": symbol.get("selectionRange").cloned().unwrap_or_else(zero_range)
                    }
                }));
            }
        }
        out.sort_by(|a, b| {
            a.get("name").and_then(Value::as_str).cmp(&b.get("name").and_then(Value::as_str))
        });
        out
    }

    fn respond(&mut self, id: Value, result: Value) -> Result<(), String> {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "result": result }))
    }

    fn error(&mut self, id: Value, code: i64, message: &str) -> Result<(), String> {
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": code, "message": message }
        }))
    }

    fn publish(&mut self, uri: &str, diagnostics: Vec<Value>) -> Result<(), String> {
        self.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": { "uri": uri, "diagnostics": diagnostics }
        }))
    }

    fn send(&mut self, value: &Value) -> Result<(), String> {
        let body = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        write!(self.output, "Content-Length: {}\r\n\r\n", body.len()).map_err(|e| e.to_string())?;
        self.output.write_all(&body).map_err(|e| e.to_string())?;
        self.output.flush().map_err(|e| e.to_string())
    }
}

/// The byte of `source` at an LSP position (a 0-based line and a UTF-16
/// column), clamped to the line's end and the source's.
fn byte_at(source: &str, line: usize, character: usize) -> usize {
    let line_start = if line == 0 {
        0
    } else {
        match source.match_indices('\n').nth(line - 1) {
            Some((newline, _)) => newline + 1,
            None => return source.len(),
        }
    };
    let mut units = 0;
    for (offset, c) in source[line_start..].char_indices() {
        if c == '\n' || units + c.len_utf16() > character {
            return line_start + offset;
        }
        units += c.len_utf16();
    }
    source.len()
}

/// Hover: import explanation on `import …;` statements, else the type of the
/// innermost expression at `at`, then the goal there, as Markdown. Most
/// editors have no infoview, so the goal rides along where they will show it.
fn hover(checked: &Checked, at: usize) -> Value {
    if let Some(import_hover) = import_hover::hover_import(checked, at) {
        return import_hover;
    }
    let mut sections = Vec::new();
    let mut range = None;
    if let Some(typed) = heather_elab::type_at(&checked.info, at) {
        let mut lines = Vec::new();
        if let Some(inferred) = typed.inferred {
            lines.push(inferred.to_string());
        }
        if let Some(expected) = typed.expected
            && Some(expected) != typed.inferred
        {
            lines.push(if typed.inferred.is_some() { format!("expected: {expected}") } else { expected.to_string() });
        }
        if !lines.is_empty() {
            sections.push(format!("```heather\n{}\n```", lines.join("\n")));
            range = Some(range_of(&checked.text, typed.span));
        }
    }
    if let Some(goal) = heather_elab::goal_at(&checked.info, at) {
        sections.push(format!("Goal:\n```heather\n{}\n```", goal_text(goal.context, goal.goal)));
    }
    if sections.is_empty() {
        return Value::Null;
    }
    let mut answer = json!({ "contents": { "kind": "markdown", "value": sections.join("\n\n---\n\n") } });
    if let Some(range) = range {
        answer["range"] = range;
    }
    answer
}

/// `heather/goal`: the goal at `at` as data, `{ goal, context: [{ name,
/// type }], range, rendered }`, or `null` outside every checked expression.
fn goal(checked: &Checked, at: usize) -> Value {
    let Some(goal) = heather_elab::goal_at(&checked.info, at) else { return Value::Null };
    json!({
        "goal": goal.goal,
        "context": goal.context.iter().map(|(name, ty)| json!({ "name": name, "type": ty })).collect::<Vec<_>>(),
        "range": range_of(&checked.text, goal.span),
        "rendered": goal_text(goal.context, goal.goal),
    })
}

/// A goal as a person reads it: the hypotheses, then `⊢` and the goal.
fn goal_text(context: &[(String, String)], goal: &str) -> String {
    let mut text: String = context.iter().map(|(name, ty)| format!("{name} : {ty}\n")).collect();
    text.push_str("⊢ ");
    text.push_str(goal);
    text
}

/// An exact range (an empty span stays empty), unlike [`range`]'s
/// diagnostic one, which widens an empty span to a character.
fn range_of(source: &str, span: Span) -> Value {
    json!({ "start": position(source, span.start), "end": position(source, span.end.max(span.start)) })
}

fn read_message(input: &mut impl BufRead) -> Result<Option<Value>, String> {
    let mut length = None;
    loop {
        let mut line = String::new();
        let read = input.read_line(&mut line).map_err(|e| e.to_string())?;
        if read == 0 {
            return Ok(None);
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length:") {
            length = Some(value.trim().parse::<usize>().map_err(|e| e.to_string())?);
        }
    }
    let length = length.ok_or("missing Content-Length header")?;
    let mut body = vec![0; length];
    input.read_exact(&mut body).map_err(|e| e.to_string())?;
    serde_json::from_slice(&body).map(Some).map_err(|e| e.to_string())
}

fn pointer_str<'a>(message: &'a Value, pointer: &str) -> Option<&'a str> {
    message.pointer(pointer).and_then(Value::as_str)
}

fn error_span(error: &ElabError) -> Span {
    match error {
        ElabError::Parse(error) => error.span,
        ElabError::Elab { span, .. }
        | ElabError::Kernel { span, .. }
        | ElabError::Resolution { span, .. }
        | ElabError::ArgSlotEscape { span } => *span,
        ElabError::UnsolvedGoals { goals, .. } => {
            goals.first().map(|goal| goal.span).unwrap_or(Span { start: 0, end: 0 })
        }
    }
}

fn error_diagnostic(error: &ElabError, source: &str) -> Value {
    json!({
        "range": range(source, error_span(error)),
        "severity": 1,
        "code": error.code(),
        "source": "heather",
        "message": error.to_string().trim_end()
    })
}

fn warning_diagnostic(warning: &Warning, source: &str) -> Value {
    json!({
        "range": range(source, warning.span),
        "severity": 2,
        "code": warning.code(),
        "source": "heather",
        "message": warning.msg
    })
}

fn plain_diagnostic(message: &str) -> Value {
    json!({
        "range": zero_range(),
        "severity": 1,
        "source": "heather",
        "message": message
    })
}

fn zero_range() -> Value {
    json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 0, "character": 0 }
    })
}

fn range(source: &str, span: Span) -> Value {
    json!({
        "start": position(source, span.start),
        "end": position(source, span.end.max(span.start + usize::from(span.start < source.len())))
    })
}

/// LSP columns are UTF-16 code units, while compiler spans are UTF-8 bytes.
fn position(source: &str, byte: usize) -> Value {
    let byte = floor_char_boundary(source, byte.min(source.len()));
    let before = &source[..byte];
    let line = before.bytes().filter(|byte| *byte == b'\n').count();
    let line_start = before.rfind('\n').map_or(0, |newline| newline + 1);
    let character = source[line_start..byte].encode_utf16().count();
    json!({ "line": line, "character": character })
}

fn floor_char_boundary(source: &str, mut byte: usize) -> usize {
    while byte > 0 && !source.is_char_boundary(byte) {
        byte -= 1;
    }
    byte
}

fn document_symbols(uri: &str, source: &str) -> Vec<Value> {
    let Ok(file) = parse_file(source) else { return Vec::new() };
    let children = item_symbols(source, &file.items);
    let whole = range(source, Span { start: 0, end: source.len() });
    vec![json!({
        "name": module_name(uri),
        "detail": "Heather module",
        "kind": 3,
        "range": whole,
        "selectionRange": range(source, Span { start: 0, end: source.len().min(1) }),
        "children": children
    })]
}

fn item_symbols(source: &str, items: &[Item]) -> Vec<Value> {
    items.iter().map(|item| match item {
        Item::Decl(decl) => decl_symbol(source, decl),
        Item::Inductive(inductive) => inductive_symbol(source, inductive),
        Item::Class(class) => {
            let children = class.fields.iter().filter_map(|field| {
                field.name.as_ref().map(|name| symbol(source, name, 8, field.span, Vec::new()))
            }).collect();
            symbol(source, &class.name, 5, class.span, children)
        }
        Item::Instance(instance) => {
            let children = match &instance.body {
                InstanceBody::Block(decls) => decls.iter().map(|decl| decl_symbol(source, decl)).collect(),
                InstanceBody::Literal(fields) => fields.iter().map(|field| {
                    symbol(source, &field.name, 8, field.span, Vec::new())
                }).collect(),
            };
            symbol(source, &format!("instance {}", instance.class.name), 11, instance.span, children)
        }
        Item::Designation(designation) => {
            symbol(source, &format!("designation {}", designation.symbol), 14, designation.span, Vec::new())
        }
        Item::Datarepr(datarepr) => {
            let children = match &datarepr.body {
                DatareprBody::Fields(fields) => fields.iter().map(|field| {
                    symbol(source, &field.name, 8, field.span, Vec::new())
                }).collect(),
                DatareprBody::Mint(_) => Vec::new(),
            };
            symbol(source, &datarepr.name, 23, datarepr.span, children)
        }
        Item::Impl(implementation) => {
            let name = format!("impl {} for {}", implementation.op, implementation.repr);
            symbol(source, &name, 12, implementation.span, Vec::new())
        }
        Item::Import(import) => {
            symbol(source, &format!("import {}", import.module), 2, import.span, Vec::new())
        }
        Item::Generate(generate) => {
            let written = source.get(generate.generator.span.start..generate.generator.span.end).unwrap_or("…");
            symbol(source, &format!("generate {written}"), 12, generate.span, Vec::new())
        }
        Item::Prefixed(prefixed) => decl_symbol(source, &prefixed.decl),
        Item::PrefixedRecord(prefixed) => inductive_symbol(source, &prefixed.record),
        Item::UseInstance(use_inst) => {
            symbol(source, &format!("use instance {}", use_inst.target), 11, use_inst.span, Vec::new())
        }
    }).collect()
}

fn inductive_symbol(source: &str, inductive: &InductiveDecl) -> Value {
    let children = inductive.ctors.iter().map(|ctor| {
        symbol(source, &ctor.name, 9, ctor.span, Vec::new())
    }).collect();
    symbol(source, &inductive.name, if inductive.is_record { 23 } else { 10 }, inductive.span, children)
}

fn decl_symbol(source: &str, decl: &Decl) -> Value {
    let kind = match decl.kind {
        // A `def` is a constant.
        DeclKind::Fn if decl.value => 14,
        DeclKind::Fn | DeclKind::Theorem => 12,
        DeclKind::Axiom => 13,
    };
    symbol(source, &decl.name, kind, decl.span, Vec::new())
}

fn symbol(source: &str, name: &str, kind: u8, span: Span, children: Vec<Value>) -> Value {
    let selection = name_span(source, span, name).unwrap_or(span);
    let mut value = json!({
        "name": name,
        "kind": kind,
        "range": range(source, span),
        "selectionRange": range(source, selection)
    });
    if !children.is_empty() {
        value.as_object_mut().expect("symbol object").insert("children".into(), Value::Array(children));
    }
    value
}

fn name_span(source: &str, span: Span, name: &str) -> Option<Span> {
    let start = floor_char_boundary(source, span.start.min(source.len()));
    let end = floor_char_boundary(source, span.end.min(source.len()));
    let needle = name
        .strip_prefix("instance ")
        .or_else(|| name.strip_prefix("import "))
        .unwrap_or(name);
    source[start..end].find(needle).map(|offset| Span {
        start: start + offset,
        end: start + offset + needle.len(),
    })
}

fn module_name(uri: &str) -> String {
    path_from_uri(uri)
        .and_then(|path| {
            loader::module_name(&path)
                .ok()
                .or_else(|| path.file_stem().map(|stem| stem.to_string_lossy().into_owned()))
        })
        .unwrap_or_else(|| "module".into())
}

fn path_from_uri(uri: &str) -> Option<PathBuf> {
    let encoded = uri.strip_prefix("file://")?;
    let bytes = encoded.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let high = hex(bytes[i + 1])?;
            let low = hex(bytes[i + 2])?;
            decoded.push(high * 16 + low);
            i += 3;
        } else {
            decoded.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(decoded).ok().map(PathBuf::from)
}

fn hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_use_utf16_columns() {
        assert_eq!(position("a🙂b", 5), json!({ "line": 0, "character": 3 }));
        assert_eq!(position("x\nλy", 4), json!({ "line": 1, "character": 1 }));
    }

    #[test]
    fn symbols_are_nested_below_the_module() {
        let symbols = document_symbols(
            "file:///tmp/math.hthr",
            "fn zero() -> Nat { 0 }\ninductive Bit { O, I }",
        );
        assert_eq!(symbols[0]["name"], "math");
        assert_eq!(symbols[0]["children"][0]["name"], "zero");
        assert_eq!(symbols[0]["children"][1]["children"][1]["name"], "I");
    }

    #[test]
    fn lsp_positions_name_bytes() {
        let source = "a🙂b\nλx\n";
        assert_eq!(byte_at(source, 0, 3), 5);
        assert_eq!(byte_at(source, 1, 1), 9);
        // Past a line's end: the line's end; past the last line: the end.
        assert_eq!(byte_at(source, 0, 99), 6);
        assert_eq!(byte_at(source, 9, 0), source.len());
    }

    #[test]
    fn a_goal_reads_as_hypotheses_then_the_turnstile() {
        let context = [("x".to_string(), "Nat".to_string())];
        assert_eq!(goal_text(&context, "x = x"), "x : Nat\n⊢ x = x");
    }

    #[test]
    fn file_uris_decode_spaces_and_unicode() {
        assert_eq!(path_from_uri("file:///tmp/a%20b/%CE%BB.hthr"), Some(PathBuf::from("/tmp/a b/λ.hthr")));
    }
}
