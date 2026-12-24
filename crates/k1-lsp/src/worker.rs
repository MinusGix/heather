//! LSP worker: reads JSON-RPC messages on a background thread, coalesces bursts
//! of edits, cancels out-of-date checks immediately when a newer edit arrives,
//! and checks open buffers incrementally via `EditorSession`.
use crate::Resolver;
use crate::actions::{code_actions, format_document};
use crate::complete::complete;
use crate::hover::{goal_response, hover_response};
use crate::nav::{DeclEntry, collect_decls, definition, document_symbols, extract_workspace_roots, references, workspace_symbols};
use crate::protocol::{byte_at, hex_decode_32, hex_encode, path_from_uri, range, read_message, write_message};
use heather_k1_modules::Hash;
use heather_k1_modules::editor::{CheckControl, Diagnostic, EditorSession, Severity};
use heather_syntax_v2::{Span, parse_file};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufReader, BufWriter};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

pub struct WorkerConfig {
    pub supervised: bool,
    pub timeout_ms: u64,
}

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new() -> io::Result<Self> {
        let base = std::env::temp_dir();
        let pid = std::process::id();
        for attempt in 0..1000u32 {
            let dir = base.join(format!("heather-lsp-cache-{pid}-{attempt}"));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, "cannot allocate scratch cache"))
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run(resolver: &dyn Resolver, config: WorkerConfig) -> Result<(), String> {
    let scratch = ScratchDir::new().map_err(|e| format!("cannot create LSP cache: {e}"))?;
    let superseded = Arc::new(AtomicBool::new(false));
    let reader_flag = superseded.clone();
    let (tx, rx) = mpsc::channel::<io::Result<Option<Value>>>();
    let reader_handle = thread::spawn(move || {
        let stdin = io::stdin();
        let mut reader = BufReader::new(stdin.lock());
        loop {
            match read_message(&mut reader) {
                Ok(Some(msg)) => {
                    if matches!(
                        msg.get("method").and_then(Value::as_str),
                        Some("textDocument/didChange" | "textDocument/didClose" | "shutdown" | "exit")
                    ) {
                        reader_flag.store(true, Relaxed);
                    }
                    if tx.send(Ok(Some(msg))).is_err() {
                        break;
                    }
                }
                Ok(None) => {
                    reader_flag.store(true, Relaxed);
                    let _ = tx.send(Ok(None));
                    break;
                }
                Err(e) => {
                    reader_flag.store(true, Relaxed);
                    let _ = tx.send(Err(e));
                    break;
                }
            }
        }
    });

    let stdout = io::stdout();
    let mut server = Worker {
        output: BufWriter::new(stdout.lock()),
        resolver,
        scratch_cache: scratch.0.clone(),
        supervised: config.supervised,
        decl_timeout: (config.timeout_ms > 0).then(|| Duration::from_millis(config.timeout_ms)),
        superseded,
        documents: BTreeMap::new(),
        paths: BTreeMap::new(),
        sessions: BTreeMap::new(),
        direct_imports: BTreeMap::new(),
        last_good_decls: BTreeMap::new(),
        unused_imports: BTreeMap::new(),
        skip: BTreeMap::new(),
        workspace_roots: Vec::new(),
        dirty: Vec::new(),
        shutdown: false,
        exited: false,
    };

    loop {
        let first = match rx.recv() {
            Ok(Ok(Some(msg))) => msg,
            Ok(Ok(None)) | Err(_) => break,
            Ok(Err(e)) => return Err(format!("read error: {e}")),
        };
        // Clear superseded BEFORE draining the batch so any edit arriving after
        // the drain sets it back to true and cancels the check we are about to run.
        server.superseded.store(false, Relaxed);
        let mut batch = vec![first];
        while let Ok(item) = rx.try_recv() {
            match item {
                Ok(Some(msg)) => batch.push(msg),
                Ok(None) => {
                    server.exited = true;
                    break;
                }
                Err(e) => return Err(format!("read error: {e}")),
            }
        }

        for msg in batch {
            server.handle(msg).map_err(|e| format!("write error: {e}"))?;
            if server.exited {
                break;
            }
        }
        if server.exited {
            break;
        }
        server.flush_dirty().map_err(|e| format!("write error: {e}"))?;
    }

    drop(reader_handle);
    Ok(())
}

struct Worker<'a, W: io::Write> {
    output: BufWriter<W>,
    resolver: &'a dyn Resolver,
    scratch_cache: PathBuf,
    supervised: bool,
    decl_timeout: Option<Duration>,
    superseded: Arc<AtomicBool>,
    documents: BTreeMap<String, String>,
    paths: BTreeMap<String, PathBuf>,
    sessions: BTreeMap<String, EditorSession>,
    direct_imports: BTreeMap<String, Vec<PathBuf>>,
    last_good_decls: BTreeMap<String, Vec<DeclEntry>>,
    unused_imports: BTreeMap<String, Vec<(String, Span)>>,
    skip: BTreeMap<String, BTreeSet<Hash>>,
    workspace_roots: Vec<PathBuf>,
    dirty: Vec<String>,
    shutdown: bool,
    exited: bool,
}

impl<W: io::Write> Worker<'_, W> {
    fn send(&mut self, msg: Value) -> io::Result<()> {
        write_message(&mut self.output, &msg)
    }

    fn mark_dirty(&mut self, uri: &str) {
        if !self.dirty.iter().any(|u| u == uri) {
            self.dirty.push(uri.to_owned());
        }
    }

    fn mark_importers_dirty(&mut self, changed_path: &Path) {
        let affected: Vec<String> = self
            .direct_imports
            .iter()
            .filter(|(_, deps)| deps.iter().any(|p| p == changed_path))
            .map(|(uri, _)| uri.clone())
            .collect();
        for uri in affected {
            self.mark_dirty(&uri);
        }
    }

    fn handle(&mut self, msg: Value) -> io::Result<()> {
        let method = msg.get("method").and_then(Value::as_str);
        let id = msg.get("id").cloned();
        match (method, id) {
            (Some("initialize"), Some(id)) => {
                if let Some(params) = msg.get("params") {
                    self.workspace_roots = extract_workspace_roots(params);
                }
                self.send(json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "capabilities": {
                            "textDocumentSync": {
                                "openClose": true,
                                "change": 1,
                                "save": { "includeText": false }
                            },
                            "hoverProvider": true,
                            "definitionProvider": true,
                            "referencesProvider": true,
                            "documentSymbolProvider": true,
                            "workspaceSymbolProvider": true,
                            "completionProvider": {
                                "triggerCharacters": [".", ":"]
                            },
                            "documentFormattingProvider": true,
                            "codeActionProvider": {
                                "codeActionKinds": ["quickfix"]
                            },
                            "experimental": {
                                "goalProvider": "heather/goal"
                            }
                        },
                        "serverInfo": {
                            "name": "heather",
                            "version": env!("CARGO_PKG_VERSION")
                        }
                    }
                }))?;
            }
            (Some("shutdown"), Some(id)) => {
                self.shutdown = true;
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }))?;
            }
            (Some("exit"), None) => {
                self.exited = true;
            }
            (Some("initialized"), None) => {}
            (Some("textDocument/didOpen"), None) => {
                if let Some(td) = msg.pointer("/params/textDocument")
                    && let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(Value::as_str),
                        td.get("text").and_then(Value::as_str),
                    )
                {
                    let uri = uri.to_owned();
                    if let Some(path) = canonical_or_raw(&uri) {
                        self.paths.insert(uri.clone(), path.clone());
                        self.mark_importers_dirty(&path);
                    }
                    self.documents.insert(uri.clone(), text.to_owned());
                    self.sessions.entry(uri.clone()).or_default();
                    self.mark_dirty(&uri);
                }
            }
            (Some("textDocument/didChange"), None) => {
                if let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str)
                    && let Some(changes) = msg.pointer("/params/contentChanges").and_then(Value::as_array)
                    && let Some(last) = changes.last()
                    && let Some(text) = last.get("text").and_then(Value::as_str)
                {
                    let uri = uri.to_owned();
                    self.documents.insert(uri.clone(), text.to_owned());
                    self.mark_dirty(&uri);
                    if let Some(path) = self.paths.get(&uri).cloned() {
                        self.mark_importers_dirty(&path);
                    }
                }
            }
            (Some("textDocument/didSave"), None) => {
                if let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) {
                    if let Some(text) = msg.pointer("/params/text").and_then(Value::as_str) {
                        self.documents.insert(uri.to_owned(), text.to_owned());
                    }
                    self.mark_dirty(uri);
                    if let Some(path) = self.paths.get(uri).cloned() {
                        self.mark_importers_dirty(&path);
                    }
                }
            }
            (Some("textDocument/didClose"), None) => {
                if let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) {
                    self.documents.remove(uri);
                    self.sessions.remove(uri);
                    self.direct_imports.remove(uri);
                    self.last_good_decls.remove(uri);
                    self.unused_imports.remove(uri);
                    let closed_path = self.paths.remove(uri);
                    self.dirty.retain(|u| u != uri);
                    self.publish_diagnostics(uri, "", &[], &[])?;
                    if let Some(path) = closed_path {
                        self.mark_importers_dirty(&path);
                    }
                }
            }
            (Some("heather/internal/skip"), None) => {
                if let (Some(uri), Some(hash_hex)) = (
                    msg.pointer("/params/uri").and_then(Value::as_str),
                    msg.pointer("/params/hash").and_then(Value::as_str),
                ) && let Some(hash) = hex_decode_32(hash_hex)
                {
                    self.skip.entry(uri.to_owned()).or_default().insert(hash);
                }
            }
            (Some("textDocument/hover"), Some(id)) => {
                // Ensure the document's latest edits in this batch are checked first.
                self.flush_dirty()?;
                let result = self.handle_hover(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("heather/goal"), Some(id)) => {
                self.flush_dirty()?;
                let result = self.handle_goal(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/documentSymbol"), Some(id)) => {
                let result = self.handle_document_symbol(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("workspace/symbol"), Some(id)) => {
                let result = self.handle_workspace_symbol(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/definition"), Some(id)) => {
                self.flush_dirty()?;
                let result = self.handle_definition(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/references"), Some(id)) => {
                self.flush_dirty()?;
                let result = self.handle_references(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/completion"), Some(id)) => {
                let result = self.handle_completion(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/formatting"), Some(id)) => {
                let result = self.handle_formatting(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some("textDocument/codeAction"), Some(id)) => {
                self.flush_dirty()?;
                let result = self.handle_code_action(&msg);
                self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))?;
            }
            (Some(_), Some(id)) => {
                self.send(json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": { "code": -32601, "message": "method not supported" }
                }))?;
            }
            _ => {}
        }
        Ok(())
    }

    fn flush_dirty(&mut self) -> io::Result<()> {
        let dirty = std::mem::take(&mut self.dirty);
        if dirty.is_empty() {
            return Ok(());
        }
        let overlays: BTreeMap<PathBuf, String> = self
            .documents
            .iter()
            .filter_map(|(uri, text)| Some((self.paths.get(uri)?.clone(), text.clone())))
            .collect();
        let control = CheckControl {
            superseded: self.superseded.clone(),
            decl_timeout: self.decl_timeout,
        };

        let mut iter = dirty.into_iter();
        while let Some(uri) = iter.next() {
            if self.superseded.load(Relaxed) {
                self.mark_dirty(&uri);
                for rest in iter {
                    self.mark_dirty(&rest);
                }
                break;
            }
            let Some(text) = self.documents.get(&uri).cloned() else { continue };
            let Some(path) = self.paths.get(&uri).cloned() else { continue };
            let (roots, project_cache) = match self.resolver.resolve(&path) {
                Ok(r) => r,
                Err(msg) => {
                    let diag = Diagnostic {
                        span: heather_syntax_v2::Span { start: 0, end: 0 },
                        severity: Severity::Error,
                        message: msg,
                    };
                    self.publish_diagnostics(&uri, &text, &[diag], &[])?;
                    continue;
                }
            };
            let cache_dir = project_cache.as_deref().unwrap_or(&self.scratch_cache);
            let skip = self.skip.get(&uri).cloned().unwrap_or_default();
            let supervised = self.supervised;
            let uri_ref = uri.as_str();
            let mut notify_err: Option<io::Error> = None;
            let session = self.sessions.entry(uri.clone()).or_default();
            let result = session.check(
                cache_dir,
                &path,
                &text,
                &roots,
                &overlays,
                &skip,
                &control,
                &mut |notice| {
                    if supervised && notify_err.is_none() {
                        let msg = json!({
                            "jsonrpc": "2.0",
                            "method": "heather/internal/checking",
                            "params": {
                                "uri": uri_ref,
                                "hash": hex_encode(&notice.hash),
                                "name": notice.name,
                                "start": notice.span.start,
                                "end": notice.span.end,
                            }
                        });
                        if let Err(e) = write_message(&mut self.output, &msg) {
                            notify_err = Some(e);
                        }
                    }
                },
            );
            if let Some(e) = notify_err {
                return Err(e);
            }
            if supervised {
                self.send(json!({
                    "jsonrpc": "2.0",
                    "method": "heather/internal/idle",
                    "params": { "uri": uri_ref }
                }))?;
            }
            if result.cancelled {
                // Out-of-date edit arrived mid-check: re-queue remaining URIs
                // and let the next batch take over immediately without emitting
                // stale diagnostics.
                for rest in iter {
                    self.mark_dirty(&rest);
                }
                break;
            }
            if parse_file(&text).errors.is_empty() {
                self.last_good_decls.insert(uri.clone(), collect_decls(&text));
            }
            self.direct_imports.insert(uri.clone(), result.direct_imports);
            self.unused_imports.insert(uri.clone(), result.unused_imports.clone());
            self.publish_diagnostics(&uri, &text, &result.diagnostics, &result.unused_imports)?;
        }
        Ok(())
    }

    fn handle_hover(&mut self, msg: &Value) -> Value {
        let Some((uri, pos)) = position_params(msg) else { return Value::Null };
        let Some(text) = self.documents.get(&uri).cloned() else { return Value::Null };
        let byte = byte_at(&text, pos.0, pos.1) as u32;
        let Some(session) = self.sessions.get_mut(&uri) else { return Value::Null };
        let imports = session.direct_import_targets();
        let items = session.info_at(&text, byte).to_vec();
        let upstream = session.upstream_sources();
        hover_response(&text, &items, upstream, &imports, byte)
    }

    fn handle_goal(&mut self, msg: &Value) -> Value {
        let Some((uri, pos)) = position_params(msg) else { return Value::Null };
        let Some(text) = self.documents.get(&uri).cloned() else { return Value::Null };
        let byte = byte_at(&text, pos.0, pos.1) as u32;
        let Some(session) = self.sessions.get_mut(&uri) else { return Value::Null };
        let items = session.info_at(&text, byte);
        goal_response(&text, items, byte)
    }

    fn open_docs_by_path(&self) -> BTreeMap<PathBuf, String> {
        self.documents
            .iter()
            .filter_map(|(uri, text)| Some((self.paths.get(uri)?.clone(), text.clone())))
            .collect()
    }

    fn effective_workspace_roots(&self, fallback_file: Option<&Path>) -> Vec<PathBuf> {
        if !self.workspace_roots.is_empty() {
            return self.workspace_roots.clone();
        }
        fallback_file
            .and_then(Path::parent)
            .map(|p| vec![p.to_path_buf()])
            .unwrap_or_default()
    }

    fn handle_document_symbol(&self, msg: &Value) -> Value {
        let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) else {
            return json!([]);
        };
        let Some(text) = self.documents.get(uri) else {
            return json!([]);
        };
        Value::Array(document_symbols(text))
    }

    fn handle_workspace_symbol(&self, msg: &Value) -> Value {
        let query = msg.pointer("/params/query").and_then(Value::as_str).unwrap_or("");
        let open_docs = self.open_docs_by_path();
        let fallback = open_docs.keys().next().map(PathBuf::as_path);
        let roots = self.effective_workspace_roots(fallback);
        Value::Array(workspace_symbols(query, &open_docs, &roots))
    }

    fn handle_definition(&mut self, msg: &Value) -> Value {
        let Some((uri, pos)) = position_params(msg) else { return Value::Null };
        let Some(text) = self.documents.get(&uri).cloned() else { return Value::Null };
        let Some(path) = self.paths.get(&uri).cloned() else { return Value::Null };
        let byte = byte_at(&text, pos.0, pos.1) as u32;
        let Some(session) = self.sessions.get_mut(&uri) else { return Value::Null };
        let imports = session.direct_import_targets();
        let items = session.info_at(&text, byte).to_vec();
        let upstream = session.upstream_sources();
        definition(&path, &text, byte, &items, upstream, &imports)
    }

    fn handle_references(&mut self, msg: &Value) -> Value {
        let Some((uri, pos)) = position_params(msg) else { return json!([]) };
        let Some(text) = self.documents.get(&uri).cloned() else { return json!([]) };
        let Some(path) = self.paths.get(&uri).cloned() else { return json!([]) };
        let include_decl = msg
            .pointer("/params/context/includeDeclaration")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let byte = byte_at(&text, pos.0, pos.1) as u32;
        let open_docs = self.open_docs_by_path();
        let roots = self.effective_workspace_roots(Some(&path));
        let Some(session) = self.sessions.get_mut(&uri) else { return json!([]) };
        let imports = session.direct_import_targets();
        let items = session.info_at(&text, byte).to_vec();
        let upstream = session.upstream_sources();
        Value::Array(references(
            &path,
            &text,
            byte,
            include_decl,
            &items,
            upstream,
            &imports,
            &open_docs,
            &roots,
        ))
    }

    fn handle_completion(&mut self, msg: &Value) -> Value {
        let Some((uri, pos)) = position_params(msg) else { return json!([]) };
        let Some(text) = self.documents.get(&uri).cloned() else { return json!([]) };
        let Some(path) = self.paths.get(&uri).cloned() else { return json!([]) };
        let byte = byte_at(&text, pos.0, pos.1) as u32;
        let open_docs = self.open_docs_by_path();
        let roots = self.effective_workspace_roots(Some(&path));
        let lib_dir = self.resolver.library_dir();
        let last_good = self.last_good_decls.get(&uri).cloned().unwrap_or_default();
        let (items, upstream) = match self.sessions.get_mut(&uri) {
            Some(session) => {
                let items = session.info_at(&text, byte).to_vec();
                let upstream: Vec<_> = session
                    .upstream_sources()
                    .iter()
                    .map(|s| heather_k1_modules::files::Source {
                        path: s.path.clone(),
                        text: s.text.clone(),
                        name: s.name.clone(),
                        imports: s.imports.clone(),
                    })
                    .collect();
                (items, upstream)
            }
            None => (Vec::new(), Vec::new()),
        };
        Value::Array(complete(
            &path,
            &text,
            byte,
            &items,
            &last_good,
            &upstream,
            &open_docs,
            &roots,
            lib_dir.as_deref(),
        ))
    }

    fn handle_formatting(&self, msg: &Value) -> Value {
        let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) else {
            return json!([]);
        };
        let Some(text) = self.documents.get(uri) else {
            return json!([]);
        };
        Value::Array(format_document(text))
    }

    fn handle_code_action(&self, msg: &Value) -> Value {
        let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) else {
            return json!([]);
        };
        let Some(text) = self.documents.get(uri) else {
            return json!([]);
        };
        let Some(unused) = self.unused_imports.get(uri) else {
            return json!([]);
        };
        let start_line = msg.pointer("/params/range/start/line").and_then(Value::as_u64).unwrap_or(0) as u32;
        let start_char = msg.pointer("/params/range/start/character").and_then(Value::as_u64).unwrap_or(0) as u32;
        let end_line = msg.pointer("/params/range/end/line").and_then(Value::as_u64).unwrap_or(start_line as u64) as u32;
        let end_char = msg.pointer("/params/range/end/character").and_then(Value::as_u64).unwrap_or(start_char as u64) as u32;
        let req_start = byte_at(text, start_line, start_char) as u32;
        let req_end = byte_at(text, end_line, end_char) as u32;
        Value::Array(code_actions(uri, text, req_start, req_end, unused))
    }

    fn publish_diagnostics(
        &mut self,
        uri: &str,
        text: &str,
        diags: &[Diagnostic],
        unused_imports: &[(String, Span)],
    ) -> io::Result<()> {
        let mut items: Vec<Value> = diags
            .iter()
            .map(|d| {
                let severity = match d.severity {
                    Severity::Error => 1,
                    Severity::Warning => 2,
                    Severity::Hint => 4,
                };
                json!({
                    "range": range(text, d.span),
                    "severity": severity,
                    "source": "heather",
                    "message": d.message,
                })
            })
            .collect();
        for (name, span) in unused_imports {
            items.push(json!({
                "range": range(text, *span),
                "severity": 2,
                "code": "unused-import",
                "tags": [1],
                "source": "heather",
                "message": format!("unused import `{name}`"),
            }));
        }
        self.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": {
                "uri": uri,
                "diagnostics": items,
            }
        }))
    }
}

fn position_params(msg: &Value) -> Option<(String, (u32, u32))> {
    let uri = msg.pointer("/params/textDocument/uri")?.as_str()?.to_owned();
    let line = msg.pointer("/params/position/line")?.as_u64()? as u32;
    let character = msg.pointer("/params/position/character")?.as_u64()? as u32;
    Some((uri, (line, character)))
}

fn canonical_or_raw(uri: &str) -> Option<PathBuf> {
    let raw = path_from_uri(uri)?;
    if let Ok(canon) = raw.canonicalize() {
        return Some(canon);
    }
    if let (Some(parent), Some(name)) = (raw.parent(), raw.file_name())
        && let Ok(canon_parent) = parent.canonicalize()
    {
        return Some(canon_parent.join(name));
    }
    Some(raw)
}
