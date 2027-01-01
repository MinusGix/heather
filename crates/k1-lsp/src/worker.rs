//! The part of the server that checks files. The main thread only keeps the
//! books: it reads what the editor and the other threads send, and never waits
//! for a check. One thread checks a file, another answers a question.
//!
//! When a newer text makes a check pointless, it is asked to stop. Elaboration
//! does so at once, but one call to the kernel or to the solver runs to its end,
//! which can take seconds. Then nobody waits for it: the next check begins, and
//! what the old one still finds is dropped. So the kernel needs no way to be
//! interrupted, and an unfinished check is never taken for an answer.
use crate::Resolver;
use crate::actions::{add_bound, code_actions, format_document};
use crate::complete::complete;
use crate::hover::{goal_response, hover_response};
use crate::nav::{DeclEntry, View, collect_decls, definition, document_symbols, extract_workspace_roots, prepare_rename, references_with_context, rename, workspace_symbols};
use crate::protocol::{byte_at, hex_decode_32, hex_encode, path_from_uri, range, read_message, write_message};
use heather_k1::nesting;
use heather_k1_modules::Hash;
use heather_k1_modules::editor::{CheckControl, CheckResult, Diagnostic, EditorSession, Severity, Stop};
use heather_syntax_v2::{Span, parse_file};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufReader, BufWriter, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, Scope};
use std::time::{Duration, Instant};

pub struct WorkerConfig {
    pub supervised: bool,
    pub timeout_ms: u64,
    /// Where checked modules are kept for files in no project.
    pub cache: Option<PathBuf>,
}

/// A folder that is there as long as this value.
pub struct ScratchDir(pub PathBuf);

impl ScratchDir {
    pub fn new() -> io::Result<Self> {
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

/// How long a check has to stop by itself.
const PATIENCE: Duration = Duration::from_millis(50);
/// How many abandoned threads may still run.
const ABANDONED: usize = 2;

const CONTENT_MODIFIED: i64 = -32801;
const REQUEST_CANCELLED: i64 = -32800;

enum Event {
    Message(Value),
    /// The editor is gone, or sent something that isn't a message.
    End(Option<io::Error>),
    /// A check comes to a declaration.
    Checking(u64, Value),
    Checked(u64, EditorSession, CheckResult),
    Answered(u64, EditorSession, Result<Value, (i64, String)>),
    Crashed,
}

struct Document {
    path: PathBuf,
    text: Arc<str>,
    /// Which text this is, of all that the server ever had.
    version: u64,
    /// What the editor calls it.
    named: Value,
    session: EditorSession,
    /// The job that `session` comes from.
    from: u64,
    dirty: bool,
    upstream: BTreeSet<PathBuf>,
    unused_imports: Vec<(String, Span)>,
    /// The declarations of the last text without syntax errors.
    last_good: Vec<DeclEntry>,
}

/// Work on a thread of its own.
struct Job {
    number: u64,
    uri: String,
    version: u64,
    /// The request that it answers, if it isn't a check.
    request: Option<Value>,
    stop: Arc<AtomicBool>,
    stopped: Option<Instant>,
    progress: Arc<Mutex<Option<EditorSession>>>,
    /// It is past the imports.
    at_declarations: bool,
}

impl Job {
    fn stop(&mut self) {
        self.stop.store(true, Relaxed);
        self.stopped.get_or_insert_with(Instant::now);
    }
}

pub fn run(resolver: &dyn Resolver, config: WorkerConfig) -> Result<(), String> {
    let mut scratch = None;
    let cache = match config.cache {
        Some(dir) => dir,
        None => scratch.insert(ScratchDir::new().map_err(|e| format!("cannot create LSP cache: {e}"))?).0.clone(),
    };
    let (events, inbox) = mpsc::channel();
    let from_editor = events.clone();
    thread::spawn(move || {
        let mut reader = BufReader::new(io::stdin().lock());
        loop {
            let event = match read_message(&mut reader) {
                Ok(Some(message)) => Event::Message(message),
                Ok(None) => Event::End(None),
                Err(e) => Event::End(Some(e)),
            };
            let last = matches!(event, Event::End(_));
            if from_editor.send(event).is_err() || last { break }
        }
    });
    thread::scope(|scope| -> Result<(), String> {
        let mut server = Worker {
            output: BufWriter::new(io::stdout().lock()),
            resolver,
            cache,
            supervised: config.supervised,
            decl_timeout: (config.timeout_ms > 0).then(|| Duration::from_millis(config.timeout_ms)),
            scope,
            events,
            documents: BTreeMap::new(),
            queue: Vec::new(),
            requests: Vec::new(),
            skip: BTreeMap::new(),
            workspace_roots: Vec::new(),
            can_watch: false,
            check: None,
            answer: None,
            abandoned: Vec::new(),
            jobs: 0,
            texts: 0,
            exited: false,
        };
        let result = server.serve(&inbox);
        // Nobody waits for the threads that still run.
        drop(scratch);
        if let Err(e) = &result { eprintln!("heather lsp: {e}"); }
        let _ = server.output.flush();
        std::process::exit(i32::from(result.is_err()))
    })
}

struct Worker<'scope, 'env, W: Write> {
    output: BufWriter<W>,
    resolver: &'env dyn Resolver,
    cache: PathBuf,
    supervised: bool,
    decl_timeout: Option<Duration>,
    scope: &'scope Scope<'scope, 'env>,
    events: mpsc::Sender<Event>,
    documents: BTreeMap<String, Document>,
    /// Files to check. The last one comes first.
    queue: Vec<String>,
    /// Requests that nobody works on yet.
    requests: Vec<Value>,
    skip: BTreeMap<String, BTreeSet<Hash>>,
    workspace_roots: Vec<PathBuf>,
    /// The editor can tell when a file on the disk changes.
    can_watch: bool,
    check: Option<Job>,
    answer: Option<Job>,
    abandoned: Vec<Job>,
    jobs: u64,
    texts: u64,
    exited: bool,
}

impl<'env, W: Write> Worker<'_, 'env, W> {
    fn serve(&mut self, inbox: &mpsc::Receiver<Event>) -> Result<(), String> {
        let lost = |e: io::Error| format!("write error: {e}");
        while !self.exited {
            let waiting = [&self.check, &self.answer].into_iter().flatten().filter_map(|job| job.stopped).min();
            let next = match waiting.and_then(|since| PATIENCE.checked_sub(since.elapsed())) {
                Some(left) => inbox.recv_timeout(left).ok(),
                None => inbox.recv().ok(),
            };
            // Look at everything that has come before beginning anything.
            for event in next.into_iter().chain(inbox.try_iter()) {
                match event {
                    Event::Message(message) => self.handle(message).map_err(lost)?,
                    Event::End(None) => self.exited = true,
                    Event::End(Some(e)) => return Err(format!("read error: {e}")),
                    Event::Checking(number, notice) => if let Some(job) = self.check.as_mut().filter(|job| job.number == number) {
                        job.at_declarations = true;
                        if self.supervised { self.send(notice).map_err(lost)?; }
                    },
                    Event::Checked(number, session, result) => self.checked(number, session, result).map_err(lost)?,
                    Event::Answered(number, session, value) => self.answered(number, session, value).map_err(lost)?,
                    Event::Crashed => return Err("a check crashed".into()),
                }
                if self.exited { return Ok(()) }
            }
            self.abandon().map_err(lost)?;
            self.begin().map_err(lost)?;
        }
        Ok(())
    }

    fn send(&mut self, message: Value) -> io::Result<()> { write_message(&mut self.output, &message) }

    fn reply(&mut self, id: Value, result: Value) -> io::Result<()> {
        self.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }))
    }

    fn refuse(&mut self, id: Value, code: i64, message: &str) -> io::Result<()> {
        self.send(json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }))
    }

    /// The supervisor watches the time of the declaration that is checked.
    fn idle(&mut self) -> io::Result<()> {
        if !self.supervised { return Ok(()) }
        self.send(json!({ "jsonrpc": "2.0", "method": "heather/internal/idle", "params": {} }))
    }

    // ---- What the editor says

    fn handle(&mut self, message: Value) -> io::Result<()> {
        let method = message.get("method").and_then(Value::as_str).unwrap_or_default();
        let uri = message.pointer("/params/textDocument/uri").and_then(Value::as_str).unwrap_or_default().to_owned();
        if let Some(id) = message.get("id").cloned() {
            return match method {
                "initialize" => {
                    if let Some(params) = message.get("params") { self.workspace_roots = extract_workspace_roots(params); }
                    self.can_watch = message.pointer("/params/capabilities/workspace/didChangeWatchedFiles/dynamicRegistration") == Some(&Value::Bool(true));
                    self.reply(id, capabilities())
                }
                "shutdown" => self.reply(id, Value::Null),
                "textDocument/hover" | "heather/goal" | "textDocument/definition" | "textDocument/references" | "textDocument/prepareRename" | "textDocument/rename" | "textDocument/codeAction"
                | "textDocument/completion" | "textDocument/documentSymbol" | "textDocument/formatting" | "workspace/symbol" => {
                    self.requests.push(message);
                    Ok(())
                }
                // The answer to something that this server asked.
                "" => Ok(()),
                _ => self.refuse(id, -32601, "method not supported"),
            }
        }
        match method {
            "exit" => self.exited = true,
            "initialized" if self.can_watch => {
                let options = json!({ "watchers": [{ "globPattern": "**/*.hthr" }] });
                let id = format!("heather-files-{}", std::process::id());
                let registration = json!({ "id": id, "method": "workspace/didChangeWatchedFiles", "registerOptions": options });
                self.send(json!({ "jsonrpc": "2.0", "id": id, "method": "client/registerCapability", "params": { "registrations": [registration] } }))?;
            }
            "textDocument/didOpen" => if let Some(text) = message.pointer("/params/textDocument/text").and_then(Value::as_str)
                && let Some(path) = canonical_or_raw(&uri)
            {
                self.documents.insert(uri.clone(), Document {
                    path, text: text.into(), version: 0, named: message["params"]["textDocument"]["version"].clone(), session: EditorSession::default(), from: 0, dirty: false,
                    upstream: BTreeSet::new(), unused_imports: vec![], last_good: vec![],
                });
                self.changed(&uri)?;
            },
            "textDocument/didChange" => if let Some(text) = message.pointer("/params/contentChanges").and_then(Value::as_array)
                .and_then(|changes| changes.last()?.get("text")?.as_str()) && let Some(doc) = self.documents.get_mut(&uri)
            {
                doc.text = text.into();
                doc.named = message["params"]["textDocument"]["version"].clone();
                self.changed(&uri)?;
                // The file that someone types in comes before all others.
                if let Some(job) = self.check.as_mut().filter(|job| job.uri != uri) { job.stop(); }
            },
            // The file on the disk now says what the editor has. Others may
            // have changed on the disk too.
            "textDocument/didSave" => self.disk_changed(),
            "workspace/didChangeWatchedFiles" => self.disk_changed(),
            "textDocument/didClose" => if let Some(doc) = self.documents.remove(&uri) {
                self.queue.retain(|u| *u != uri);
                self.outdated(&uri)?;
                self.check_importers(&doc.path);
                self.publish_diagnostics(&uri, "", &[], &[])?;
            },
            "$/cancelRequest" => if let Some(id) = message.pointer("/params/id").cloned() {
                if let Some(at) = self.requests.iter().position(|r| r["id"] == id) {
                    self.requests.remove(at);
                    self.refuse(id, REQUEST_CANCELLED, "cancelled")?;
                } else if let Some(job) = self.answer.as_mut().filter(|job| job.request.as_ref() == Some(&id)) {
                    job.request = None;
                    job.stop();
                    self.refuse(id, REQUEST_CANCELLED, "cancelled")?;
                }
            },
            "heather/internal/skip" => if let Some(uri) = message.pointer("/params/uri").and_then(Value::as_str)
                && let Some(hash) = message.pointer("/params/hash").and_then(Value::as_str).and_then(hex_decode_32)
            {
                self.skip.entry(uri.to_owned()).or_default().insert(hash);
            },
            _ => {}
        }
        Ok(())
    }

    /// A file has a new text.
    fn changed(&mut self, uri: &str) -> io::Result<()> {
        self.texts += 1;
        let doc = self.documents.get_mut(uri).unwrap();
        doc.version = self.texts;
        let path = doc.path.clone();
        self.outdated(uri)?;
        self.check_importers(&path);
        self.check_again(uri);
        Ok(())
    }

    /// What is asked about the text of a file has no answer any more.
    fn outdated(&mut self, uri: &str) -> io::Result<()> {
        if let Some(job) = self.check.as_mut().filter(|job| job.uri == uri) { job.stop(); }
        let about = |r: &Value| r.pointer("/params/textDocument/uri").and_then(Value::as_str) == Some(uri);
        let (old, rest) = std::mem::take(&mut self.requests).into_iter().partition(about);
        self.requests = rest;
        let mut ids: Vec<_> = Vec::<Value>::into_iter(old).map(|mut r| r["id"].take()).collect();
        if let Some(job) = self.answer.as_mut().filter(|job| job.uri == uri) {
            job.stop();
            ids.extend(job.request.take());
        }
        ids.into_iter().try_for_each(|id| self.refuse(id, CONTENT_MODIFIED, "the text has changed"))
    }

    fn check_again(&mut self, uri: &str) {
        if let Some(doc) = self.documents.get_mut(uri) { doc.dirty = true; }
        self.queue.retain(|u| u != uri);
        self.queue.push(uri.to_owned());
    }

    fn check_importers(&mut self, path: &Path) {
        let users: Vec<_> = self.documents.iter().filter(|(_, doc)| doc.upstream.contains(path)).map(|(uri, _)| uri.clone()).collect();
        for uri in users {
            if let Some(job) = self.check.as_mut().filter(|job| job.uri == uri) { job.stop(); }
            self.check_again(&uri);
        }
    }

    /// Checking reads the files behind the imports again, and is quick if they
    /// are the same.
    fn disk_changed(&mut self) {
        for uri in self.documents.keys().cloned().collect::<Vec<_>>() { self.check_again(&uri); }
    }

    // ---- Jobs

    /// Go on without a job that doesn't stop.
    fn abandon(&mut self) -> io::Result<()> {
        let late = |job: &Option<Job>| job.as_ref().is_some_and(|job| job.stopped.is_some_and(|since| since.elapsed() >= PATIENCE));
        if late(&self.answer) && self.abandoned.len() < ABANDONED { self.abandoned.extend(self.answer.take()); }
        // Checking the imports again for the same file would only repeat what
        // the job is doing. It ends there.
        let repeats = |job: &Job| !job.at_declarations && self.next_check().is_none_or(|uri| *uri == job.uri);
        if late(&self.check) && self.abandoned.len() < ABANDONED && !self.check.as_ref().is_some_and(repeats) {
            let job = self.check.take().unwrap();
            if let Some(session) = job.progress.lock().unwrap().take() && let Some(doc) = self.documents.get_mut(&job.uri) {
                (doc.session, doc.from) = (session, job.number);
            }
            self.check_again_later(&job.uri);
            self.abandoned.push(job);
            self.idle()?;
        }
        Ok(())
    }

    /// A check that was stopped for another file still has to be done.
    fn check_again_later(&mut self, uri: &str) {
        if let Some(doc) = self.documents.get_mut(uri) && !self.queue.iter().any(|u| u == uri) {
            doc.dirty = true;
            self.queue.insert(0, uri.to_owned());
        }
    }

    fn next_check(&self) -> Option<&String> {
        // One of the abandoned threads may still check the imports.
        self.queue.iter().rev().find(|uri| !self.abandoned.iter().any(|job| !job.at_declarations && job.request.is_none() && job.uri == **uri))
    }

    fn begin(&mut self) -> io::Result<()> {
        while self.check.is_none() && let Some(uri) = self.next_check().cloned() {
            self.queue.retain(|u| *u != uri);
            let doc = &self.documents[&uri];
            match self.resolver.resolve(&doc.path) {
                Ok((roots, cache)) => self.begin_check(uri, roots, cache),
                Err(message) => {
                    let text = doc.text.clone();
                    self.documents.get_mut(&uri).unwrap().dirty = false;
                    self.publish_diagnostics(&uri, &text, &[Diagnostic { span: Span { start: 0, end: 0 }, severity: Severity::Error, message, notes: Vec::new() }], &[])?;
                }
            }
        }
        while self.answer.is_none() && let Some(at) = self.requests.iter().position(|r| self.can_answer(r)) {
            let request = self.requests.remove(at);
            self.begin_answer(request)?;
        }
        Ok(())
    }

    fn job(&mut self, uri: &str, version: u64, request: Option<Value>) -> Job {
        self.jobs += 1;
        Job { number: self.jobs, uri: uri.to_owned(), version, request, stop: Arc::default(), stopped: None, progress: Arc::default(), at_declarations: false }
    }

    /// Run something on a thread with room for deep terms.
    fn spawn(&self, work: impl FnOnce(&mpsc::Sender<Event>) -> Event + Send + 'env) {
        let events = self.events.clone();
        nesting::spawn(self.scope, move || {
            // The supervisor finds out which declaration it was, and begins again.
            let event = catch_unwind(AssertUnwindSafe(|| work(&events))).unwrap_or(Event::Crashed);
            let _ = events.send(event);
        });
    }

    fn begin_check(&mut self, uri: String, roots: heather_k1_modules::files::Roots, cache: Option<PathBuf>) {
        let doc = &self.documents[&uri];
        let (path, text, version, mut session) = (doc.path.clone(), doc.text.clone(), doc.version, doc.session.clone());
        let job = self.job(&uri, version, None);
        let overlays: BTreeMap<_, _> = self.documents.values().map(|doc| (doc.path.clone(), doc.text.to_string())).collect();
        let cache = cache.unwrap_or_else(|| self.cache.clone());
        let skip = self.skip.get(&uri).cloned().unwrap_or_default();
        let control = CheckControl { superseded: job.stop.clone(), decl_timeout: self.decl_timeout, progress: job.progress.clone() };
        let number = job.number;
        self.check = Some(job);
        self.spawn(move |events| {
            let result = session.check(&cache, &path, &text, &roots, &overlays, &skip, &control, &mut |notice| {
                let params = json!({ "uri": uri, "hash": hex_encode(&notice.hash), "name": notice.name, "start": notice.span.start, "end": notice.span.end });
                let _ = events.send(Event::Checking(number, json!({ "jsonrpc": "2.0", "method": "heather/internal/checking", "params": params })));
            });
            Event::Checked(number, session, result)
        });
    }

    fn checked(&mut self, number: u64, session: EditorSession, result: CheckResult) -> io::Result<()> {
        let abandoned = self.abandoned.iter().position(|job| job.number == number).map(|at| self.abandoned.remove(at));
        let current = abandoned.is_none();
        let Some(job) = abandoned.or_else(|| self.check.take_if(|job| job.number == number)) else { return Ok(()) };
        if current { self.idle()?; }
        let Some(doc) = self.documents.get_mut(&job.uri) else { return Ok(()) };
        // Also an interrupted check has something to go on from.
        if doc.from <= number { (doc.session, doc.from) = (session, number); }
        doc.upstream.extend(result.upstream.iter().cloned());
        if result.cancelled || doc.version != job.version {
            self.check_again_later(&job.uri);
            return Ok(())
        }
        if self.queue.contains(&job.uri) { return Ok(()) }
        doc.dirty = false;
        doc.upstream = result.upstream;
        doc.unused_imports.clone_from(&result.unused_imports);
        let text = doc.text.clone();
        if parse_file(&text).errors.is_empty() { doc.last_good = collect_decls(&text).to_vec(); }
        self.publish_diagnostics(&job.uri, &text, &result.diagnostics, &result.unused_imports)
    }

    /// Whether a request can be answered now. Most are about what the check
    /// of the present text finds.
    fn can_answer(&self, request: &Value) -> bool {
        let at_once = matches!(request["method"].as_str(), Some("textDocument/completion" | "textDocument/documentSymbol" | "textDocument/formatting"));
        let uri = request.pointer("/params/textDocument/uri").and_then(Value::as_str);
        at_once || uri.and_then(|uri| self.documents.get(uri)).is_none_or(|doc| !doc.dirty)
    }

    fn begin_answer(&mut self, mut request: Value) -> io::Result<()> {
        let id = request["id"].take();
        let method = request["method"].as_str().unwrap_or_default().to_owned();
        let open: BTreeMap<_, _> = self.documents.values().map(|doc| (doc.path.clone(), doc.text.to_string())).collect();
        let uri = request.pointer("/params/textDocument/uri").and_then(Value::as_str).unwrap_or_default().to_owned();
        let doc = self.documents.get(&uri);
        let near = doc.map(|doc| &doc.path).or(open.keys().next()).and_then(|path| path.parent());
        let roots = if self.workspace_roots.is_empty() { near.map(Path::to_owned).into_iter().collect() } else { self.workspace_roots.clone() };
        if method == "workspace/symbol" {
            let job = self.job(&uri, 0, Some(id));
            let number = job.number;
            self.answer = Some(job);
            self.spawn(move |_| {
                let query = request.pointer("/params/query").and_then(Value::as_str).unwrap_or_default();
                Event::Answered(number, EditorSession::default(), Ok(Value::Array(workspace_symbols(query, &open, &roots))))
            });
            return Ok(())
        }
        let Some(doc) = doc else { return self.reply(id, Value::Null) };
        let (file_roots, file_cache) = match self.resolver.resolve(&doc.path) {
            Ok((r, c)) => (Some(r), c),
            Err(_) => (None, None),
        };
        let question = Question {
            method, request, uri: uri.clone(), roots, open,
            path: doc.path.clone(), text: doc.text.clone(), session: doc.session.clone(),
            unused_imports: doc.unused_imports.clone(), last_good: doc.last_good.clone(), library: self.resolver.library_dir(),
            file_roots, cache: file_cache.unwrap_or_else(|| self.cache.clone()),
        };
        let version = doc.version;
        let job = self.job(&uri, version, Some(id));
        let stop = Stop { flag: job.stop.clone(), deadline: self.decl_timeout.map(|d| Instant::now() + d) };
        let number = job.number;
        self.answer = Some(job);
        self.spawn(move |_| {
            let (value, session) = question.answer(&stop);
            Event::Answered(number, session, value)
        });
        Ok(())
    }

    fn answered(&mut self, number: u64, session: EditorSession, value: Result<Value, (i64, String)>) -> io::Result<()> {
        self.abandoned.retain(|job| job.number != number);
        let Some(job) = self.answer.take_if(|job| job.number == number) else { return Ok(()) };
        // It may have elaborated something that the next question is about.
        if let Some(doc) = self.documents.get_mut(&job.uri) && doc.version == job.version && doc.from < number && !doc.dirty { doc.session = session; }
        match (job.request, value) {
            (Some(id), Ok(result)) => self.reply(id, result),
            (Some(id), Err((code, message))) => self.refuse(id, code, &message),
            (None, _) => Ok(()),
        }
    }

    fn publish_diagnostics(&mut self, uri: &str, text: &str, diags: &[Diagnostic], unused_imports: &[(String, Span)]) -> io::Result<()> {
        let mut items: Vec<Value> = diags.iter().map(|d| {
            let severity = match d.severity {
                Severity::Error => 1,
                Severity::Hint => 4,
            };
            let mut item = json!({ "range": range(text, d.span), "severity": severity, "source": "heather", "message": d.message });
            if !d.notes.is_empty() {
                let related: Vec<Value> = d.notes.iter().map(|(nspan, nmsg)| {
                    json!({
                        "location": { "uri": uri, "range": range(text, *nspan) },
                        "message": nmsg,
                    })
                }).collect();
                item["relatedInformation"] = Value::Array(related);
            }
            item
        }).collect();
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
        let mut params = json!({ "uri": uri, "diagnostics": items });
        if let Some(doc) = self.documents.get(uri).filter(|doc| doc.named.is_i64()) { params["version"] = doc.named.clone(); }
        self.send(json!({ "jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": params }))
    }
}

fn capabilities() -> Value {
    json!({
        "capabilities": {
            "textDocumentSync": {
                "openClose": true,
                "change": 1,
                "save": { "includeText": false }
            },
            "hoverProvider": true,
            "definitionProvider": true,
            "referencesProvider": true,
            "renameProvider": {
                "prepareProvider": true
            },
            "documentSymbolProvider": true,
            "workspaceSymbolProvider": true,
            "completionProvider": {
                "triggerCharacters": [".", ":", "\\"]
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
    })
}

/// A request about one file, with everything that answering it takes.
struct Question {
    method: String,
    request: Value,
    uri: String,
    path: PathBuf,
    text: Arc<str>,
    session: EditorSession,
    unused_imports: Vec<(String, Span)>,
    last_good: Vec<DeclEntry>,
    open: BTreeMap<PathBuf, String>,
    roots: Vec<PathBuf>,
    library: Option<PathBuf>,
    file_roots: Option<heather_k1_modules::files::Roots>,
    cache: PathBuf,
}

impl Question {
    fn answer(mut self, stop: &Stop) -> (Result<Value, (i64, String)>, EditorSession) {
        let text = self.text.clone();
        let place = |pointer: &str| {
            let at = self.request.pointer(pointer)?;
            Some(byte_at(&text, at["line"].as_u64()? as u32, at["character"].as_u64()? as u32) as u32)
        };
        let value = match self.method.as_str() {
            "textDocument/documentSymbol" => Ok(Value::Array(document_symbols(&text))),
            "textDocument/formatting" => Ok(Value::Array(format_document(&text))),
            "textDocument/codeAction" => {
                let start = place("/params/range/start").unwrap_or(0);
                let end = place("/params/range/end").unwrap_or(start);
                let mut actions = code_actions(&self.uri, &text, start, end, &self.unused_imports);
                let shown = self.request.pointer("/params/context/diagnostics").and_then(Value::as_array).map_or(&[][..], Vec::as_slice);
                actions.extend(shown.iter().filter_map(|d| {
                    let at = d.pointer("/range/start")?;
                    let at = byte_at(&text, at["line"].as_u64()? as u32, at["character"].as_u64()? as u32) as u32;
                    add_bound(&self.uri, &text, d["message"].as_str()?, at)
                }));
                Ok(Value::Array(actions))
            }
            method => {
                let Some(byte) = place("/params/position") else { return (Ok(Value::Null), self.session) };
                let items = self.session.info_at(&text, byte, stop);
                let upstream = self.session.upstream_sources();
                let view = View { path: &self.path, source: &text, items: &items, session: &self.session };
                match method {
                    "textDocument/hover" => Ok(hover_response(view, byte)),
                    "heather/goal" => Ok(goal_response(&text, &items, byte)),
                    "textDocument/definition" => Ok(definition(view, byte)),
                    "textDocument/references" => {
                        let declared = self.request.pointer("/params/context/includeDeclaration").and_then(Value::as_bool).unwrap_or(true);
                        Ok(Value::Array(references_with_context(
                            view,
                            byte,
                            declared,
                            &self.open,
                            &self.roots,
                            self.file_roots.as_ref(),
                            &self.cache,
                            self.library.as_deref(),
                        )))
                    }
                    "textDocument/prepareRename" => Ok(prepare_rename(
                        view,
                        byte,
                        &self.open,
                        &self.roots,
                        self.file_roots.as_ref(),
                        &self.cache,
                        self.library.as_deref(),
                    )),
                    "textDocument/rename" => {
                        let new_name = self.request.pointer("/params/newName").and_then(Value::as_str).unwrap_or_default();
                        rename(
                            view,
                            byte,
                            new_name,
                            &self.open,
                            &self.roots,
                            self.file_roots.as_ref(),
                            &self.cache,
                            self.library.as_deref(),
                        )
                        .map_err(|msg| (-32602, msg))
                    }
                    _ => Ok(Value::Array(complete(&self.path, &text, byte, &items, &self.last_good, &self.session, upstream, &self.open, &self.roots, self.library.as_deref()))),
                }
            }
        };
        (value, self.session)
    }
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
