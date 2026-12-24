//! Lightweight LSP supervisor.
//!
//! Spawns `heather lsp --worker --supervised` under a virtual-memory cap
//! (`ulimit -v` on Linux), forwards LSP messages between editor and worker,
//! mirrors open documents, and restarts the worker if a declaration hits the
//! memory or time limit, blacklisting that declaration hash until edited.
use crate::protocol::{range, read_message, write_message};
use crate::worker::ScratchDir;
use heather_syntax_v2::Span;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufReader, BufWriter};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

pub struct SupervisorConfig {
    pub executable: PathBuf,
    pub memory_gib: u64,
    pub timeout_ms: u64,
    /// Where checked modules are kept for files in no project.
    pub cache: Option<PathBuf>,
}

enum Event {
    FromClient(Value),
    ClientEof,
    ClientErr(io::Error),
    FromWorker(u64, Value),
    WorkerEof(u64),
}

struct Checking {
    uri: String,
    hash: String,
    name: String,
    span: Span,
    started: Instant,
}

struct ChildWorker {
    epoch: u64,
    child: Child,
    stdin: BufWriter<ChildStdin>,
}

impl ChildWorker {
    fn spawn(config: &SupervisorConfig, epoch: u64, tx: mpsc::Sender<Event>) -> io::Result<Self> {
        let mut cmd = worker_command(config);
        if let Some(dir) = &config.cache { cmd.arg("--cache").arg(dir); }
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit());
        let mut child = cmd.spawn()?;
        let stdin = BufWriter::new(child.stdin.take().expect("piped stdin"));
        let stdout = child.stdout.take().expect("piped stdout");
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            loop {
                match read_message(&mut reader) {
                    Ok(Some(msg)) => {
                        if tx.send(Event::FromWorker(epoch, msg)).is_err() {
                            break;
                        }
                    }
                    Ok(None) | Err(_) => {
                        let _ = tx.send(Event::WorkerEof(epoch));
                        break;
                    }
                }
            }
        });
        Ok(Self { epoch, child, stdin })
    }

    fn send(&mut self, msg: &Value) -> io::Result<()> {
        write_message(&mut self.stdin, msg)
    }

    /// It ends by itself, unless something is wrong with it.
    fn exit(mut self) {
        let _ = self.send(&json!({ "jsonrpc": "2.0", "method": "exit" }));
        let asked = Instant::now();
        while asked.elapsed() < Duration::from_secs(1) && matches!(self.child.try_wait(), Ok(None)) { thread::sleep(Duration::from_millis(2)); }
        self.kill();
    }

    fn kill(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn worker_command(config: &SupervisorConfig) -> Command {
    #[cfg(unix)]
    {
        let kib = config.memory_gib.saturating_mul(1024 * 1024);
        let mut cmd = Command::new("/bin/sh");
        // On Linux `ulimit -v` bounds worker address space just like scripts/capped.
        // On macOS `ulimit -v` is ignored/unsupported, so ignore a non-zero status.
        cmd.arg("-c")
            .arg("ulimit -c 0 2>/dev/null || true; ulimit -v \"$1\" 2>/dev/null || true; shift; exec \"$@\"")
            .arg("heather-lsp-cap")
            .arg(kib.to_string())
            .arg(&config.executable)
            .arg("lsp")
            .arg("--worker")
            .arg("--supervised")
            .arg("--timeout-secs")
            .arg(format!("{:.3}", config.timeout_ms as f64 / 1000.0));
        cmd
    }
    #[cfg(not(unix))]
    {
        let mut cmd = Command::new(&config.executable);
        cmd.arg("lsp")
            .arg("--worker")
            .arg("--supervised")
            .arg("--timeout-secs")
            .arg(format!("{:.3}", config.timeout_ms as f64 / 1000.0));
        cmd
    }
}

pub fn run(mut config: SupervisorConfig) -> Result<(), String> {
    // It outlives the workers, so that a new one doesn't check all imports again.
    let _scratch = if config.cache.is_some() { None } else {
        let dir = ScratchDir::new().map_err(|e| format!("cannot create LSP cache: {e}"))?;
        config.cache = Some(dir.0.clone());
        Some(dir)
    };
    let (tx, rx) = mpsc::channel::<Event>();
    let client_tx = tx.clone();
    thread::spawn(move || {
        let stdin = io::stdin();
        let mut reader = BufReader::new(stdin.lock());
        loop {
            match read_message(&mut reader) {
                Ok(Some(msg)) => {
                    if client_tx.send(Event::FromClient(msg)).is_err() {
                        break;
                    }
                }
                Ok(None) => {
                    let _ = client_tx.send(Event::ClientEof);
                    break;
                }
                Err(e) => {
                    let _ = client_tx.send(Event::ClientErr(e));
                    break;
                }
            }
        }
    });

    let stdout = io::stdout();
    let mut client_out = BufWriter::new(stdout.lock());
    let mut epoch = 1u64;
    let mut worker = ChildWorker::spawn(&config, epoch, tx.clone())
        .map_err(|e| format!("cannot start LSP worker: {e}"))?;

    let mut init_msg: Option<Value> = None;
    let mut initialized = false;
    let mut documents: BTreeMap<String, (String, i64, String)> = BTreeMap::new(); // uri -> (lang, ver, text)
    let mut blacklisted: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut checking: Option<Checking> = None;
    let mut shutting_down = false;
    let mut consecutive_crashes = 0u32;
    let mut awaiting_reinit = false;
    let hard_timeout = Duration::from_millis(config.timeout_ms.saturating_add(5_000));

    loop {
        let wait = checking.as_ref().map(|c| {
            hard_timeout.saturating_sub(c.started.elapsed())
        });
        let event = match wait {
            Some(dur) => match rx.recv_timeout(dur) {
                Ok(ev) => ev,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    // Worker hung past the per-declaration timeout; kill and restart.
                    let crashed = checking.take();
                    worker.kill();
                    if let Some(st) = crashed {
                        blacklisted.entry(st.uri.clone()).or_default().insert(st.hash.clone());
                        if let Some((_, _, text)) = documents.get(&st.uri) {
                            let _ = write_message(
                                &mut client_out,
                                &crash_diagnostic(&st.uri, text, st.span, &st.name, "time limit"),
                            );
                        }
                    }
                    epoch += 1;
                    worker = restart_worker(
                        &config,
                        epoch,
                        tx.clone(),
                        init_msg.as_ref(),
                        initialized,
                        &blacklisted,
                        &documents,
                    )?;
                    awaiting_reinit = init_msg.is_some();
                    continue;
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            },
            None => match rx.recv() {
                Ok(ev) => ev,
                Err(_) => break,
            },
        };

        match event {
            Event::ClientEof => {
                worker.exit();
                break;
            }
            Event::ClientErr(e) => {
                worker.kill();
                return Err(format!("client read error: {e}"));
            }
            Event::FromClient(msg) => {
                let method = msg.get("method").and_then(Value::as_str);
                match method {
                    Some("initialize") => {
                        init_msg = Some(msg.clone());
                    }
                    Some("initialized") => {
                        initialized = true;
                    }
                    Some("shutdown") => {
                        shutting_down = true;
                    }
                    Some("exit") => {
                        worker.exit();
                        break;
                    }
                    Some("textDocument/didOpen") => {
                        if let Some(td) = msg.pointer("/params/textDocument")
                            && let (Some(uri), Some(text)) = (
                                td.get("uri").and_then(Value::as_str),
                                td.get("text").and_then(Value::as_str),
                            )
                        {
                            let lang = td.get("languageId").and_then(Value::as_str).unwrap_or("heather").to_owned();
                            let ver = td.get("version").and_then(Value::as_i64).unwrap_or(1);
                            documents.insert(uri.to_owned(), (lang, ver, text.to_owned()));
                        }
                    }
                    Some("textDocument/didChange") => {
                        if let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str)
                            && let Some(changes) = msg.pointer("/params/contentChanges").and_then(Value::as_array)
                            && let Some(last) = changes.last()
                            && let Some(text) = last.get("text").and_then(Value::as_str)
                        {
                            let ver = msg.pointer("/params/textDocument/version").and_then(Value::as_i64).unwrap_or(1);
                            let entry = documents
                                .entry(uri.to_owned())
                                .or_insert_with(|| ("heather".into(), ver, String::new()));
                            entry.1 = ver;
                            entry.2 = text.to_owned();
                        }
                    }
                    Some("textDocument/didClose") => {
                        if let Some(uri) = msg.pointer("/params/textDocument/uri").and_then(Value::as_str) {
                            documents.remove(uri);
                        }
                    }
                    _ => {}
                }
                let _ = worker.send(&msg);
            }
            Event::FromWorker(worker_epoch, msg) => {
                if worker_epoch != worker.epoch {
                    continue;
                }
                consecutive_crashes = 0;
                // Swallow the synthetic `initialize` response after a transparent restart.
                if awaiting_reinit && msg.get("id") == Some(&json!("__heather_reinit__")) {
                    awaiting_reinit = false;
                    continue;
                }
                match msg.get("method").and_then(Value::as_str) {
                    Some("heather/internal/checking") => {
                        if let (Some(uri), Some(hash), Some(name), Some(start), Some(end)) = (
                            msg.pointer("/params/uri").and_then(Value::as_str),
                            msg.pointer("/params/hash").and_then(Value::as_str),
                            msg.pointer("/params/name").and_then(Value::as_str),
                            msg.pointer("/params/start").and_then(Value::as_u64),
                            msg.pointer("/params/end").and_then(Value::as_u64),
                        ) {
                            checking = Some(Checking {
                                uri: uri.to_owned(),
                                hash: hash.to_owned(),
                                name: name.to_owned(),
                                span: Span { start: start as u32, end: end as u32 },
                                started: Instant::now(),
                            });
                        }
                    }
                    Some("heather/internal/idle") => {
                        checking = None;
                    }
                    _ => {
                        write_message(&mut client_out, &msg)
                            .map_err(|e| format!("client write error: {e}"))?;
                    }
                }
            }
            Event::WorkerEof(worker_epoch) => {
                if worker_epoch != worker.epoch {
                    continue;
                }
                if shutting_down {
                    break;
                }
                let crashed = checking.take();
                worker.kill();
                consecutive_crashes += 1;
                if crashed.is_none() && consecutive_crashes >= 3 {
                    return Err("LSP worker exited repeatedly without progress".into());
                }
                if let Some(st) = crashed {
                    blacklisted.entry(st.uri.clone()).or_default().insert(st.hash.clone());
                    if let Some((_, _, text)) = documents.get(&st.uri) {
                        let _ = write_message(
                            &mut client_out,
                            &crash_diagnostic(&st.uri, text, st.span, &st.name, "memory or time limit"),
                        );
                    }
                }
                epoch += 1;
                worker = restart_worker(
                    &config,
                    epoch,
                    tx.clone(),
                    init_msg.as_ref(),
                    initialized,
                    &blacklisted,
                    &documents,
                )?;
                awaiting_reinit = init_msg.is_some();
            }
        }
    }

    Ok(())
}

fn restart_worker(
    config: &SupervisorConfig,
    epoch: u64,
    tx: mpsc::Sender<Event>,
    init_msg: Option<&Value>,
    initialized: bool,
    blacklisted: &BTreeMap<String, BTreeSet<String>>,
    documents: &BTreeMap<String, (String, i64, String)>,
) -> Result<ChildWorker, String> {
    let mut worker = ChildWorker::spawn(config, epoch, tx)
        .map_err(|e| format!("cannot restart LSP worker: {e}"))?;
    if let Some(init) = init_msg {
        let mut synthetic = init.clone();
        if let Some(obj) = synthetic.as_object_mut() {
            obj.insert("id".into(), json!("__heather_reinit__"));
        }
        let _ = worker.send(&synthetic);
    }
    if initialized {
        let _ = worker.send(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    }
    for (uri, hashes) in blacklisted {
        for hash in hashes {
            let _ = worker.send(&json!({
                "jsonrpc": "2.0",
                "method": "heather/internal/skip",
                "params": { "uri": uri, "hash": hash }
            }));
        }
    }
    for (uri, (lang, ver, text)) in documents {
        let _ = worker.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": lang,
                    "version": ver,
                    "text": text,
                }
            }
        }));
    }
    Ok(worker)
}

fn crash_diagnostic(uri: &str, text: &str, span: Span, name: &str, reason: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": {
            "uri": uri,
            "diagnostics": [{
                "range": range(text, span),
                "severity": 1,
                "source": "heather",
                "message": format!("checking `{name}` hit the {reason}; edit it to try again"),
            }]
        }
    })
}
