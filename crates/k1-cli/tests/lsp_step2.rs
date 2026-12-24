//! Step 2 LSP protocol tests: cancellation of an in-flight slow check when a
//! newer edit arrives, and per-declaration timeout recovery over LSP stdio.
#![forbid(unsafe_code)]

use serde_json::{Value, json};
use std::collections::VecDeque;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

fn heather_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_heather"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "heather-lsp-step2-{label}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

struct LspClient {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    notifications: VecDeque<Value>,
}

impl LspClient {
    fn start(args: &[&str]) -> Self {
        let mut cmd = Command::new(heather_bin());
        cmd.arg("lsp")
            .args(args)
            .env("HEATHER_LIB_DIR", repo_root().join("lib"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        let mut child = cmd.spawn().expect("start heather lsp");
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        let mut client = Self {
            child,
            input,
            output,
            notifications: VecDeque::new(),
        };
        let init = client.request(1, "initialize", json!({ "capabilities": {} }));
        assert!(init.get("capabilities").is_some());
        client.send(json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
        client
    }

    fn send(&mut self, msg: Value) {
        let body = serde_json::to_vec(&msg).unwrap();
        write!(self.input, "Content-Length: {}\r\n\r\n", body.len()).unwrap();
        self.input.write_all(&body).unwrap();
        self.input.flush().unwrap();
    }

    fn receive(&mut self) -> Value {
        let mut length = 0usize;
        loop {
            let mut line = String::new();
            let n = self.output.read_line(&mut line).unwrap();
            assert!(n > 0, "LSP server closed stdout unexpectedly");
            let trimmed = line.trim_end_matches(['\r', '\n']);
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':')
                && k.eq_ignore_ascii_case("content-length")
            {
                length = v.trim().parse().unwrap();
            }
        }
        let mut body = vec![0u8; length];
        self.output.read_exact(&mut body).unwrap();
        serde_json::from_slice(&body).unwrap()
    }

    fn request(&mut self, id: u64, method: &str, params: Value) -> Value {
        self.send(json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let msg = self.receive();
            if msg.get("id") == Some(&json!(id)) {
                return msg["result"].clone();
            }
            self.notifications.push_back(msg);
        }
    }

    fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        loop {
            let msg = match self.notifications.pop_front() {
                Some(m) => m,
                None => self.receive(),
            };
            if msg["method"] == "textDocument/publishDiagnostics" && msg["params"]["uri"] == uri {
                return msg["params"]["diagnostics"].as_array().unwrap().clone();
            }
        }
    }

    fn open(&mut self, uri: &str, text: &str) {
        self.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "heather",
                    "version": 1,
                    "text": text,
                }
            }
        }));
    }

    fn change(&mut self, uri: &str, version: i64, text: &str) {
        self.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": version },
                "contentChanges": [{ "text": text }],
            }
        }));
    }

    fn shutdown(mut self) {
        let _ = self.request(999, "shutdown", Value::Null);
        self.send(json!({ "jsonrpc": "2.0", "method": "exit" }));
        let _ = self.child.wait();
    }
}

impl Drop for LspClient {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn uri_of(path: &Path) -> String {
    heather_k1_lsp::protocol::uri_from_path(path)
}

#[test]
fn did_change_cancels_slow_check_over_lsp_protocol() {
    let dir = temp_dir("lsp-cancel");
    let path = dir.join("cancel.hthr");
    let slow_src = "\
fn countdown(m: Nat, acc: Nat) -> Nat {
    match m {
        Zero => acc,
        Succ(_, ih) => ih,
    }
}
fn burn(n: Nat) -> Nat {
    match n {
        Zero => 0,
        Succ(_, ih) => countdown(2500, ih),
    }
}
theorem very_slow: burn(2500) == 0 {
    let p1: burn(2500) == 0 := Refl();
    let p2: burn(2500) == 0 := Refl();
    let p3: burn(2500) == 0 := Refl();
    let p4: burn(2500) == 0 := Refl();
    let p5: burn(2500) == 0 := Refl();
    let p6: burn(2500) == 0 := Refl();
    p6
}
";
    let fast_src = "theorem fast: 0 == 0 { Refl() }\n";
    fs::write(&path, slow_src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start(&[]);
    client.open(&uri, slow_src);
    // Give the worker a moment to enter `very_slow`, then send a fast edit.
    std::thread::sleep(Duration::from_millis(80));
    let started = Instant::now();
    client.change(&uri, 2, fast_src);
    let diags = client.diagnostics(&uri);
    let elapsed = started.elapsed();

    assert_eq!(diags, Vec::<Value>::new(), "expected clean diagnostics for fast edit");
    assert!(
        elapsed < Duration::from_secs(2),
        "cancelling slow check via didChange took too long: {elapsed:?}"
    );

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lsp_timeout_reports_slow_decl_and_continues() {
    let dir = temp_dir("lsp-timeout");
    let path = dir.join("timeout.hthr");
    let src = "\
fn countdown(m: Nat, acc: Nat) -> Nat {
    match m {
        Zero => acc,
        Succ(_, ih) => ih,
    }
}
fn burn(n: Nat) -> Nat {
    match n {
        Zero => 0,
        Succ(_, ih) => countdown(4000, ih),
    }
}
theorem very_slow: burn(4000) == 0 { Refl() }
theorem after_slow: 1 == 2 { Refl() }
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start(&["--timeout-secs", "0.15"]);
    client.open(&uri, src);
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 2, "{diags:#?}");
    assert!(diags[0]["message"].as_str().unwrap().contains("time limit"), "{diags:#?}");
    assert!(diags[1]["message"].as_str().unwrap().contains("Refl()"), "{diags:#?}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}
