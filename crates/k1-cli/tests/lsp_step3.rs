//! Step 3 LSP tests: goals and types anywhere in a proof, hover with doc
//! comments (local and imported), `heather/goal`, broken proofs, and proving
//! recording never changes whether a file checks.
#![forbid(unsafe_code)]

use serde_json::{Value, json};
use std::collections::VecDeque;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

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
        "heather-lsp-step3-{label}-{}",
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
    fn start() -> Self {
        let mut cmd = Command::new(heather_bin());
        cmd.arg("lsp")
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
        assert_eq!(init["capabilities"]["hoverProvider"], json!(true));
        assert_eq!(init["capabilities"]["experimental"]["goalProvider"], json!("heather/goal"));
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

fn at(uri: &str, line: u32, character: u32) -> Value {
    json!({
        "textDocument": { "uri": uri },
        "position": { "line": line, "character": character }
    })
}

#[test]
fn goal_and_context_anywhere_in_proof_and_between_statements() {
    let dir = temp_dir("goals");
    let path = dir.join("proof.hthr");
    let src = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m {
        Zero => n,
        Succ(k) => Succ(add(k, n)),
    }
}

theorem add_zero(n: Nat): add(n, 0) == n {
    match n {
        Zero => Refl(),
        Succ(k) => {
            let dummy := k;
            have step: Succ(add(k, 0)) == Succ(k) = by rw(add_zero(k));

            step
        },
    }
}
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start();
    client.open(&uri, src);
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

    // 1. Inside the `Zero => Refl()` arm (line 9, col 18): goal is `0 == 0` (or `add(0, 0) == 0`).
    let g_zero = client.request(2, "heather/goal", at(&uri, 9, 18));
    assert!(g_zero["goal"].is_string(), "expected goal in Zero arm: {g_zero}");
    assert!(g_zero["rendered"].as_str().unwrap().contains("⊢ "), "{g_zero}");

    // 2. On the blank line AFTER `let dummy := k;` and `have step: ...;` (line 13, col 0):
    // context must include BOTH `dummy` and `step`!
    let g_between = client.request(3, "heather/goal", at(&uri, 13, 0));
    let ctx_names: Vec<&str> = g_between["context"]
        .as_array()
        .expect("context array")
        .iter()
        .map(|pair| pair[0].as_str().unwrap())
        .collect();
    assert!(
        ctx_names.contains(&"k") && ctx_names.contains(&"step"),
        "expected k and step in context on line after `have`, got: {g_between:#?}"
    );
    assert!(
        g_between["goal"].as_str().unwrap().contains("Succ"),
        "expected Succ goal in Succ arm, got: {g_between:#?}"
    );

    // 3. Hover on `step` (line 14, col 13) shows BOTH its type AND the Goal block!
    let hov = client.request(4, "textDocument/hover", at(&uri, 14, 13));
    let md = hov["contents"]["value"].as_str().expect("hover markdown");
    assert!(md.contains("Succ(add(k, 0)) == Succ(k)"), "missing type in hover:\n{md}");
    assert!(md.contains("**Goal**"), "missing Goal section in hover:\n{md}");
    assert!(md.contains("⊢ "), "missing turnstile in hover:\n{md}");

    // 4. Outside any declaration (line 6, blank line): goal is null.
    let g_outside = client.request(5, "heather/goal", at(&uri, 6, 0));
    assert!(g_outside.is_null(), "expected null outside declaration: {g_outside}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn goal_works_inside_broken_proof() {
    let dir = temp_dir("broken-goal");
    let path = dir.join("broken.hthr");
    let src = "\
theorem bad(x: Nat, y: Nat, h: x == y): Succ(x) == Succ(y) {
    let z := x;
    0
}
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start();
    client.open(&uri, src);
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "{diags:?}");

    // Even though `0` fails to typecheck against `Succ(x) == Succ(y)`,
    // `heather/goal` on `0` (line 2, col 4) STILL shows the goal and hypotheses!
    let g = client.request(2, "heather/goal", at(&uri, 2, 4));
    assert_eq!(g["goal"], "Succ(x) == Succ(y)", "{g:#?}");
    let ctx_names: Vec<&str> = g["context"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| pair[0].as_str().unwrap())
        .collect();
    assert!(
        ctx_names.contains(&"x") && ctx_names.contains(&"h") && ctx_names.contains(&"z"),
        "expected x, h, z in broken proof context: {g:#?}"
    );

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn hover_shows_type_and_doc_comments_local_and_imported() {
    let dir = temp_dir("hover-docs");
    let helper = dir.join("helper.hthr");
    let main = dir.join("main.hthr");
    let helper_src = "\
// Doubles its natural argument.
fn twice(n: Nat) -> Nat {
    match n {
        Zero => 0,
        Succ(_, ih) => Succ(Succ(ih)),
    }
}
";
    let main_src = "\
import helper;

// Applies twice and adds one.
fn twice_plus_one(x: Nat) -> Nat {
    Succ(twice(x))
}
";
    fs::write(&helper, helper_src).unwrap();
    fs::write(&main, main_src).unwrap();
    let uri = uri_of(&main);

    let mut client = LspClient::start();
    client.open(&uri, main_src);
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

    // Hover on `import helper;` (line 0, col 8).
    let hov_imp = client.request(2, "textDocument/hover", at(&uri, 0, 8));
    let md_imp = hov_imp["contents"]["value"].as_str().expect("import hover");
    assert!(md_imp.contains("import helper;"), "{md_imp}");
    assert!(md_imp.contains("helper.hthr"), "{md_imp}");

    // Hover on local declaration name `twice_plus_one` (line 3, col 5).
    let hov_local = client.request(3, "textDocument/hover", at(&uri, 3, 5));
    let md_local = hov_local["contents"]["value"].as_str().expect("local hover");
    assert!(md_local.contains("Nat"), "missing type in local hover:\n{md_local}");
    assert!(
        md_local.contains("Applies twice and adds one."),
        "missing local doc comment:\n{md_local}"
    );

    // Hover on imported call `twice` (line 4, col 10).
    let hov_ext = client.request(4, "textDocument/hover", at(&uri, 4, 10));
    let md_ext = hov_ext["contents"]["value"].as_str().expect("imported hover");
    assert!(md_ext.contains("Nat"), "missing type in imported hover:\n{md_ext}");
    assert!(
        md_ext.contains("Doubles its natural argument."),
        "missing imported doc comment:\n{md_ext}"
    );

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn recording_info_never_changes_whether_a_file_checks() {
    let root = repo_root();
    let lib_dir = root.join("lib");
    let files = [
        root.join("examples/first-steps/add.hthr"),
        root.join("examples/first-steps/omega_fixed.hthr"),
        root.join("examples/first-steps/omega_broken.hthr"),
        root.join("examples/first-steps/hole.hthr"),
        lib_dir.join("std/core/bool.hthr"),
    ];
    let mut client = LspClient::start();
    let mut req_id = 10u64;
    for path in &files {
        let text = fs::read_to_string(path).unwrap();
        let uri = uri_of(path);
        client.open(&uri, &text);
        let diags_before = client.diagnostics(&uri);
        // Query hover + goal on several lines, triggering info-tree recording.
        let line_count = text.lines().count() as u32;
        for line in [0, line_count / 3, line_count / 2, line_count.saturating_sub(2)] {
            let _ = client.request(req_id, "textDocument/hover", at(&uri, line, 4));
            req_id += 1;
            let _ = client.request(req_id, "heather/goal", at(&uri, line, 4));
            req_id += 1;
        }
        // Re-check via didSave must produce the exact same diagnostics as before recording.
        client.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        let diags_after = client.diagnostics(&uri);
        assert_eq!(diags_before, diags_after, "recording changed diagnostics on {}", path.display());
    }
    client.shutdown();
}
