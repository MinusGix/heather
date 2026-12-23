//! Step 1 LSP tests: diagnostics from unsaved text, error recovery, unsaved
//! imported overlays, supervisor lifecycle, and exact agreement with `heather check`.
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
        "heather-lsp-step1-{label}-{}",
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
        assert!(init.get("capabilities").is_some(), "missing capabilities: {init}");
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

    fn close(&mut self, uri: &str) {
        self.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didClose",
            "params": { "textDocument": { "uri": uri } }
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

/// Parse `path:line:col: error: <first>\n<source line>\n<carets>\n<details...>`
/// from `heather check` stderr into `(line_1based, col_1based, full_message)`.
fn parse_cli_error(stderr: &str) -> (usize, usize, String) {
    let mut lines = stderr.lines();
    let header = lines
        .next()
        .unwrap_or_else(|| panic!("empty stderr from heather check"));
    let (loc, first_msg) = header
        .split_once(": error: ")
        .unwrap_or_else(|| panic!("unexpected diagnostic header: {header}"));
    let mut parts = loc.rsplitn(3, ':');
    let col: usize = parts.next().unwrap().parse().unwrap();
    let line: usize = parts.next().unwrap().parse().unwrap();
    // Skip source excerpt line and caret underline line (if present).
    let _source_line = lines.next();
    let _caret_line = lines.next();
    let rest: Vec<&str> = lines.collect();
    let full = if rest.is_empty() {
        first_msg.to_owned()
    } else {
        format!("{first_msg}\n{}", rest.join("\n"))
    };
    (line, col, full)
}

fn run_heather_check(file: &Path, cache: &Path) -> std::process::Output {
    Command::new(heather_bin())
        .arg("check")
        .arg("--cache")
        .arg(cache)
        .arg(file)
        .env("HEATHER_LIB_DIR", repo_root().join("lib"))
        .output()
        .expect("run heather check")
}

#[test]
fn lsp_and_heather_check_agree_on_good_and_broken_files() {
    let dir = temp_dir("agree");
    let cache = dir.join("cache");
    let root = repo_root();

    // Helper module for import tests.
    let helper = dir.join("helper.hthr");
    fs::write(&helper, "fn magic() -> Nat { 42 }\n").unwrap();

    // Synthetic broken files exercising every diagnostic path.
    let broken_cases: &[(&str, &str)] = &[
        (
            "mismatch_with_std.hthr",
            "import std::core::bool;\nfn bad() -> Nat { true }\n",
        ),
        (
            "refl_unequal.hthr",
            "theorem nope: 1 == 2 { Refl() }\n",
        ),
        (
            "unknown_name.hthr",
            "fn bad() -> Nat { no_such_fn }\n",
        ),
        (
            "missing_import.hthr",
            "import does_not_exist;\nfn f() -> Nat { 0 }\n",
        ),
        (
            "bad_selective_import.hthr",
            "import helper::{missing_sym};\nfn f() -> Nat { 0 }\n",
        ),
        (
            "syntax_err.hthr",
            "fn broken(x: Nat -> Nat { x }\n",
        ),
        (
            "late_import.hthr",
            "fn a() -> Nat { 0 }\nimport helper;\n",
        ),
        (
            "hole_err.hthr",
            "theorem h(a: Nat): a == a { ?goal }\n",
        ),
    ];

    let mut good_files = vec![
        root.join("examples/first-steps/add.hthr"),
        root.join("examples/first-steps/omega_fixed.hthr"),
        root.join("lib/std/core/bool.hthr"),
        root.join("lib/std/core/option.hthr"),
        root.join("lib/std/core/result.hthr"),
        root.join("lib/std/core/pair.hthr"),
        root.join("lib/std/core/logic.hthr"),
    ];
    good_files.push(helper.clone());

    let mut broken_files = vec![
        root.join("examples/first-steps/omega_broken.hthr"),
        root.join("examples/first-steps/hole.hthr"),
    ];
    for (name, src) in broken_cases {
        let p = dir.join(name);
        fs::write(&p, src).unwrap();
        broken_files.push(p);
    }

    let mut client = LspClient::start(&[]);

    for path in &good_files {
        let out = run_heather_check(path, &cache);
        assert!(
            out.status.success(),
            "expected heather check to pass on {}: {}",
            path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        let text = fs::read_to_string(path).unwrap();
        let uri = uri_of(path);
        client.open(&uri, &text);
        let diags = client.diagnostics(&uri);
        assert!(
            diags.is_empty(),
            "LSP disagreed with heather check on good file {}: {diags:?}",
            path.display()
        );
        client.close(&uri);
        let _ = client.diagnostics(&uri);
    }

    for path in &broken_files {
        let out = run_heather_check(path, &cache);
        assert!(
            !out.status.success(),
            "expected heather check to fail on {}",
            path.display()
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        let (cli_line, cli_col, cli_msg) = parse_cli_error(&stderr);

        let text = fs::read_to_string(path).unwrap();
        let uri = uri_of(path);
        client.open(&uri, &text);
        let diags = client.diagnostics(&uri);
        let first_err = diags
            .iter()
            .find(|d| d["severity"] == 1)
            .unwrap_or_else(|| {
                panic!(
                    "LSP reported no error on broken file {} (CLI said {cli_line}:{cli_col}: {cli_msg})",
                    path.display()
                )
            });

        let lsp_line = first_err["range"]["start"]["line"].as_u64().unwrap() as usize + 1;
        let lsp_col = first_err["range"]["start"]["character"].as_u64().unwrap() as usize + 1;
        let lsp_msg = first_err["message"].as_str().unwrap();

        assert_eq!(
            (lsp_line, lsp_col),
            (cli_line, cli_col),
            "location mismatch on {}:\nCLI: {cli_line}:{cli_col}: {cli_msg}\nLSP: {lsp_line}:{lsp_col}: {lsp_msg}",
            path.display()
        );
        assert_eq!(
            lsp_msg,
            cli_msg,
            "message mismatch on {}:\nCLI:\n{cli_msg}\nLSP:\n{lsp_msg}",
            path.display()
        );

        client.close(&uri);
        let _ = client.diagnostics(&uri);
    }

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn unsaved_typing_and_unsaved_imported_overlay() {
    let dir = temp_dir("unsaved");
    let helper_path = dir.join("helper.hthr");
    let main_path = dir.join("main.hthr");
    let helper_disk = "fn val() -> Nat { 7 }\n";
    let main_disk = "import helper;\nfn use_val() -> Nat { val() }\n";
    fs::write(&helper_path, helper_disk).unwrap();
    fs::write(&main_path, main_disk).unwrap();

    let helper_uri = uri_of(&helper_path);
    let main_uri = uri_of(&main_path);

    let mut client = LspClient::start(&[]);
    client.open(&main_uri, main_disk);
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // Edit main.hthr in memory (without saving!) to introduce an error, then fix it.
    client.change(&main_uri, 2, "import helper;\nimport std::core::bool;\nfn use_val() -> Nat { true }\n");
    let diags = client.diagnostics(&main_uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0]["message"].as_str().unwrap().contains("type mismatch"), "{diags:?}");

    client.change(&main_uri, 3, main_disk);
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // Open helper.hthr and change its signature in memory (unsaved!).
    client.open(&helper_uri, helper_disk);
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());

    client.change(&helper_uri, 2, "fn val(x: Nat) -> Nat { x }\n");
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());
    // main.hthr imports helper.hthr, so main.hthr must be re-checked against the unsaved edit.
    let main_diags = client.diagnostics(&main_uri);
    assert_eq!(main_diags.len(), 1, "expected error in main after unsaved helper edit: {main_diags:?}");

    // Closing helper.hthr reverts main.hthr back to the on-disk helper.hthr.
    client.close(&helper_uri);
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn continues_past_errors_restates_broken_theorems_and_suppresses_cascades() {
    let dir = temp_dir("recovery");
    let path = dir.join("recovery.hthr");
    let src = "\
theorem broken_thm(n: Nat): n == n { 0 }

theorem uses_broken_thm(n: Nat): n == n { broken_thm(n) }

fn broken_fn() -> Nat { no_such_var }

fn uses_broken_fn() -> Nat { broken_fn() }

theorem second_independent_error: 1 == 2 { Refl() }
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start(&[]);
    client.open(&uri, src);
    let diags = client.diagnostics(&uri);

    let errors: Vec<&Value> = diags.iter().filter(|d| d["severity"] == 1).collect();
    let hints: Vec<&Value> = diags.iter().filter(|d| d["severity"] == 4).collect();

    // 1. broken_thm fails (Error), uses_broken_thm succeeds (0 diagnostics),
    // 2. broken_fn fails (Error), uses_broken_fn gets Hint (not Error!),
    // 3. second_independent_error fails (Error, not hidden by earlier failures!).
    assert_eq!(errors.len(), 3, "expected 3 errors, got diagnostics: {diags:#?}");
    assert_eq!(hints.len(), 1, "expected 1 cascade hint, got diagnostics: {diags:#?}");
    assert!(
        hints[0]["message"].as_str().unwrap().contains("broken_fn"),
        "hint should name broken_fn: {:?}",
        hints[0]
    );
    // Verify the three error lines are lines 0, 4, 8 (0-based).
    let err_lines: Vec<u64> = errors
        .iter()
        .map(|d| d["range"]["start"]["line"].as_u64().unwrap())
        .collect();
    assert_eq!(err_lines, vec![0, 4, 8], "errors: {errors:#?}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn syntax_error_does_not_hide_later_type_errors() {
    let dir = temp_dir("syntax-recovery");
    let path = dir.join("mix.hthr");
    let src = "\
fn broken_syntax(x: Nat -> Nat { x }

fn good(x: Nat) -> Nat { x }

theorem later_bad: 1 == 2 { Refl() }
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);

    let mut client = LspClient::start(&[]);
    client.open(&uri, src);
    let diags = client.diagnostics(&uri);

    assert_eq!(diags.len(), 2, "expected syntax error + later type error: {diags:#?}");
    assert_eq!(diags[0]["range"]["start"]["line"], 0);
    assert_eq!(diags[1]["range"]["start"]["line"], 4);

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}
