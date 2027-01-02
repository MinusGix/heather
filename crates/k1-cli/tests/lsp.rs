//! The language server as an editor sees it: errors while typing, stopping,
//! goals and hover, navigation, completion and formatting.
#![forbid(unsafe_code)]

use serde_json::{Value, json};
use std::collections::VecDeque;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

fn heather_bin() -> PathBuf { PathBuf::from(env!("CARGO_BIN_EXE_heather")) }

fn repo_root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2).unwrap().to_owned() }

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("heather-lsp-{label}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir.canonicalize().unwrap()
}

struct LspClient {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    notifications: VecDeque<Value>,
    /// The error of the last request.
    refused: Value,
}

impl LspClient {
    fn start(args: &[&str]) -> Self { Self::with(args, json!({ "capabilities": {} }), &[]) }

    fn start_in(root: &Path) -> Self { Self::with(&[], json!({ "rootUri": uri_of(root), "capabilities": {} }), &[]) }

    fn with(args: &[&str], params: Value, env: &[(&str, &Path)]) -> Self {
        let mut child = Command::new(heather_bin())
            .arg("lsp")
            .args(args)
            .env("HEATHER_LIB_DIR", repo_root().join("lib"))
            .envs(env.iter().copied())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("start heather lsp");
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        let mut client = Self { child, input, output, notifications: VecDeque::new(), refused: Value::Null };
        let able = client.request(1, "initialize", params)["capabilities"].take();
        for what in ["hover", "definition", "references", "documentSymbol", "workspaceSymbol", "documentFormatting"] {
            assert_eq!(able[format!("{what}Provider")], json!(true), "{what}");
        }
        assert!(able["completionProvider"].is_object() && able["codeActionProvider"].is_object());
        assert_eq!(able["renameProvider"], json!({ "prepareProvider": true }));
        assert_eq!(able["experimental"]["goalProvider"], json!("heather/goal"));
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
                self.refused = msg["error"].clone();
                return msg["result"].clone();
            }
            self.notifications.push_back(msg);
        }
    }

    fn diagnostic_report(&mut self, uri: &str) -> Value {
        loop {
            let mut msg = match self.notifications.pop_front() {
                Some(m) => m,
                None => self.receive(),
            };
            if msg["method"] == "textDocument/publishDiagnostics" && msg["params"]["uri"] == uri {
                return msg["params"].take();
            }
        }
    }

    fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        self.diagnostic_report(uri)["diagnostics"].as_array().unwrap().clone()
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
    let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    heather_k1_lsp::protocol::uri_from_path(&canon)
}

fn at(uri: &str, line: u32, character: u32) -> Value {
    json!({
        "textDocument": { "uri": uri },
        "position": { "line": line, "character": character }
    })
}

fn labels(resp: &Value) -> Vec<String> {
    resp.as_array()
        .unwrap()
        .iter()
        .map(|i| i["label"].as_str().unwrap().to_owned())
        .collect()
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
        assert!(diags.is_empty(), "LSP disagreed with heather check on good file {}: {diags:?}", path.display());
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
    // Make the disk copy old enough to trust its timestamp on a second
    // read. It must never stand for the unsaved text after the close.
    fs::File::options().write(true).open(&helper_path).unwrap()
        .set_modified(std::time::SystemTime::now() - Duration::from_secs(60)).unwrap();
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
    let mut diags = client.diagnostics(&uri);
    // The kernel can't be interrupted. On a busy machine it takes so long that the
    // server starts its worker again, and first reports the slow one alone. A
    // question is answered when the rest is checked too.
    client.request(2, "textDocument/hover", at(&uri, 0, 4));
    if client.notifications.iter().any(|m| m["method"] == "textDocument/publishDiagnostics") { diags = client.diagnostics(&uri); }
    assert_eq!(diags.len(), 2, "{diags:#?}");
    assert!(diags[0]["message"].as_str().unwrap().contains("time limit"), "{diags:#?}");
    assert!(diags[1]["message"].as_str().unwrap().contains("Refl()"), "{diags:#?}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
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

    let mut client = LspClient::start(&[]);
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
fn a_loop_shows_what_it_keeps() {
    let dir = temp_dir("kept");
    let path = dir.join("search.hthr");
    let src = "\
import std::std;
import std::word;

fn search(xs: List<u32>, key: u32) → ℕ {
    let mut lo := 0;
    let mut hi := xs.len();
    while lo < hi {
        let m := (lo + hi) / 2;
        if xs[m] < key { lo := m + 1; } else { hi := m; }
    }
    lo
}

theorem search_ends(xs: List<u32>, key: u32): search(xs, key) <= xs.len() {
    rw(search);
    apply Loop::keeps(search::loop(xs, key), λ now => 0 <= now.lo);
    ?round := λ now more so_far => by omega;
    ?end := λ now over so_far => (by omega);
}
";
    fs::write(&path, src).unwrap();
    let uri = uri_of(&path);
    let mut client = LspClient::start(&[]);
    client.open(&uri, src);
    assert_eq!(client.diagnostics(&uri).len(), 1, "`now.lo <= xs.len()` doesn't follow, and all else is right");

    // On `m` in `xs[m]`. Only what the program needs, and none of the other guesses.
    let inside = client.request(2, "heather/goal", at(&uri, 8, 14));
    let shown = inside["rendered"].as_str().unwrap_or_default();
    assert!(shown.contains("\nthe loop keeps : hi <= xs.len()\n") && shown.contains("\nm : ") && !shown.contains('@'), "{inside:#}");
    let hover = client.request(3, "textDocument/hover", at(&uri, 6, 10));
    let text = hover["contents"]["value"].as_str().unwrap_or_default();
    assert!(!text.contains('@'), "{hover:#}");
    // On `omega`, in the round of a proof about the loop.
    let proof = client.request(4, "heather/goal", at(&uri, 16, 40));
    let shown = proof["rendered"].as_str().unwrap_or_default();
    assert!(shown.contains("\nnow : (lo: Nat, hi: Nat), and the loop keeps now.hi <= xs.len()\n"), "{proof:#}");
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

    let mut client = LspClient::start(&[]);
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

    let mut client = LspClient::start(&[]);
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
    let mut client = LspClient::start(&[]);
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

#[test]
fn goto_definition_local_cross_file_dot_field_and_library() {
    let dir = temp_dir("def");
    let helper = dir.join("helper.hthr");
    let main = dir.join("main.hthr");
    let helper_src = "\
struct Point { x: Nat, y: Nat }

fn magic(n: Nat) -> Nat { n }
";
    let main_src = "\
import helper;
import std::core::bool;

fn local_use(p: Point, flag: Bool) -> Nat {
    let v := p.x;
    if flag { magic(v) } else { magic(0) }
}
";
    fs::write(&helper, helper_src).unwrap();
    fs::write(&main, main_src).unwrap();
    let helper_uri = uri_of(&helper);
    let main_uri = uri_of(&main);
    let bool_uri = uri_of(&repo_root().join("lib/std/core/bool.hthr"));

    let mut client = LspClient::start_in(&dir);
    client.open(&main_uri, main_src);
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // 1. Jump to local `let v` from `magic(v)` (line 5, col 20).
    let def_v = client.request(2, "textDocument/definition", at(&main_uri, 5, 20));
    assert_eq!(def_v["uri"], main_uri, "{def_v}");
    assert_eq!(def_v["range"]["start"]["line"], 4, "{def_v}");

    // 2. Jump to cross-file `magic` (line 5, col 15) -> helper.hthr line 2.
    let def_magic = client.request(3, "textDocument/definition", at(&main_uri, 5, 15));
    assert_eq!(def_magic["uri"], helper_uri, "{def_magic}");
    assert_eq!(def_magic["range"]["start"]["line"], 2, "{def_magic}");

    // 3. Jump to struct field `x` via dot `p.x` (line 4, col 15) -> helper.hthr line 0.
    let def_field = client.request(4, "textDocument/definition", at(&main_uri, 4, 15));
    assert_eq!(def_field["uri"], helper_uri, "{def_field}");
    assert_eq!(def_field["range"]["start"]["line"], 0, "{def_field}");

    // 4. Jump into `lib/` for `Bool` (line 3, col 30) -> lib/std/core/bool.hthr.
    let def_bool = client.request(5, "textDocument/definition", at(&main_uri, 3, 30));
    assert_eq!(def_bool["uri"], bool_uri, "{def_bool}");

    // 5. Jump from `import helper;` (line 0, col 8) -> helper.hthr line 0.
    let def_imp = client.request(6, "textDocument/definition", at(&main_uri, 0, 8));
    assert_eq!(def_imp["uri"], helper_uri, "{def_imp}");
    assert_eq!(def_imp["range"]["start"]["line"], 0, "{def_imp}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn find_references_local_and_cross_file() {
    let dir = temp_dir("refs");
    let helper = dir.join("helper.hthr");
    let main = dir.join("main.hthr");
    let other = dir.join("other.hthr");
    let helper_src = "\
// helper magic comment should not count as a reference
fn magic(n: Nat) -> Nat { n }
";
    let main_src = "\
import helper;
fn a(x: Nat) -> Nat {
    let y := magic(x);
    magic(y)
}
";
    let other_src = "\
import helper;
fn b() -> Nat { magic(1) }
";
    fs::write(&helper, helper_src).unwrap();
    fs::write(&main, main_src).unwrap();
    fs::write(&other, other_src).unwrap();
    let helper_uri = uri_of(&helper);
    let main_uri = uri_of(&main);
    let other_uri = uri_of(&other);

    let mut client = LspClient::start_in(&dir);
    client.open(&main_uri, main_src);
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // Local references for `y` (line 3, col 10), excluding declaration -> 1 use; including -> 2.
    let refs_local_excl = client.request(
        2,
        "textDocument/references",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 3, "character": 10 },
            "context": { "includeDeclaration": false }
        }),
    );
    assert_eq!(refs_local_excl.as_array().unwrap().len(), 1, "{refs_local_excl:#?}");

    let refs_local_incl = client.request(
        3,
        "textDocument/references",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 3, "character": 10 },
            "context": { "includeDeclaration": true }
        }),
    );
    assert_eq!(refs_local_incl.as_array().unwrap().len(), 2, "{refs_local_incl:#?}");

    // Cross-file references for `magic` (line 2, col 14):
    // 1 def in helper.hthr + 2 calls in main.hthr + 1 call in other.hthr = 4 total (comment ignored!).
    let refs_global = client.request(
        4,
        "textDocument/references",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 2, "character": 14 },
            "context": { "includeDeclaration": true }
        }),
    );
    let arr = refs_global.as_array().unwrap();
    assert_eq!(arr.len(), 4, "expected 4 references across 3 files: {arr:#?}");
    let uris: Vec<&str> = arr.iter().map(|r| r["uri"].as_str().unwrap()).collect();
    assert!(uris.contains(&helper_uri.as_str()));
    assert!(uris.contains(&main_uri.as_str()));
    assert!(uris.contains(&other_uri.as_str()));

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn document_outline_and_workspace_symbol_search() {
    let dir = temp_dir("symbols");
    let a = dir.join("alpha.hthr");
    let b = dir.join("beta.hthr");
    let a_src = "\
inductive Shade { Light, Dark }
namespace Palette {
    fn pick_shade(s: Shade) -> Shade { s }
}
";
    let b_src = "\
import alpha;
fn pick_default() -> Shade { Light }
";
    fs::write(&a, a_src).unwrap();
    fs::write(&b, b_src).unwrap();
    let a_uri = uri_of(&a);

    let mut client = LspClient::start_in(&dir);
    client.open(&a_uri, a_src);
    assert_eq!(client.diagnostics(&a_uri), Vec::<Value>::new());

    // Document outline for alpha.hthr.
    let outline = client.request(
        2,
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": a_uri } }),
    );
    let syms = outline.as_array().unwrap();
    assert_eq!(syms.len(), 2, "{syms:#?}");
    assert_eq!(syms[0]["name"], "Shade");
    assert_eq!(syms[0]["children"][0]["name"], "Light");
    assert_eq!(syms[0]["children"][1]["name"], "Dark");
    assert_eq!(syms[1]["name"], "Palette");
    assert_eq!(syms[1]["children"][0]["name"], "pick_shade");

    // Workspace symbol search for "pick" finds both `Palette::pick_shade` and `pick_default`.
    let found = client.request(3, "workspace/symbol", json!({ "query": "pick" }));
    let names: Vec<&str> = found
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, vec!["pick_default", "Palette::pick_shade"], "{found:#?}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn completion_type_colon_dot_expected_and_auto_import() {
    let dir = temp_dir("complete");
    let helper = dir.join("geometry.hthr");
    let main = dir.join("main.hthr");
    let helper_src = "\
struct Vec2 { dx: Nat, dy: Nat }

fn vec_norm_sq(v: Vec2) -> Nat { v.dx + v.dy }
";
    let main_src = "\
inductive Color { Red, Green, Blue }

struct Point { x: Nat, y: Nat }

fn Point::sum(p: Point) -> Nat { p.x + p.y }

fn use_color() -> Color { Red }

fn use_point(p: Point) -> Nat { p.x }
";
    fs::write(&helper, helper_src).unwrap();
    fs::write(&main, main_src).unwrap();
    let main_uri = uri_of(&main);

    let mut client = LspClient::start_in(&dir);
    client.open(&main_uri, main_src);
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // 1. `Color::` completion on a half-typed buffer.
    let typed_colon = main_src.replace("fn use_color() -> Color { Red }", "fn use_color() -> Color { Color::");
    client.change(&main_uri, 2, &typed_colon);
    let _ = client.diagnostics(&main_uri);
    let resp_colon = client.request(
        2,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 6, "character": 33 }
        }),
    );
    let colon_labels = labels(&resp_colon);
    assert!(colon_labels.contains(&"Red".to_owned()), "{colon_labels:?}");
    assert!(colon_labels.contains(&"Green".to_owned()), "{colon_labels:?}");
    assert!(colon_labels.contains(&"Blue".to_owned()), "{colon_labels:?}");

    // 2. Dot completion `p.` returns struct fields (`x`, `y`) and methods (`sum`).
    let typed_dot = main_src.replace("fn use_point(p: Point) -> Nat { p.x }", "fn use_point(p: Point) -> Nat { p.");
    client.change(&main_uri, 3, &typed_dot);
    let _ = client.diagnostics(&main_uri);
    let resp_dot = client.request(
        3,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 8, "character": 34 }
        }),
    );
    let dot_labels = labels(&resp_dot);
    assert!(dot_labels.contains(&"x".to_owned()), "{dot_labels:?}");
    assert!(dot_labels.contains(&"y".to_owned()), "{dot_labels:?}");
    assert!(dot_labels.contains(&"sum".to_owned()), "{dot_labels:?}");

    // 3. Expected-type completion puts `Color` constructors (`Red`, `Green`, `Blue`) at the top.
    let typed_exp = main_src.replace("fn use_color() -> Color { Red }", "fn use_color() -> Color { ");
    client.change(&main_uri, 4, &typed_exp);
    let _ = client.diagnostics(&main_uri);
    let resp_exp = client.request(
        4,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 6, "character": 26 }
        }),
    );
    let exp_labels = labels(&resp_exp);
    let top3: Vec<&str> = exp_labels.iter().take(3).map(String::as_str).collect();
    assert_eq!(top3, vec!["Blue", "Green", "Red"], "expected Color ctors first: {exp_labels:?}");

    // 4. Auto-import completion for an unimported project symbol (`vec_norm_sq` in `geometry.hthr`).
    let typed_auto = format!("{main_src}\nfn call_unimported() -> Nat {{ vec_n }}\n");
    client.change(&main_uri, 5, &typed_auto);
    let _ = client.diagnostics(&main_uri);
    let resp_auto = client.request(
        5,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 10, "character": 35 }
        }),
    );
    let vec_item = resp_auto
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["label"] == "vec_norm_sq")
        .unwrap_or_else(|| panic!("expected auto-import for vec_norm_sq: {resp_auto:#?}"));
    let edits = vec_item["additionalTextEdits"].as_array().unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["newText"], "import geometry;\n");

    // 5. Auto-import completion from the standard library (`Bool` -> `import std::core::bool;\n`).
    let typed_std = format!("{main_src}\nfn need_bool(b: Boo) -> Nat {{ 0 }}\n");
    client.change(&main_uri, 6, &typed_std);
    let _ = client.diagnostics(&main_uri);
    let resp_std = client.request(
        6,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 10, "character": 19 }
        }),
    );
    let bool_item = resp_std
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["label"] == "Bool")
        .unwrap_or_else(|| panic!("expected stdlib auto-import for Bool: {resp_std:#?}"));
    let std_edits = bool_item["additionalTextEdits"].as_array().unwrap();
    assert_eq!(std_edits.len(), 1);
    assert_eq!(std_edits[0]["newText"], "import std::core::bool;\n");

    // 6. `import ` path completion finds stdlib (`std::core::bool`).
    let typed_imp = "import std::core::bo\n";
    client.change(&main_uri, 7, typed_imp);
    let _ = client.diagnostics(&main_uri);
    let resp_imp = client.request(
        7,
        "textDocument/completion",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 0, "character": 20 }
        }),
    );
    let imp_labels = labels(&resp_imp);
    assert!(imp_labels.contains(&"std::core::bool".to_owned()), "{imp_labels:?}");

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn formatting_matches_heather_fmt_exactly() {
    let dir = temp_dir("fmt");
    let file = dir.join("ugly.hthr");
    let ugly = "fn   double( x : Nat ) -> Nat {\n    x   +   x\n}\n";
    fs::write(&file, ugly).unwrap();
    let uri = uri_of(&file);

    // Run `heather fmt` CLI on the same file to obtain ground truth.
    let cli = Command::new(heather_bin())
        .args(["fmt", file.to_str().unwrap()])
        .output()
        .expect("run heather fmt");
    assert!(cli.status.success(), "heather fmt failed: {:?}", cli);
    let cli_formatted = String::from_utf8(cli.stdout).unwrap();

    let mut client = LspClient::start_in(&dir);
    client.open(&uri, ugly);
    let _ = client.diagnostics(&uri);

    let edits = client.request(
        2,
        "textDocument/formatting",
        json!({
            "textDocument": { "uri": uri },
            "options": { "tabSize": 4, "insertSpaces": true }
        }),
    );
    let arr = edits.as_array().unwrap();
    assert_eq!(arr.len(), 1, "{arr:#?}");
    assert_eq!(arr[0]["newText"].as_str().unwrap(), cli_formatted);

    // Applying the formatted text and formatting again returns no edits.
    client.change(&uri, 2, &cli_formatted);
    let _ = client.diagnostics(&uri);
    let edits_clean = client.request(
        3,
        "textDocument/formatting",
        json!({
            "textDocument": { "uri": uri },
            "options": { "tabSize": 4, "insertSpaces": true }
        }),
    );
    assert_eq!(edits_clean.as_array().unwrap().len(), 0);

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

/// Nothing in `f"…"` says the name of the class that it uses.
#[test]
fn a_text_with_values_uses_its_import() {
    let dir = temp_dir("format-import");
    let main = dir.join("main.hthr");
    let source = "import std::text::show;\nimport other;\n\nfn unread<A>(it: A) → Nat { 0 }\n\nfn unseen(many: Nat) → Nat { unread(f\"{many}\") }\n";
    fs::write(&main, source).unwrap();
    fs::write(dir.join("other.hthr"), "fn helper(n: Nat) → Nat { n }\n").unwrap();
    let uri = uri_of(&main);
    let mut client = LspClient::start_in(&dir);
    client.open(&uri, source);
    let found = client.diagnostics(&uri);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!((&found[0]["code"], &found[0]["range"]["start"]["line"]), (&json!("unused-import"), &json!(1)));
}

/// The editor shows each place once.
#[test]
fn a_call_without_its_brackets_is_an_error() {
    let dir = temp_dir("brackets");
    fs::create_dir_all(&dir).unwrap();
    let main = dir.join("main.hthr");
    let source = "\
struct Two { left: Nat, right: Nat }
fn Point -> Type { Two }
fn Two::sum(t: Two) -> Nat { t.left }
namespace Two(t: Point()) {
    fn first -> Nat { t.sum }
    fn second -> Nat { t.sum() }
}
";
    fs::write(&main, source).unwrap();
    let uri = uri_of(&main);
    let mut client = LspClient::start_in(&dir);
    client.open(&uri, source);
    let found: Vec<_> = client.diagnostics(&uri).iter()
        .map(|d| (d["severity"].as_u64().unwrap(), d["range"]["start"]["line"].as_u64().unwrap(), d["message"].as_str().unwrap().to_owned())).collect();
    assert_eq!(found, [
        (1, 3, "`Point` is a value and takes nothing: write `Point`".to_owned()),
        (1, 4, "`sum` is a function: write `t.sum()`".to_owned()),
    ]);
}

#[test]
fn unused_import_warning_and_quick_fixes() {
    let dir = temp_dir("quickfix");
    let a = dir.join("mod_a.hthr");
    let b = dir.join("mod_b.hthr");
    let c = dir.join("mod_c.hthr");
    let main = dir.join("main.hthr");
    fs::write(&a, "fn helper_a(n: Nat) -> Nat { n }\n").unwrap();
    fs::write(&b, "fn helper_b(n: Nat) -> Nat { n + 1 }\n").unwrap();
    fs::write(&c, "fn helper_c(n: Nat) -> Nat { n + 2 }\n").unwrap();
    let main_src = "\
import mod_a;
import mod_b;
import mod_c;

fn run(n: Nat) -> Nat { helper_a(n) }
";
    fs::write(&main, main_src).unwrap();
    let main_uri = uri_of(&main);

    let mut client = LspClient::start_in(&dir);
    client.open(&main_uri, main_src);
    let diags = client.diagnostics(&main_uri);

    // Expect warnings ONLY on `mod_b` (line 1) and `mod_c` (line 2), never on used `mod_a`.
    assert_eq!(diags.len(), 2, "expected 2 unused-import warnings: {diags:#?}");
    for d in &diags {
        assert_eq!(d["severity"], 2);
        assert_eq!(d["code"], "unused-import");
    }
    assert_eq!(diags[0]["range"]["start"]["line"], 1);
    assert_eq!(diags[1]["range"]["start"]["line"], 2);

    // Request code actions on line 1 (`import mod_b;`).
    let actions = client.request(
        2,
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": main_uri },
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": 12 }
            },
            "context": { "diagnostics": diags }
        }),
    );
    let arr = actions.as_array().unwrap();
    assert_eq!(arr.len(), 2, "expected single + remove-all quick fixes: {arr:#?}");
    assert_eq!(arr[0]["title"], "Remove unused import `mod_b`");
    assert_eq!(arr[0]["kind"], "quickfix");
    let single_edits = arr[0]["edit"]["changes"][&main_uri].as_array().unwrap();
    assert_eq!(single_edits.len(), 1);
    assert_eq!(single_edits[0]["range"]["start"]["line"], 1);
    assert_eq!(single_edits[0]["range"]["end"]["line"], 2);
    assert_eq!(single_edits[0]["newText"], "");

    assert_eq!(arr[1]["title"], "Remove all unused imports");
    let all_edits = arr[1]["edit"]["changes"][&main_uri].as_array().unwrap();
    assert_eq!(all_edits.len(), 2);

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_missing_bound_has_a_quick_fix() {
    let dir = temp_dir("missing-bound");
    let main = dir.join("main.hthr");
    let source = "import std::finite::compare;\n\nfn larger<A: Order>(x, y: A) → A { if x < y { y } else { x } }\n";
    fs::write(&main, source).unwrap();
    let uri = uri_of(&main);
    let mut client = LspClient::start_in(&dir);
    client.open(&uri, source);
    let found = client.diagnostics(&uri);
    assert_eq!(found.len(), 1, "{found:#?}");
    let actions = client.request(2, "textDocument/codeAction", json!({
        "textDocument": { "uri": uri }, "range": found[0]["range"], "context": { "diagnostics": found }
    }));
    assert_eq!(actions.as_array().unwrap().len(), 1, "{actions:#?}");
    assert_eq!(actions[0]["title"], "Add `Decidable(<)` to `A`");
    assert_eq!(actions[0]["edit"]["changes"][&uri], json!([{
        "range": { "start": { "line": 2, "character": 18 }, "end": { "line": 2, "character": 18 } }, "newText": " + Decidable(<)"
    }]));
    let fixed = source.replace("A: Order", "A: Order + Decidable(<)");
    client.change(&uri, 2, &fixed);
    let left = client.diagnostics(&uri);
    assert!(left.is_empty(), "{left:#?}");
}

/// Theorems on which the kernel spends about a second each.
fn slow(steps: u32, count: u32) -> String {
    let mut text = format!("fn countdown(m: Nat, acc: Nat) -> Nat {{ match m {{ Zero => acc, Succ(_, ih) => ih, }} }}
fn burn(n: Nat) -> Nat {{ match n {{ Zero => 0, Succ(_, ih) => countdown({steps}, ih), }} }}\n");
    for i in 0..count { text += &format!("theorem slow{i}: burn({}) == 0 {{ Refl() }}\n", steps + i); }
    text
}

#[test]
fn a_change_reaches_files_that_import_it_through_another() {
    let dir = temp_dir("through");
    let [base, middle, user] = ["base", "middle", "user"].map(|name| dir.join(format!("{name}.hthr")));
    let base_text = "fn same(n: Nat) -> Nat { n }\n";
    let middle_text = "import base;\nfn middle(n: Nat) -> Nat { same(n) }\n";
    let user_text = "import middle;\ntheorem user(n: Nat): middle(n) == n { Refl() }\n";
    for (path, text) in [(&base, base_text), (&middle, middle_text), (&user, user_text)] { fs::write(path, text).unwrap(); }
    let (base_uri, user_uri) = (uri_of(&base), uri_of(&user));
    let mut client = LspClient::start_in(&dir);
    client.open(&user_uri, user_text);
    assert_eq!(client.diagnostics(&user_uri), Vec::<Value>::new());
    // Only the editor has the new text.
    client.open(&base_uri, base_text);
    client.change(&base_uri, 2, "fn same(n: Nat) -> Nat { Succ(n) }\n");
    while client.diagnostics(&user_uri).is_empty() {}
    client.change(&base_uri, 3, base_text);
    while !client.diagnostics(&user_uri).is_empty() {}
    // Something else writes the file.
    client.close(&base_uri);
    fs::write(&base, "fn same(n: Nat) -> Nat { Succ(n) }\n").unwrap();
    client.send(json!({ "jsonrpc": "2.0", "method": "workspace/didChangeWatchedFiles",
        "params": { "changes": [{ "uri": base_uri, "type": 2 }] } }));
    while client.diagnostics(&user_uri).is_empty() {}
    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn an_edit_elsewhere_goes_first_and_the_slow_file_is_finished_after_it() {
    let dir = temp_dir("elsewhere");
    let [slow_path, other] = ["slow", "other"].map(|name| dir.join(format!("{name}.hthr")));
    let slow_text = slow(2500, 3) + "theorem wrong: 1 == 2 { Refl() }\n";
    let (slow_uri, other_uri) = (uri_of(&slow_path), uri_of(&other));
    let mut client = LspClient::start_in(&dir);
    client.open(&other_uri, "fn f -> Nat { 0 }\n");
    assert_eq!(client.diagnostics(&other_uri), Vec::<Value>::new());
    client.open(&slow_uri, &slow_text);
    std::thread::sleep(Duration::from_millis(150));
    // The answer must not wait for the kernel, which nothing interrupts.
    let asked = Instant::now();
    client.change(&other_uri, 2, "fn f -> Nat { no_such }\n");
    let msg = loop {
        let msg = client.receive();
        if msg["method"] == "textDocument/publishDiagnostics" { break msg }
    };
    let waited = asked.elapsed();
    assert_eq!(msg["params"]["uri"], json!(other_uri), "the slow file came first: {msg}");
    assert_eq!(msg["params"]["version"], json!(2));
    assert!(waited < Duration::from_secs(1), "{waited:?}");
    // The supervisor can first send an unversioned timeout for each slow
    // theorem. The worker reports the version when it finishes the file.
    let mut report = client.diagnostic_report(&slow_uri);
    for _ in 0..3 {
        if report["version"].is_number() { break }
        let warning = &report["diagnostics"][0]["message"];
        assert!(warning.as_str().is_some_and(|text| text.contains("time limit")), "{report:#?}");
        report = client.diagnostic_report(&slow_uri);
    }
    assert_eq!(report["version"], json!(1), "{report:#?}");
    let diags = report["diagnostics"].as_array().unwrap();
    let lines: Vec<_> = diags.iter().map(|d| d["range"]["start"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines.last(), Some(&5), "{diags:#?}");
    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn questions_about_an_old_text_are_refused() {
    let dir = temp_dir("refused");
    let path = dir.join("main.hthr");
    let uri = uri_of(&path);
    let mut client = LspClient::start_in(&dir);
    client.open(&uri, &slow(2500, 2));
    let hover = |id: u64| json!({ "jsonrpc": "2.0", "id": id, "method": "textDocument/hover", "params": at(&uri, 0, 4) });
    client.send(hover(20));
    client.send(hover(21));
    client.send(json!({ "jsonrpc": "2.0", "method": "$/cancelRequest", "params": { "id": 20 } }));
    client.change(&uri, 2, "fn f(n: Nat) -> Nat { n }\n");
    client.send(hover(22));
    let mut codes = vec![];
    while codes.len() < 3 {
        let msg = client.receive();
        if let Some(id) = msg["id"].as_u64() { codes.push((id, msg["error"]["code"].as_i64())); }
    }
    assert_eq!(codes, [(20, Some(-32800)), (21, Some(-32801)), (22, None)]);
    let _ = client.request(30, "heather/no-such-request", json!({}));
    assert_eq!(client.refused["code"], json!(-32601));
    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn nothing_is_left_behind_unless_a_cache_is_named() {
    let (dir, temp) = (temp_dir("scratch"), temp_dir("scratch-tmp"));
    let path = dir.join("main.hthr");
    let text = "import std::core::bool;\nfn f(b: Bool) -> Bool { b }\n";
    let cache = dir.join("kept");
    for named in [false, true] {
        let args = ["--cache", cache.to_str().unwrap()];
        let mut client = LspClient::with(if named { &args } else { &[] }, json!({ "capabilities": {} }), &[("TMPDIR", &temp)]);
        client.open(&uri_of(&path), text);
        assert_eq!(client.diagnostics(&uri_of(&path)), Vec::<Value>::new());
        assert_eq!(fs::read_dir(&temp).unwrap().count(), usize::from(!named));
        client.shutdown();
        assert_eq!(fs::read_dir(&temp).unwrap().count(), 0);
        assert_eq!(heather_k1_modules::folder(&cache).join("segments").is_dir(), named);
    }
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&temp);
}

#[test]
fn definitions_follow_the_elaborator_and_not_the_spelling() {
    let dir = temp_dir("meaning");
    // Two imports have a `size`, and only one of them is in scope.
    let files = [
        ("first", "struct Box { size: Nat }\nfn size(n: Nat) -> Nat { n }\nfn Box::twice(b: Box) -> Nat { b.size + b.size }\nfn Small(n: Nat) → Sort { n = 0 }\ntheorem Small::weaken(n: Nat, h: Small(n)): Small(n) { h }\n"),
        ("second", "// The one that is meant.\nfn size(n: Nat) -> Nat { Succ(n) }\ninductive Way { Up, Down }\n"),
    ];
    for (name, text) in files { fs::write(dir.join(format!("{name}.hthr")), text).unwrap(); }
    let main = "\
import first::{Box, Box::twice, Small, Small::weaken};
import second;
import std::core::logic;
fn a -> Nat { size(1) }
fn b(x: Box) -> Nat { x.size + x.twice() }
fn c(w: Way) -> Nat { match w { Up => 0, Down => 1 } }
theorem d({ P, Q: Sort }, h: P ∧ Q): P { h.left }
theorem e(n: Nat, few: Small(n)): Small(n) { few.weaken }
fn f(x: Box) -> Nat { match x { Box::mk(size := inner) => inner } }
";
    let uri = uri_of(&dir.join("main.hthr"));
    let mut client = LspClient::start_in(&dir);
    client.open(&uri, main);
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());
    let place = |needle: &str, skip: usize| {
        let byte = main.find(needle).unwrap() + skip;
        let line = main[..byte].matches('\n').count();
        let start = main[..byte].rfind('\n').map_or(0, |i| i + 1);
        at(&uri, line as u32, main[start..byte].encode_utf16().count() as u32)
    };
    let logic = fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/core/logic.hthr")).unwrap();
    let left = logic[..logic.find("struct And<").unwrap()].matches('\n').count() + 1;
    let cases = [
        ("size(1)", 1, "second.hthr", 1, 3),
        ("x.size", 3, "first.hthr", 0, 13),
        ("x.twice", 3, "first.hthr", 2, 8),
        ("Down =>", 1, "second.hthr", 2, 20),
        ("h.left", 3, "logic.hthr", left, 4),
        // The type of `few` is a definition, and the method belongs to its name.
        ("few.weaken", 5, "first.hthr", 4, 15),
        ("=> inner", 4, "main.hthr", 8, 48),
    ];
    for (id, (needle, skip, file, line, character)) in (10..).zip(cases) {
        let found = client.request(id, "textDocument/definition", place(needle, skip));
        assert!(found["uri"].as_str().is_some_and(|uri| uri.ends_with(file)), "{needle}: {found}");
        assert_eq!(found["range"]["start"], json!({ "line": line, "character": character }), "{needle}: {found}");
    }
    // The comment comes from the same declaration.
    let hover = client.request(30, "textDocument/hover", place("size(1)", 1));
    assert!(hover["contents"]["value"].as_str().unwrap().contains("The one that is meant."), "{hover}");
    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

fn apply_lsp_edits(source: &str, edits: &[Value]) -> String {
    let mut spans: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let start = heather_k1_lsp::protocol::byte_at(
                source,
                e["range"]["start"]["line"].as_u64().unwrap() as u32,
                e["range"]["start"]["character"].as_u64().unwrap() as u32,
            );
            let end = heather_k1_lsp::protocol::byte_at(
                source,
                e["range"]["end"]["line"].as_u64().unwrap() as u32,
                e["range"]["end"]["character"].as_u64().unwrap() as u32,
            );
            (start, end, e["newText"].as_str().unwrap())
        })
        .collect();
    spans.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out = String::new();
    let mut cur = 0usize;
    for (s, e, repl) in spans {
        out.push_str(&source[cur..s]);
        out.push_str(repl);
        cur = e;
    }
    out.push_str(&source[cur..]);
    out
}

#[test]
fn lsp_exact_references_prepare_rename_and_namespace_move() {
    let dir = temp_dir("lsp-rename");
    let core_path = dir.join("core_m.hthr");
    let facade_path = dir.join("facade_m.hthr");
    let user_path = dir.join("user_m.hthr");
    let unrelated_path = dir.join("unrelated_m.hthr");

    let core_src = "struct Item { v: Nat }\nfn bump(it: Item) -> Nat { it.v + 1 }\n";
    let facade_src = "export import core_m;\n";
    let user_src = "import facade_m;\nfn run(it: Item) -> Nat { bump(it) }\n";
    let unrelated_src = "fn bump(n: Nat) -> Nat { n }\nfn other() -> Nat { bump(0) }\n";

    fs::write(&core_path, core_src).unwrap();
    fs::write(&facade_path, facade_src).unwrap();
    fs::write(&user_path, user_src).unwrap();
    fs::write(&unrelated_path, unrelated_src).unwrap();

    let core_uri = uri_of(&core_path);
    let user_uri = uri_of(&user_path);
    let unrelated_uri = uri_of(&unrelated_path);

    let mut client = LspClient::start_in(&dir);
    client.open(&user_uri, user_src);
    assert_eq!(client.diagnostics(&user_uri), Vec::<Value>::new());

    // 1. Exact cross-file references through transitive `export import` facade:
    // finds `core_m.hthr` + `user_m.hthr` and IGNORES `unrelated_m.hthr`!
    let refs = client.request(
        2,
        "textDocument/references",
        json!({
            "textDocument": { "uri": user_uri },
            "position": { "line": 1, "character": 28 },
            "context": { "includeDeclaration": true }
        }),
    );
    let arr = refs.as_array().unwrap();
    assert_eq!(arr.len(), 2, "expected exact 2 refs across facade: {arr:#?}");
    assert!(arr.iter().any(|r| r["uri"] == core_uri));
    assert!(arr.iter().any(|r| r["uri"] == user_uri));
    assert!(arr.iter().all(|r| r["uri"] != unrelated_uri));

    // 2. prepareRename on `bump` returns exact range & placeholder; on `import facade_m;` returns null.
    let prep_ok = client.request(3, "textDocument/prepareRename", at(&user_uri, 1, 28));
    assert_eq!(prep_ok["placeholder"], json!("bump"), "{prep_ok}");
    let prep_imp = client.request(4, "textDocument/prepareRename", at(&user_uri, 0, 9));
    assert!(prep_imp.is_null(), "import module path must not be renameable: {prep_imp}");

    // 3. Typing `Item::inc` in LSP `rename` moves `bump` into `Item::inc` across files!
    let edit = client.request(
        5,
        "textDocument/rename",
        json!({
            "textDocument": { "uri": user_uri },
            "position": { "line": 1, "character": 28 },
            "newName": "Item::inc"
        }),
    );
    let changes = edit["changes"].as_object().expect("WorkspaceEdit changes");
    assert!(changes.contains_key(&core_uri), "{changes:#?}");
    assert!(changes.contains_key(&user_uri), "{changes:#?}");
    assert!(!changes.contains_key(&unrelated_uri), "{changes:#?}");

    let new_core = apply_lsp_edits(core_src, changes[&core_uri].as_array().unwrap());
    let new_user = apply_lsp_edits(user_src, changes[&user_uri].as_array().unwrap());
    assert!(new_core.contains("fn Item::inc(it: Item)"), "{new_core}");
    assert!(new_user.contains("Item::inc(it)"), "{new_user}");

    // Apply edits in LSP and verify 0 diagnostics!
    client.open(&core_uri, &new_core);
    assert_eq!(client.diagnostics(&core_uri), Vec::<Value>::new());
    client.change(&user_uri, 2, &new_user);
    assert_eq!(client.diagnostics(&user_uri), Vec::<Value>::new());

    client.shutdown();
    let _ = fs::remove_dir_all(&dir);
}
