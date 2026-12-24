//! Step 5 LSP tests: completion (`Type::`, `.`, expected type, auto-import,
//! `import `), formatting (exact match with `heather fmt`), and quick fixes
//! (remove one or all unused imports).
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
        "heather-lsp-step5-{label}-{}",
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
    fn start(root: &Path) -> Self {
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
        let init = client.request(
            1,
            "initialize",
            json!({ "rootUri": uri_of(root), "capabilities": {} }),
        );
        assert!(init["capabilities"]["completionProvider"].is_object());
        assert_eq!(init["capabilities"]["documentFormattingProvider"], json!(true));
        assert!(init["capabilities"]["codeActionProvider"].is_object());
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
                "contentChanges": [{ "text": text }]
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
    let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    heather_k1_lsp::protocol::uri_from_path(&canon)
}

fn labels(resp: &Value) -> Vec<String> {
    resp.as_array()
        .unwrap()
        .iter()
        .map(|i| i["label"].as_str().unwrap().to_owned())
        .collect()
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

    let mut client = LspClient::start(&dir);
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

    let mut client = LspClient::start(&dir);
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

    let mut client = LspClient::start(&dir);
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
