//! Step 4 LSP tests: go to definition (local, same-file, cross-file, dot field,
//! into `lib/`), find references, document outline, and workspace symbol search.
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
        "heather-lsp-step4-{label}-{}",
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
        assert_eq!(init["capabilities"]["definitionProvider"], json!(true));
        assert_eq!(init["capabilities"]["referencesProvider"], json!(true));
        assert_eq!(init["capabilities"]["documentSymbolProvider"], json!(true));
        assert_eq!(init["capabilities"]["workspaceSymbolProvider"], json!(true));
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
    let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    heather_k1_lsp::protocol::uri_from_path(&canon)
}

fn at(uri: &str, line: u32, character: u32) -> Value {
    json!({
        "textDocument": { "uri": uri },
        "position": { "line": line, "character": character }
    })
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

    let mut client = LspClient::start(&dir);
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

    let mut client = LspClient::start(&dir);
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

    let mut client = LspClient::start(&dir);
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
