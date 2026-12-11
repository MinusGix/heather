//! The server over its real transport: a buffer opened, then hover and
//! `heather/goal` at positions in it, answered from the check's info tree
//! (docs/elaborator/info-tree-design.md).

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde_json::{Value, json};

struct Client {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    /// Notifications that arrived while a request waited for its answer.
    notifications: std::collections::VecDeque<Value>,
}

/// The server binary Cargo built for this test: in the profile directory
/// above the test's own `deps/` (`CARGO_BIN_EXE_heather-lsp` is not set for
/// this package's tests).
fn server() -> std::path::PathBuf {
    let test = std::env::current_exe().expect("the test's path");
    let profile = test.parent().and_then(|deps| deps.parent()).expect("target/<profile>/deps");
    let server = profile.join(format!("heather-lsp{}", std::env::consts::EXE_SUFFIX));
    assert!(server.exists(), "{} was not built", server.display());
    server
}

impl Client {
    fn start() -> Self {
        let mut child = Command::new(server())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("the server starts");
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Client { child, input, output, notifications: Default::default() }
    }

    fn send(&mut self, message: Value) {
        let body = serde_json::to_vec(&message).unwrap();
        write!(self.input, "Content-Length: {}\r\n\r\n", body.len()).unwrap();
        self.input.write_all(&body).unwrap();
        self.input.flush().unwrap();
    }

    fn receive(&mut self) -> Value {
        let mut length = 0;
        loop {
            let mut line = String::new();
            self.output.read_line(&mut line).unwrap();
            if line == "\r\n" {
                break;
            }
            if let Some(value) = line.strip_prefix("Content-Length:") {
                length = value.trim().parse().unwrap();
            }
        }
        let mut body = vec![0; length];
        self.output.read_exact(&mut body).unwrap();
        serde_json::from_slice(&body).unwrap()
    }

    /// Send request `id` and wait for its answer, keeping the notifications
    /// that come first.
    fn request(&mut self, id: u64, method: &str, params: Value) -> Value {
        self.send(json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let message = self.receive();
            if message.get("id") == Some(&json!(id)) {
                return message["result"].clone();
            }
            self.notifications.push_back(message);
        }
    }

    /// The next diagnostics of `uri`, kept or still to come.
    fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        loop {
            let message = match self.notifications.pop_front() {
                Some(message) => message,
                None => self.receive(),
            };
            if message["method"] == "textDocument/publishDiagnostics" && message["params"]["uri"] == uri {
                return message["params"]["diagnostics"].as_array().unwrap().clone();
            }
        }
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

const SOURCE: &str = "theorem s(x: Nat, y: Nat, h: x = y): Succ(x) = Succ(y) {\n    rewrite h;\n}\n";

fn opened(test: &str) -> (Client, String, std::path::PathBuf) {
    let dir = std::env::temp_dir().join(format!("heather-lsp-{test}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("succ.hthr");
    std::fs::write(&path, SOURCE).unwrap();
    let uri = format!("file://{}", path.display());
    let mut client = Client::start();
    client.request(1, "initialize", json!({ "rootUri": format!("file://{}", dir.display()), "capabilities": {} }));
    client.send(json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": uri, "languageId": "heather", "version": 1, "text": SOURCE } }
    }));
    (client, uri, dir)
}

fn at(uri: &str, line: u64, character: u64) -> Value {
    json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } })
}

#[test]
fn a_buffer_answers_hover_and_goal_requests() {
    let (mut client, uri, dir) = opened("hover");
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

    // Line 1 is `    rewrite h;`: `h` at column 12, the end of the line at 14.
    let hover = client.request(2, "textDocument/hover", at(&uri, 1, 12));
    let text = hover["contents"]["value"].as_str().expect("markdown");
    assert!(text.starts_with("```heather\nx = y\n```"), "{text}");
    assert!(text.contains("⊢ Succ(x) = Succ(y)"), "{text}");

    let after = client.request(3, "heather/goal", at(&uri, 1, 14));
    assert_eq!(after["goal"], "Succ(y) = Succ(y)");
    assert_eq!(after["context"][2], json!({ "name": "h", "type": "x = y" }));
    assert_eq!(after["rendered"], "x : Nat\ny : Nat\nh : x = y\n⊢ Succ(y) = Succ(y)");

    // Outside every declaration: nothing.
    assert_eq!(client.request(4, "heather/goal", at(&uri, 5, 0)), Value::Null);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn an_edit_is_checked_before_a_position_request_reads_it() {
    let (mut client, uri, dir) = opened("edit");
    client.diagnostics(&uri);
    let edited = SOURCE.replace("rewrite h;", "rewrite h;\n    nonsense");
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": edited }] }
    }));
    // The new line 2 is `    nonsense`: its goal is the rewritten one.
    let goal = client.request(5, "heather/goal", at(&uri, 2, 4));
    assert_eq!(goal["goal"], "Succ(y) = Succ(y)");
    let diagnostics = client.diagnostics(&uri);
    let nonsense = diagnostics
        .iter()
        .find(|d| d["message"].as_str().unwrap().contains("nonsense"))
        .unwrap_or_else(|| panic!("{diagnostics:?}"));
    // The code `heather check` prints (`docs/diagnostics/`), for the editor
    // to show and link.
    assert_eq!(nonsense["code"], "resolve/unbound", "{nonsense}");
    let _ = std::fs::remove_dir_all(dir);
}
