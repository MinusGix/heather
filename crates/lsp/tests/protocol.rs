//! The server over its real transport: a buffer opened, then hover and
//! `heather/goal` at positions in it, answered from the check's info tree
//! (docs/elaborator/info-tree-design.md).

use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;

use heather_cache::decl_cache::{DeclRecordCache, PsiHashIndex};
use heather_cache::module_image::ModuleCacheKey;
use heather_cli::loader;
use heather_elab::{Elaborator, LintProfile, ModuleDependencyIdentity};
use serde_json::{Value, json};

struct Client {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    /// Notifications that arrived while a request waited for its answer.
    notifications: std::collections::VecDeque<Value>,
}

/// Cargo does not expose CARGO_BIN_EXE_heather-lsp here. Test binaries
/// live under either <profile>/deps or <profile>/build/<crate>/<hash>/out.
fn server() -> PathBuf {
    let test = std::env::current_exe().expect("the test's path");
    let profile = test.ancestors()
        .find(|p| p.ends_with("deps") || p.ends_with("build"))
        .and_then(Path::parent)
        .expect("Cargo test profile directory");
    let server = profile.join(format!("heather-lsp{}", std::env::consts::EXE_SUFFIX));
    assert!(server.exists(), "{} was not built", server.display());
    server
}

impl Client {
    fn start() -> Self {
        Self::start_with_cache(None)
    }

    fn start_with_cache(cache_dir: Option<&Path>) -> Self {
        let mut cmd = Command::new(server());
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped());
        match cache_dir {
            Some(dir) => {
                cmd.env(heather_cache::CACHE_DIR_ENV, dir);
            }
            None => {
                cmd.env_remove(heather_cache::CACHE_DIR_ENV);
            }
        }
        let mut child = cmd.spawn().expect("the server starts");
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

fn temp_workspace(test: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("heather-lsp-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn start_with_files(test: &str, files: &[(&str, &str)], open_file: &str) -> (Client, Value, String, std::path::PathBuf) {
    let dir = temp_workspace(test);
    let mut opened_text = String::new();
    for (name, content) in files {
        let path = dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&path, content).unwrap();
        if *name == open_file {
            opened_text = (*content).to_string();
        }
    }
    let path = dir.join(open_file);
    let uri = format!("file://{}", path.display());
    let mut client = Client::start();
    let init = client.request(
        1,
        "initialize",
        json!({ "rootUri": format!("file://{}", dir.display()), "capabilities": {} }),
    );
    client.send(json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": uri, "languageId": "heather", "version": 1, "text": opened_text } }
    }));
    (client, init, uri, dir)
}

fn byte_at_utf16(source: &str, line: usize, character: usize) -> usize {
    let line_start = if line == 0 {
        0
    } else {
        match source.match_indices('\n').nth(line - 1) {
            Some((nl, _)) => nl + 1,
            None => return source.len(),
        }
    };
    let mut units = 0;
    for (offset, ch) in source[line_start..].char_indices() {
        if ch == '\n' || units + ch.len_utf16() > character {
            return line_start + offset;
        }
        units += ch.len_utf16();
    }
    source.len()
}

fn apply_workspace_edit(source: &str, uri: &str, edit: &Value) -> String {
    let edits = edit["changes"][uri].as_array().expect("workspace edit changes array");
    let mut spans: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let s_line = e["range"]["start"]["line"].as_u64().unwrap() as usize;
            let s_char = e["range"]["start"]["character"].as_u64().unwrap() as usize;
            let e_line = e["range"]["end"]["line"].as_u64().unwrap() as usize;
            let e_char = e["range"]["end"]["character"].as_u64().unwrap() as usize;
            (
                byte_at_utf16(source, s_line, s_char),
                byte_at_utf16(source, e_line, e_char),
                e["newText"].as_str().unwrap(),
            )
        })
        .collect();
    for win in spans.windows(2) {
        assert!(win[0].1 <= win[1].0, "edits must be sorted & non-overlapping: {spans:?}");
    }
    spans.reverse();
    let mut out = source.to_string();
    for (start, end, text) in spans {
        out.replace_range(start..end, text);
    }
    out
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

#[test]
fn initialize_advertises_code_action_completion_and_hover_capabilities() {
    let (mut client, init, uri, dir) = start_with_files(
        "caps",
        &[("main.hthr", "fn id(x: Nat) -> Nat { x }\n")],
        "main.hthr",
    );
    let caps = &init["capabilities"];
    assert_eq!(caps["hoverProvider"], json!(true), "{init}");
    assert_eq!(
        caps["codeActionProvider"],
        json!({ "codeActionKinds": ["quickfix"] }),
        "{init}"
    );
    assert_eq!(
        caps["completionProvider"],
        json!({ "triggerCharacters": [".", ":"] }),
        "{init}"
    );
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn code_actions_fix_single_multiple_and_selected_member_unused_imports() {
    let mod_a = "fn a_val() -> Nat { 1 }\n";
    let mod_b = "fn b_val() -> Nat { 2 }\n";
    let mod_m = "fn used() -> Nat { 3 }\nfn dead1() -> Nat { 4 }\nfn dead2() -> Nat { 5 }\n";
    let main_src = "\
import a;
import b;
import m::{used, dead1, dead2};

fn answer() -> Nat { used() }
";
    let (mut client, _init, uri, dir) = start_with_files(
        "code-actions",
        &[
            ("a.hthr", mod_a),
            ("b.hthr", mod_b),
            ("m.hthr", mod_m),
            ("main.hthr", main_src),
        ],
        "main.hthr",
    );
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 4, "expected 4 unused-import warnings, got: {diags:?}");
    for d in &diags {
        assert_eq!(d["code"], "lint/unused-import", "{d}");
    }

    // 1. Single unused import at line 0 (`import a;`): preferred single fix + remove-all fix.
    let actions_line0 = client.request(
        2,
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 9 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let actions_line0 = actions_line0.as_array().expect("actions array");
    let remove_a = actions_line0
        .iter()
        .find(|a| a["title"] == "Remove unused import `a`")
        .unwrap_or_else(|| panic!("missing single fix for `a`: {actions_line0:?}"));
    assert_eq!(remove_a["kind"], "quickfix");
    assert_eq!(remove_a["isPreferred"], true);
    let after_a = apply_workspace_edit(main_src, &uri, &remove_a["edit"]);
    assert_eq!(
        after_a,
        "import b;\nimport m::{used, dead1, dead2};\n\nfn answer() -> Nat { used() }\n"
    );

    // 2. Selected-member unused import on line 2 (`import m::{used, dead1, dead2};`).
    let actions_line2 = client.request(
        3,
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": 2, "character": 0 },
                "end": { "line": 2, "character": 31 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let actions_line2 = actions_line2.as_array().expect("actions array");
    let remove_dead1 = actions_line2
        .iter()
        .find(|a| a["title"] == "Remove unused imported name `dead1` from `m`")
        .unwrap_or_else(|| panic!("missing selected-member fix: {actions_line2:?}"));
    assert_eq!(remove_dead1["isPreferred"], true);
    let after_dead1 = apply_workspace_edit(main_src, &uri, &remove_dead1["edit"]);
    assert_eq!(
        after_dead1,
        "import a;\nimport b;\nimport m::{used, dead2};\n\nfn answer() -> Nat { used() }\n"
    );

    // 3. "Remove all unused imports" removes `a`, `b`, `dead1`, and `dead2` in one non-overlapping edit.
    let remove_all = actions_line0
        .iter()
        .find(|a| a["title"] == "Remove all unused imports")
        .unwrap_or_else(|| panic!("missing remove-all action: {actions_line0:?}"));
    let cleaned = apply_workspace_edit(main_src, &uri, &remove_all["edit"]);
    assert_eq!(cleaned, "import m::{used};\n\nfn answer() -> Nat { used() }\n");

    // Feeding the cleaned buffer back to the server yields zero diagnostics!
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": cleaned }] }
    }));
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn hover_explains_required_unused_and_hiding_imports_while_preserving_expression_hover() {
    let mod_req = "fn helper_val() -> Nat { 7 }\n";
    let mod_unused = "fn dead_val() -> Nat { 9 }\n";
    let mod_inst = "class Marker<A> { tag: Nat }\ninstance Marker<Nat> { tag := 1 }\n";
    let main_src = "\
import req;
import unused_mod;
import inst_mod hiding instances;

fn main_val() -> Nat { helper_val() }
";
    let (mut client, _init, uri, dir) = start_with_files(
        "import-hover",
        &[
            ("req.hthr", mod_req),
            ("unused_mod.hthr", mod_unused),
            ("inst_mod.hthr", mod_inst),
            ("main.hthr", main_src),
        ],
        "main.hthr",
    );
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "only unused_mod should warn: {diags:?}");

    // Required import hover on line 0 (`import req;`).
    let hover_req = client.request(2, "textDocument/hover", at(&uri, 0, 7));
    let md_req = hover_req["contents"]["value"].as_str().expect("required markdown");
    assert!(md_req.contains("**required**"), "{md_req}");
    assert!(md_req.contains("helper_val"), "{md_req}");

    // Unused import hover on line 1 (`import unused_mod;`).
    let hover_unused = client.request(3, "textDocument/hover", at(&uri, 1, 7));
    let md_unused = hover_unused["contents"]["value"].as_str().expect("unused markdown");
    assert!(md_unused.contains("**unused**"), "{md_unused}");
    assert!(md_unused.contains("quick-fix"), "{md_unused}");

    // `hiding instances` import hover on line 2 (`import inst_mod hiding instances;`).
    let hover_hiding = client.request(4, "textDocument/hover", at(&uri, 2, 10));
    let md_hiding = hover_hiding["contents"]["value"].as_str().expect("hiding markdown");
    assert!(md_hiding.contains("**required**"), "{md_hiding}");
    assert!(md_hiding.contains("hiding instances"), "{md_hiding}");

    // Existing expression hover on line 4 (`helper_val()` at column 25) still works!
    let hover_expr = client.request(5, "textDocument/hover", at(&uri, 4, 25));
    let md_expr = hover_expr["contents"]["value"].as_str().expect("expr hover markdown");
    assert!(md_expr.contains("Nat"), "{md_expr}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn completions_suggest_expected_type_members_qualified_and_half_typed() {
    let mod_types = "\
inductive MyOpt<A> { MyNone, MySome(v: A) }
fn MyOpt::fallback<A>(x: A) -> MyOpt<A> { MySome(x) }
fn MyOpt::is_present<A>(self o: MyOpt<A>) -> Nat {
    match o { MyNone => 0, MySome(_) => 1 }
}
record Point { x: Nat, y: Nat }
fn Point::origin() -> Point { Point { x: 0, y: 0 } }
";
    let main_src = "\
import mytypes;

inductive Foo { MkFoo(v: Nat), EmptyFoo }
fn Foo::zero() -> Foo { EmptyFoo }
fn Foo::from_nat(n: Nat) -> Foo { MkFoo(n) }

fn make_opt() -> MyOpt<Nat> {
    ?h
}

fn make_foo() -> Foo {
    ?f
}

fn take_foo(f: Foo) -> Nat {
    match f { MkFoo(v) => v, EmptyFoo => 0 }
}

fn call_arg_hole() -> Nat {
    take_foo(?a)
}
";
    let (mut client, _init, uri, dir) = start_with_files(
        "completions",
        &[("mytypes.hthr", mod_types), ("main.hthr", main_src)],
        "main.hthr",
    );
    let _ = client.diagnostics(&uri);

    // 1. Checking position on `?h` inside `fn make_opt() -> MyOpt<Nat>` (line 7, col 6).
    let opt_items = client.request(2, "textDocument/completion", at(&uri, 7, 6));
    let opt_arr = opt_items.as_array().expect("completion array");
    let opt_labels: Vec<&str> = opt_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(opt_labels, vec!["MyNone", "MySome", "fallback", "is_present"], "{opt_arr:?}");
    assert_eq!(opt_arr[0]["kind"], 4, "constructor kind");
    assert_eq!(opt_arr[0]["insertText"], "MyNone");
    assert_eq!(opt_arr[2]["kind"], 3, "function kind");
    assert_eq!(opt_arr[2]["insertText"], "fallback");
    assert_eq!(opt_arr[3]["kind"], 2, "method kind");
    assert_eq!(opt_arr[3]["insertText"], "is_present");

    // 2. Checking position on `?f` inside `fn make_foo() -> Foo` (line 11, col 6).
    let foo_items = client.request(3, "textDocument/completion", at(&uri, 11, 6));
    let foo_arr = foo_items.as_array().expect("completion array");
    let foo_labels: Vec<&str> = foo_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(foo_labels, vec!["EmptyFoo", "MkFoo", "from_nat", "zero"], "{foo_arr:?}");
    assert_eq!(foo_arr[3]["insertText"], "zero");

    // 3. Checking position inside a call argument `take_foo(?a)` (line 19, col 15).
    let arg_items = client.request(4, "textDocument/completion", at(&uri, 19, 15));
    let arg_arr = arg_items.as_array().expect("call-arg completion array");
    let arg_labels: Vec<&str> = arg_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(arg_labels, vec!["EmptyFoo", "MkFoo", "from_nat", "zero"], "{arg_arr:?}");

    // 4. Half-typed buffer with parse errors: `Foo::`, `Foo::ze`, `Point::`, and `p.` still complete!
    let half_typed = "\
import mytypes;

inductive Foo { MkFoo(v: Nat), EmptyFoo }
fn Foo::zero() -> Foo { EmptyFoo }
fn Foo::from_nat(n: Nat) -> Foo { MkFoo(n) }

fn via_qual() -> Foo {
    Foo::
}

fn via_prefix() -> Foo {
    Foo::ze
}

fn via_record_ns() -> Point {
    Point::
}

fn via_dot(p: Point) -> Nat {
    p.
}
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": half_typed }] }
    }));
    // Line 7 is `    Foo::` (cursor at col 9).
    let qual_items = client.request(5, "textDocument/completion", at(&uri, 7, 9));
    let qual_arr = qual_items.as_array().expect("qualified completion array");
    let qual_labels: Vec<&str> = qual_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(qual_labels, vec!["EmptyFoo", "MkFoo", "from_nat", "zero"], "{qual_arr:?}");

    // Line 11 is `    Foo::ze` (cursor at col 11).
    let pref_items = client.request(6, "textDocument/completion", at(&uri, 11, 11));
    let pref_arr = pref_items.as_array().expect("prefix completion array");
    let pref_labels: Vec<&str> = pref_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(pref_labels, vec!["zero"], "{pref_arr:?}");

    // Line 15 is `    Point::` (cursor at col 11): only namespace members (no `Point::Point` or fields).
    let pt_ns_items = client.request(7, "textDocument/completion", at(&uri, 15, 11));
    let pt_ns_arr = pt_ns_items.as_array().expect("record namespace completion array");
    let pt_ns_labels: Vec<&str> = pt_ns_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(pt_ns_labels, vec!["origin"], "{pt_ns_arr:?}");

    // Line 19 is `    p.` (cursor at col 6).
    let dot_items = client.request(8, "textDocument/completion", at(&uri, 19, 6));
    let dot_arr = dot_items.as_array().expect("dot completion array");
    let dot_labels: Vec<&str> = dot_arr.iter().map(|i| i["label"].as_str().unwrap()).collect();
    assert_eq!(dot_labels, vec!["x", "y"], "{dot_arr:?}");

    let _ = std::fs::remove_dir_all(dir);
}

fn list_files_recursive(root: &Path) -> BTreeSet<PathBuf> {
    let mut out = BTreeSet::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else {
                out.insert(p);
            }
        }
    }
    out
}

fn warm_acyclic_decl_cache(cache_dir: &Path, modules: &[(&str, &str)]) {
    std::fs::create_dir_all(cache_dir).unwrap();
    let (verdict_cache, _) = heather_cache::Cache::open(cache_dir.to_path_buf());
    let verdict_cache = Arc::new(verdict_cache);
    let dcache = DeclRecordCache::new(cache_dir);
    let mut elab = Elaborator::with_prelude().unwrap();
    elab.set_kernel_workers(1);
    elab.set_gate(Arc::clone(&verdict_cache) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut psi_idx = PsiHashIndex::new();
    for &(name, src) in modules {
        let outcome = elab
            .elab_cyclic_modules_cached(&[(name, src, LintProfile::Default)], None, true)
            .expect("warm upstream module");
        dcache
            .save_module_records(&outcome, &[name], &elab, &mut psi_idx)
            .unwrap();
        let key = ModuleCacheKey::for_source(
            name,
            src,
            &ModuleDependencyIdentity::new(Vec::new()),
            LintProfile::Default,
        );
        let iface = DeclRecordCache::clean_stamp_interface(key);
        dcache.save_clean_module_stamp(key, iface).unwrap();
    }
    verdict_cache.save().unwrap();
}

fn warm_cyclic_decl_cache(cache_dir: &Path, root_file: &Path, search: &[PathBuf]) {
    std::fs::create_dir_all(cache_dir).unwrap();
    let cyclic = loader::load_cyclic_graph(&[root_file], search)
        .map_err(|e| e.msg)
        .unwrap();
    let profiles = vec![LintProfile::Default; cyclic.graph.modules.len()];
    let (verdict_cache, _) = heather_cache::Cache::open(cache_dir.to_path_buf());
    let verdict_cache = Arc::new(verdict_cache);
    let dcache = DeclRecordCache::new(cache_dir);
    let mut elab = Elaborator::with_prelude().unwrap();
    elab.set_kernel_workers(1);
    elab.set_gate(Arc::clone(&verdict_cache) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut psi_idx = PsiHashIndex::new();
    let mut identities = vec![None; cyclic.graph.modules.len()];

    for scc in &cyclic.sccs {
        let specs: Vec<(&str, &str, LintProfile)> = scc
            .iter()
            .map(|&i| {
                let m = &cyclic.graph.modules[i];
                (m.name.as_str(), m.src.as_str(), profiles[i])
            })
            .collect();
        let outcome = elab
            .elab_cyclic_modules_cached(&specs, None, true)
            .expect("warm cyclic SCC");
        let scc_names: Vec<&str> = scc
            .iter()
            .map(|&i| cyclic.graph.modules[i].name.as_str())
            .collect();
        dcache
            .save_module_records(&outcome, &scc_names, &elab, &mut psi_idx)
            .unwrap();
        heather_cli::semantic::save_cyclic_scc_clean_stamp(
            &dcache,
            &cyclic,
            &profiles,
            scc,
            &mut identities,
        )
        .expect("saved clean SCC stamp");
    }
    verdict_cache.save().unwrap();
}

fn start_with_files_and_cache(
    dir: &Path,
    files: &[(&str, &str)],
    open_file: &str,
    cache_dir: Option<&Path>,
) -> (Client, String) {
    let mut opened_text = String::new();
    for (name, content) in files {
        let path = dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&path, content).unwrap();
        if *name == open_file {
            opened_text = (*content).to_string();
        }
    }
    let path = dir.join(open_file);
    let uri = format!("file://{}", path.display());
    let mut client = Client::start_with_cache(cache_dir);
    client.request(
        1,
        "initialize",
        json!({ "rootUri": format!("file://{}", dir.display()), "capabilities": {} }),
    );
    client.send(json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": uri, "languageId": "heather", "version": 1, "text": opened_text } }
    }));
    (client, uri)
}

#[test]
fn demand_cache_preserves_diagnostics_hover_import_hover_code_actions_and_completions() {
    let dir = temp_workspace("demand-cache-full");
    let cache_dir = dir.join("warm-cache");
    let mytypes_src = "\
inductive MyOpt<A> { MyNone, MySome(v: A) }
fn MyOpt::fallback<A>(x: A) -> MyOpt<A> { MySome(x) }
fn untouched_heavy() -> Nat { 123 }
";
    let unused_src = "fn never_called() -> Nat { 9 }\n";
    let listed_src = "fn used_v() -> Nat { 7 }\nfn dead_v() -> Nat { 8 }\n";
    let main_src = "\
import mytypes;
import unused_mod;
import listed_mod::{used_v, dead_v};

fn make_opt() -> MyOpt<Nat> { MySome(used_v()) }
";
    warm_acyclic_decl_cache(
        &cache_dir,
        &[
            ("mytypes", mytypes_src),
            ("unused_mod", unused_src),
            ("listed_mod", listed_src),
        ],
    );
    let cache_files_before = list_files_recursive(&cache_dir);

    let (mut client, uri) = start_with_files_and_cache(
        &dir,
        &[
            ("mytypes.hthr", mytypes_src),
            ("unused_mod.hthr", unused_src),
            ("listed_mod.hthr", listed_src),
            ("main.hthr", main_src),
        ],
        "main.hthr",
        Some(&cache_dir),
    );

    // 1. Exact unused-import diagnostics (`unused_mod` and `dead_v`).
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 2, "expected 2 unused-import warnings: {diags:?}");
    for d in &diags {
        assert_eq!(d["code"], "lint/unused-import", "{d}");
    }

    // 2. Expression hover on `used_v()` (line 4, col 38) from info tree.
    let expr_hover = client.request(2, "textDocument/hover", at(&uri, 4, 38));
    let expr_md = expr_hover["contents"]["value"].as_str().expect("expr hover markdown");
    assert!(expr_md.contains("Nat"), "{expr_md}");

    // 3. Import hover on `import mytypes;` (required) and `import unused_mod;` (unused).
    let req_hover = client.request(3, "textDocument/hover", at(&uri, 0, 8));
    let req_md = req_hover["contents"]["value"].as_str().expect("required import hover");
    assert!(req_md.contains("**required**"), "{req_md}");

    let unused_hover = client.request(4, "textDocument/hover", at(&uri, 1, 8));
    let unused_md = unused_hover["contents"]["value"].as_str().expect("unused import hover");
    assert!(unused_md.contains("**unused**"), "{unused_md}");
    assert!(unused_md.contains("quick-fix"), "{unused_md}");

    // 4. Quick-fix code actions (`Remove all unused imports`) cleanly remove both.
    let actions = client.request(
        5,
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": 18 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let actions_arr = actions.as_array().expect("code actions array");
    let remove_all = actions_arr
        .iter()
        .find(|a| a["title"] == "Remove all unused imports")
        .unwrap_or_else(|| panic!("missing Remove all unused imports: {actions_arr:?}"));
    let cleaned = apply_workspace_edit(main_src, &uri, &remove_all["edit"]);
    assert_eq!(
        cleaned,
        "import mytypes;\nimport listed_mod::{used_v};\n\nfn make_opt() -> MyOpt<Nat> { MySome(used_v()) }\n"
    );

    // 5. MemberCatalog completions work over cached upstream modules (qualified & hole).
    let with_hole = format!("{cleaned}\nfn hole_opt() -> MyOpt<Nat> {{\n    ?h\n}}\n");
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": with_hole }] }
    }));
    let comp = client.request(6, "textDocument/completion", at(&uri, 6, 6));
    let comp_labels: Vec<&str> = comp
        .as_array()
        .expect("completion array")
        .iter()
        .map(|i| i["label"].as_str().unwrap())
        .collect();
    assert_eq!(comp_labels, vec!["MyNone", "MySome", "fallback"]);

    // 6. Read-only cache consumption: LSP wrote zero files into `cache_dir`.
    assert_eq!(cache_files_before, list_files_recursive(&cache_dir));

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn editing_cached_buffer_updates_diagnostics_hover_and_completions() {
    let dir = temp_workspace("demand-cache-edit");
    let cache_dir = dir.join("warm-cache");
    let helper_src = "\
inductive Boxed<A> { MkBox(val: A) }
fn Boxed::wrap<A>(x: A) -> Boxed<A> { MkBox(x) }
fn first_fn() -> Nat { 1 }
fn second_fn() -> Nat { 2 }
";
    let main_v1 = "\
import helper;

fn answer() -> Nat { first_fn() }
";
    warm_acyclic_decl_cache(&cache_dir, &[("helper", helper_src)]);

    let (mut client, uri) = start_with_files_and_cache(
        &dir,
        &[("helper.hthr", helper_src), ("main.hthr", main_v1)],
        "main.hthr",
        Some(&cache_dir),
    );
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

    // Edit 1: introduce a hole `?b` expecting `Boxed<Nat>` (a newly referenced upstream type).
    let main_v2 = "\
import helper;

fn answer() -> Nat { first_fn() }
fn make_box() -> Boxed<Nat> {
    ?b
}
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": main_v2 }] }
    }));
    let goal = client.request(2, "heather/goal", at(&uri, 4, 5));
    assert_eq!(goal["goal"], "Boxed<Nat>");
    let comp = client.request(3, "textDocument/completion", at(&uri, 4, 6));
    let comp_labels: Vec<&str> = comp
        .as_array()
        .expect("completion array")
        .iter()
        .map(|i| i["label"].as_str().unwrap())
        .collect();
    assert_eq!(comp_labels, vec!["MkBox", "wrap"]);
    let diags_v2 = client.diagnostics(&uri);
    assert_eq!(diags_v2.len(), 1, "{diags_v2:?}");
    assert_eq!(diags_v2[0]["code"], "elab/unsolved-goals");

    // Edit 2: replace hole with previously un-demanded `second_fn()` inside `MkBox(...)`.
    let main_v3 = "\
import helper;

fn answer() -> Nat { first_fn() }
fn make_box() -> Boxed<Nat> {
    MkBox(second_fn())
}
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 3 }, "contentChanges": [{ "text": main_v3 }] }
    }));
    assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());
    let hover = client.request(4, "textDocument/hover", at(&uri, 4, 12));
    let md = hover["contents"]["value"].as_str().expect("hover markdown");
    assert!(md.contains("Nat"), "{md}");

    // Edit 3: introduce an unbound identifier -> `resolve/unbound` diagnostic.
    let main_v4 = "\
import helper;

fn answer() -> Nat { unknown_sym }
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": uri, "version": 4 }, "contentChanges": [{ "text": main_v4 }] }
    }));
    let diags_v4 = client.diagnostics(&uri);
    assert_eq!(diags_v4.len(), 1, "{diags_v4:?}");
    assert_eq!(diags_v4[0]["code"], "resolve/unbound");

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn cyclic_two_module_closure_works_cold_and_from_warmed_decl_cache() {
    let dir = temp_workspace("cyclic-closure");
    let cache_dir = dir.join("cyclic-cache");
    let a_src = "\
import b;
fn a_base() -> Nat { 3 }
fn a_calls_b() -> Nat { b_val() }
";
    let b_src = "\
import a;
fn b_val() -> Nat { a_base() }
fn b_extra() -> Nat { 11 }
";
    let user_src = "\
import a;

fn main_val() -> Nat { a_calls_b() }
";
    let files = [
        ("a.hthr", a_src),
        ("b.hthr", b_src),
        ("user.hthr", user_src),
    ];

    // Part A: Cold (no cache) — opening `user.hthr` over cyclic `a <-> b` succeeds.
    {
        let (mut client, uri) = start_with_files_and_cache(&dir, &files, "user.hthr", None);
        assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

        let expr_hover = client.request(2, "textDocument/hover", at(&uri, 2, 25));
        let expr_md = expr_hover["contents"]["value"].as_str().expect("cold cyclic hover");
        assert!(expr_md.contains("Nat"), "{expr_md}");

        let imp_hover = client.request(3, "textDocument/hover", at(&uri, 0, 7));
        let imp_md = imp_hover["contents"]["value"].as_str().expect("cold cyclic import hover");
        assert!(imp_md.contains("**required**"), "{imp_md}");

        // Opening `a.hthr` directly (target inside the 2-module cycle) also checks cleanly.
        let a_uri = format!("file://{}", dir.join("a.hthr").display());
        client.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": a_uri, "languageId": "heather", "version": 1, "text": a_src } }
        }));
        assert_eq!(client.diagnostics(&a_uri), Vec::<Value>::new());
    }

    // Part B: Warm cyclic `DeclRecordCache` — demand-first replay over cyclic `a <-> b`.
    warm_cyclic_decl_cache(&cache_dir, &dir.join("a.hthr"), std::slice::from_ref(&dir));
    let cache_files_before = list_files_recursive(&cache_dir);
    {
        let (mut client, uri) =
            start_with_files_and_cache(&dir, &files, "user.hthr", Some(&cache_dir));
        assert_eq!(client.diagnostics(&uri), Vec::<Value>::new());

        let expr_hover = client.request(2, "textDocument/hover", at(&uri, 2, 25));
        let expr_md = expr_hover["contents"]["value"].as_str().expect("warm cyclic hover");
        assert!(expr_md.contains("Nat"), "{expr_md}");

        let imp_hover = client.request(3, "textDocument/hover", at(&uri, 0, 7));
        let imp_md = imp_hover["contents"]["value"].as_str().expect("warm cyclic import hover");
        assert!(imp_md.contains("**required**"), "{imp_md}");

        // Editing `user.hthr` to introduce a hole updates diagnostics & `heather/goal`.
        let edited_user = "import a;\n\nfn main_val() -> Nat {\n    ?g\n}\n";
        client.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": { "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": edited_user }] }
        }));
        let goal = client.request(4, "heather/goal", at(&uri, 3, 5));
        assert_eq!(goal["goal"], "Nat");
        let diags = client.diagnostics(&uri);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0]["code"], "elab/unsolved-goals");

        // Opening `a.hthr` directly with warmed cyclic cache also succeeds cleanly.
        let a_uri = format!("file://{}", dir.join("a.hthr").display());
        client.send(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": a_uri, "languageId": "heather", "version": 1, "text": a_src } }
        }));
        assert_eq!(client.diagnostics(&a_uri), Vec::<Value>::new());
    }
    assert_eq!(cache_files_before, list_files_recursive(&cache_dir));

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn unsaved_edits_to_imported_buffer_override_warmed_disk_cache() {
    let dir = temp_workspace("unsaved-upstream-overlay");
    let cache_dir = dir.join("warm-cache");
    let helper_disk = "fn helper_val() -> Nat { 7 }\n";
    let main_src = "\
import helper;

fn main_val() -> Nat { helper_val() }
";
    warm_acyclic_decl_cache(&cache_dir, &[("helper", helper_disk)]);

    let (mut client, main_uri) = start_with_files_and_cache(
        &dir,
        &[("helper.hthr", helper_disk), ("main.hthr", main_src)],
        "main.hthr",
        Some(&cache_dir),
    );
    // Initial check hits warmed cache with zero diagnostics.
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    // Open `helper.hthr` and make an UNSAVED in-memory edit changing `helper_val`'s
    // signature and adding `unsaved_only` (on-disk file and disk cache stay unchanged!).
    let helper_uri = format!("file://{}", dir.join("helper.hthr").display());
    let helper_unsaved = "\
fn helper_val(x: Nat) -> Nat { x }
fn unsaved_only() -> Nat { 42 }
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": helper_uri, "languageId": "heather", "version": 1, "text": helper_disk } }
    }));
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());

    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": helper_uri, "version": 2 }, "contentChanges": [{ "text": helper_unsaved }] }
    }));
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());

    // Re-checking `main.hthr` MUST see the unsaved `helper.hthr` (type mismatch `Nat -> Nat` vs `Nat`, NOT stale cache!).
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didSave",
        "params": { "textDocument": { "uri": main_uri } }
    }));
    let diags_mismatch = client.diagnostics(&main_uri);
    assert_eq!(diags_mismatch.len(), 1, "expected type mismatch from unsaved edit: {diags_mismatch:?}");
    assert_eq!(diags_mismatch[0]["code"], "elab/type-mismatch", "{diags_mismatch:?}");
    assert!(
        diags_mismatch[0]["message"].as_str().unwrap().contains("Nat -> Nat"),
        "{diags_mismatch:?}"
    );

    // Editing `main.hthr` to call `unsaved_only()` checks cleanly against the unsaved upstream!
    let main_using_unsaved = "\
import helper;

fn main_val() -> Nat { unsaved_only() }
";
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": main_uri, "version": 2 }, "contentChanges": [{ "text": main_using_unsaved }] }
    }));
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());
    let hover = client.request(2, "textDocument/hover", at(&main_uri, 2, 25));
    let md = hover["contents"]["value"].as_str().expect("hover on unsaved_only()");
    assert!(md.contains("Nat"), "{md}");

    // Reverting `helper.hthr` back to match disk restores the on-disk/cached API.
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": helper_uri, "version": 3 }, "contentChanges": [{ "text": helper_disk }] }
    }));
    assert_eq!(client.diagnostics(&helper_uri), Vec::<Value>::new());
    client.send(json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": { "textDocument": { "uri": main_uri, "version": 3 }, "contentChanges": [{ "text": main_src }] }
    }));
    assert_eq!(client.diagnostics(&main_uri), Vec::<Value>::new());

    let _ = std::fs::remove_dir_all(dir);
}
