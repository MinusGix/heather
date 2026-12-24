//! Runs what the README and Getting Started tell a new user to run, in a copy
//! of the files they mention, and checks the examples listed as working.
use std::{fs, path::{Path, PathBuf}, process::Command};

const REPO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const DOCS: [&str; 4] = ["README.md", "book/src/getting-started.md", "examples/README.md", "docs/proof-guide.md"];

fn read(path: &str) -> String {
    let text = fs::read_to_string(Path::new(REPO).join(path)).unwrap();
    // The rest of the proof guide documents the previous toolchain.
    text.split("## Legacy reference").next().unwrap().to_owned()
}

fn copy(from: &Path, to: &Path) {
    if from.is_dir() {
        fs::create_dir_all(to).unwrap();
        for entry in fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            copy(&entry.path(), &to.join(entry.file_name()));
        }
    } else {
        fs::create_dir_all(to.parent().unwrap()).unwrap();
        fs::copy(from, to).unwrap();
    }
}

/// A checkout after `cargo build --release -p heather-k1-cli`, in a folder that
/// has nothing else, since a reader leaves the checkout for a project.
struct Checkout(PathBuf);
impl Checkout {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-front-door-{}-{name}", std::process::id())).join("heather");
        for path in ["lib/std", "lib/native", "lib/x86", "examples/first-steps", "examples/compiler-sketch", "examples/tactics-sketch", "examples/world", "book/src/examples", "web/worlds"] {
            copy(&Path::new(REPO).join(path), &dir.join(path));
        }
        fs::create_dir_all(dir.join("target/release")).unwrap();
        std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_heather"), dir.join("target/release/heather")).unwrap();
        // Checking the compiler takes a minute, and other tests have done it.
        let checked = Path::new(REPO).join("target/k1-cache");
        fs::create_dir_all(&checked).unwrap();
        fs::create_dir(dir.join("../cache")).unwrap();
        std::os::unix::fs::symlink(checked.canonicalize().unwrap(), dir.join("../cache/heather")).unwrap();
        Self(dir)
    }

    fn run(&self, command: &str) -> (bool, String) {
        let out = Command::new("sh").args(["-c", command]).env("XDG_CACHE_HOME", self.0.join("../cache").canonicalize().unwrap())
            .current_dir(&self.0).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }

    fn check(&self, file: &str) -> (bool, String) {
        self.run(&format!("target/release/heather check --root lib --cache target/k1-cache --deny-axioms '{file}'"))
    }
}
impl Drop for Checkout {
    fn drop(&mut self) { let _ = fs::remove_dir_all(self.0.parent().unwrap()); }
}

/// Fenced blocks with one of these languages, in order.
fn blocks(text: &str, languages: &[&str]) -> Vec<String> {
    let mut found = vec![];
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some(language) = line.strip_prefix("```") else { continue };
        let body: Vec<_> = lines.by_ref().take_while(|l| *l != "```").collect();
        if languages.contains(&language) { found.push(body.join("\n") + "\n"); }
    }
    found
}

/// Commands and the output shown below each one. A `sh` block shows none.
fn commands(text: &str) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = vec![];
    for block in blocks(text, &["sh", "bash"]) {
        let joined = block.replace("\\\n", " ");
        found.extend(joined.lines().map(|l| (l.to_owned(), String::new())));
    }
    for block in blocks(text, &["console"]) {
        for line in block.lines() {
            match line.strip_prefix("$ ") {
                Some(command) => found.push((command.into(), String::new())),
                None => { let shown = &mut found.last_mut().unwrap().1; *shown += line; shown.push('\n') }
            }
        }
    }
    found
}

// Times differ between runs and the cache line depends on earlier commands.
fn stable(output: &str) -> String {
    let lines = output.lines().filter(|l| !l.starts_with("cache: "));
    lines.map(|l| match l.rfind(" (") {
        Some(i) if l.ends_with(" ms)") => format!("{}\n", &l[..i]),
        _ => format!("{l}\n"),
    }).collect()
}

#[test]
fn documented_commands_work() {
    let checkout = Checkout::new("commands");
    for doc in DOCS {
        let commands = commands(&read(doc));
        assert!(!commands.is_empty(), "{doc} shows no command");
        // A reader stays in one shell, so these last for the rest of the page.
        let mut before = String::new();
        for (command, shown) in commands {
            if command.starts_with("cargo ") {
                assert_eq!(command, concat!("cargo build --release -p ", env!("CARGO_PKG_NAME")), "{doc}");
                continue;
            }
            let (ok, output) = checkout.run(&format!("{before}{command}"));
            if command.starts_with("cd ") || command.starts_with("export ") { before += &command; before.push('\n') }
            assert_eq!(ok, !shown.contains(": error: "), "{doc}: {command}\n{output}");
            if !shown.is_empty() {
                assert_eq!(stable(&output), stable(&shown), "{doc}: {command}");
            }
        }
    }
}

#[test]
fn working_examples_check() {
    let checkout = Checkout::new("examples");
    let mut files = vec!["book/src/examples/language_tour.hthr".to_owned(), "web/worlds/propositions.hthr".into(),
        "examples/compiler-sketch/sketch.hthr".into(), "examples/compiler-sketch/world.hthr".into(),
        "examples/compiler-sketch/in_place.hthr".into(), "examples/compiler-sketch/memory.hthr".into(),
        "examples/compiler-sketch/memory_asking.hthr".into(), "examples/compiler-sketch/memory_effects.hthr".into(),
        "examples/compiler-sketch/places.hthr".into(),
        "examples/compiler-sketch/meaning.hthr".into(), "examples/compiler-sketch/lanes.hthr".into(),
        "examples/compiler-sketch/second_row.hthr".into(), "examples/compiler-sketch/lane_ops.hthr".into(),
        "examples/compiler-sketch/ran_out.hthr".into(), "examples/compiler-sketch/heap_for_c.hthr".into()];
    for folder in ["examples/first-steps", "examples/world"] {
        for entry in fs::read_dir(checkout.0.join(folder)).unwrap() {
            let name = entry.unwrap().file_name().into_string().unwrap();
            if name.ends_with(".hthr") { files.push(format!("{folder}/{name}")); }
        }
    }
    assert!(files.len() >= 10, "{files:?}");
    for file in files {
        let source = fs::read_to_string(checkout.0.join(&file)).unwrap();
        // A file that is meant to be refused says so.
        let refused = source.contains("// Does not check");
        let (ok, output) = checkout.check(&file);
        assert_eq!(ok, !refused, "{file}: {output}");
        assert!(ok || output.starts_with(&format!("{file}:")), "{output}");
    }
    // These import each other, so imports start in their own folder.
    for folder in ["examples/tactics-sketch", "examples/compiler-sketch/references"] {
        let (ok, output) = checkout.run(&format!("target/release/heather check --cache target/k1-cache --deny-axioms {folder}"));
        assert!(ok, "{output}");
    }
}

#[test]
fn printed_code_is_checked_code() {
    let checkout = Checkout::new("code");
    let examples: Vec<_> = fs::read_dir(checkout.0.join("examples/first-steps")).unwrap()
        .map(|e| fs::read_to_string(e.unwrap().path()).unwrap()).collect();
    for doc in ["book/src/README.md", "book/src/getting-started.md"] {
        let code = blocks(&read(doc), &["heather"]);
        assert!(!code.is_empty(), "{doc}");
        for block in code {
            if examples.contains(&block) { continue }
            fs::write(checkout.0.join("printed.hthr"), &block).unwrap();
            let (ok, output) = checkout.check("printed.hthr");
            assert!(ok, "{doc}: {output}\n{block}");
        }
    }
}

/// The links from one Markdown document to another file, without code, web
/// addresses and links inside the document. A path is without its `#heading`.
fn links(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut fenced = false;
    for line in text.lines() {
        if line.trim_start().starts_with("```") { fenced = !fenced; continue }
        if fenced { continue }
        let prose = line.split('`').step_by(2).collect::<Vec<_>>().join("``");
        let inline = prose.split("](").skip(1).map(|rest| rest.split([')', ' ']).next().unwrap());
        let defined = prose.strip_prefix('[').and_then(|line| line.split_once("]: ")).map(|(_, rest)| rest.trim());
        for link in inline.chain(defined) {
            let path = link.split('#').next().unwrap();
            if !path.is_empty() && !path.contains(':') { found.push(path.to_owned()) }
        }
    }
    found
}

fn markdown_files(dir: &str, wanted: fn(&str) -> bool, found: &mut Vec<String>) {
    for entry in fs::read_dir(Path::new(REPO).join(dir)).unwrap() {
        let entry = entry.unwrap();
        let path = format!("{dir}/{}", entry.file_name().to_str().unwrap());
        if entry.file_type().unwrap().is_dir() { markdown_files(&path, wanted, found) }
        else if path.ends_with(".md") && wanted(&path) { found.push(path) }
    }
}

/// The front door, the book, the READMEs of crates and library, and what
/// docs/README.md says to read first. Other documents may be of another time,
/// and keep their dead links.
#[test]
fn the_links_of_current_documents_lead_somewhere() {
    let mut documents: Vec<String> = DOCS.into_iter().chain(["AGENTS.md", "CLAUDE.md", "docs/README.md"]).map(str::to_owned).collect();
    markdown_files("book/src", |_| true, &mut documents);
    markdown_files("crates", |path| path.ends_with("/README.md"), &mut documents);
    markdown_files("lib", |_| true, &mut documents);
    let index = read("docs/README.md");
    let first = index.split("\n## ").find(|section| section.starts_with("Read first")).unwrap();
    let listed = links(first);
    assert!(listed.len() > 20, "docs/README.md links to {} documents under Read first", listed.len());
    documents.extend(listed.into_iter().map(|path| format!("docs/{path}")));

    let dead: Vec<String> = documents.iter().filter(|doc| Path::new(REPO).join(doc).exists()).flat_map(|doc| {
        let folder = Path::new(REPO).join(doc).parent().unwrap().to_owned();
        links(&read(doc)).into_iter().filter(move |path| !folder.join(path).exists()).map(move |path| format!("{doc} links to {path}"))
    }).collect();
    assert!(dead.is_empty(), "these files don't exist:\n{}", dead.join("\n"));
}

#[test]
fn links_are_found_in_prose_and_not_in_code() {
    let text = "See [a](a.md#part), [`b`](../b/README.md \"B\") and [web](https://example.org) or [here](#x).\n\
                Not `[c](c.md)`.\n```text\n[d](d.md)\n```\n[e]: e.md\n";
    assert_eq!(links(text), ["a.md", "../b/README.md", "e.md"]);
}
