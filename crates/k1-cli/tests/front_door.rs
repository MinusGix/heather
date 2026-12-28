//! Runs what the README and Getting Started tell a new user to run, in a copy
//! of the files they mention, and checks the examples listed as working.
use std::{collections::{BTreeMap, BTreeSet}, fs, path::{Path, PathBuf}, process::Command};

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
        for path in ["lib/std", "lib/native", "lib/heather", "lib/x86", "examples/first-steps", "examples/compiler-sketch", "examples/index-sketch", "examples/tactics-sketch", "examples/loops-sketch", "examples/world", "examples/mathematics", "book/src/examples", "web/worlds"] {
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
        self.run(&format!("target/release/heather check --root lib --cache target/k1-cache '{file}'"))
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

// Times differ between runs. The cache line depends on earlier commands, and the
// note about the compiler on whether another test has checked it.
fn stable(output: &str) -> String {
    let lines = output.lines().filter(|l| !l.starts_with("cache: ") && !l.starts_with("Checking the compiler, "));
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
    let mut files = vec!["book/src/examples/language_tour.hthr".to_owned(), "web/worlds/propositions.hthr".into()];
    for folder in ["examples/first-steps", "examples/world", "examples/mathematics"] {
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
    // These import each other, so imports start in their own folder. Every file is checked, also in folders below.
    for folder in ["examples/tactics-sketch", "examples/loops-sketch", "examples/index-sketch", "examples/compiler-sketch"] {
        let (ok, output) = checkout.run(&format!("target/release/heather check --cache target/k1-cache {folder}"));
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

/// The files in a folder and the folders in it, as paths in the repository.
fn files_in(dir: &str, wanted: fn(&str) -> bool, found: &mut Vec<String>) {
    for entry in fs::read_dir(Path::new(REPO).join(dir)).unwrap() {
        let entry = entry.unwrap();
        let path = format!("{dir}/{}", entry.file_name().to_str().unwrap());
        if entry.file_type().unwrap().is_dir() { files_in(&path, wanted, found) }
        else if wanted(&path) { found.push(path) }
    }
}

/// The front door, the book, the READMEs of crates and library, and what
/// docs/README.md says to read first. Other documents may be of another time,
/// and keep their dead links.
fn current_documents() -> Vec<String> {
    let mut documents: Vec<String> = DOCS.into_iter().chain(["AGENTS.md", "CLAUDE.md", "docs/README.md", "docs/style-guide.md"]).map(str::to_owned).collect();
    files_in("book/src", |path| path.ends_with(".md"), &mut documents);
    files_in("crates", |path| path.ends_with("/README.md"), &mut documents);
    files_in("lib", |path| path.ends_with(".md"), &mut documents);
    let index = read("docs/README.md");
    let first = index.split("\n## ").find(|section| section.starts_with("Read first")).unwrap();
    let listed = links(first);
    assert!(listed.len() > 20, "docs/README.md links to {} documents under Read first", listed.len());
    documents.extend(listed.into_iter().map(|path| format!("docs/{path}")));
    documents
}

#[test]
fn the_links_of_current_documents_lead_somewhere() {
    let documents = current_documents();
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

/// The operations that a class of the library gives a sign, as `mul as *: A → A → A`
/// does, with the sign and how many arguments it takes. Numbers aren't among them:
/// `K.one` has to be written where nothing else tells that it is a `K`.
type Signs = BTreeMap<String, (String, usize)>;
fn signs() -> Signs {
    let mut sources = Vec::new();
    files_in("lib/std", |path| path.ends_with(".hthr"), &mut sources);
    let mut signs = Signs::new();
    let mut end = None;
    for line in sources.iter().flat_map(|path| read(path).lines().map(str::to_owned).collect::<Vec<_>>()) {
        // A parameter of a function can have a sign too, `op as ⋄: A → A → A,`, and a line of its own.
        if line.trim_start().starts_with("class ") && line.ends_with('{') { end = Some(format!("{}}}", &line[..line.len() - line.trim_start().len()])) }
        if end.as_ref() == Some(&line) { end = None }
        let Some((name, rest)) = line.trim().split_once(" as ").filter(|_| end.is_some()) else { continue };
        let Some((sign, ty)) = rest.split_once(": ") else { continue };
        let arguments = ty.matches('→').count();
        if name.chars().all(in_name) && !sign.contains(|c: char| c.is_alphanumeric() || " (".contains(c)) && arguments > 0 {
            signs.insert(name.to_owned(), (sign.to_owned(), arguments));
        }
    }
    signs
}

fn in_name(c: char) -> bool { c.is_alphanumeric() || c == '_' }

/// The arguments of a call, from its `(` on, and what comes after its `)`.
fn arguments(call: &str) -> Option<(Vec<&str>, &str)> {
    let (mut depth, mut start, mut found) = (0, 1, Vec::new());
    for (i, c) in call.char_indices() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            _ => {}
        }
        if depth == 0 || depth == 1 && c == ',' { found.push(call[start..i].trim()); start = i + 1 }
        if depth == 0 { return Some((found, &call[start..])) }
    }
    None
}

/// `line` with signs for the calls that have one: `x * y` for `K.mul(x, y)`.
/// `A.mul(b)` has an argument too few, so there `A` is a value and not a type.
fn with_signs(line: &str, signs: &Signs) -> String {
    let grouped = |x: &str| {
        let x = with_signs(x, signs);
        let mut depth = 0;
        let whole = x.chars().all(|c| { depth += i32::from("([{⟨".contains(c)) - i32::from(")]}⟩".contains(c)); depth > 0 || c != ' ' });
        if whole { x } else { format!("({x})") }
    };
    let (mut out, mut rest) = (String::new(), line);
    while let Some(dot) = rest.find('.') {
        let (before, after) = (&rest[..dot], &rest[dot + 1..]);
        let owner = &before[before.trim_end_matches(in_name).len()..];
        let name = &after[..after.len() - after.trim_start_matches(in_name).len()];
        let front = &before[..before.len() - owner.len()];
        let call = &after[name.len()..];
        let found = signs.get(name).filter(|_| owner.starts_with(char::is_uppercase) && !front.ends_with(['.', ':']) && call.starts_with('('))
            .and_then(|sign| Some((sign, arguments(call)?))).filter(|((_, count), (given, _))| given.len() == *count);
        let Some(((sign, _), (given, behind))) = found else {
            out.push_str(&rest[..=dot]);
            rest = after;
            continue;
        };
        let text = if let [x, y] = given[..] { format!("{} {sign} {}", grouped(x), grouped(y)) } else { format!("{sign}{}", grouped(given[0])) };
        out.push_str(front);
        let alone = out.trim_end().ends_with(['(', '[', '{', '⟨', ',', ';', ':', '=', '→', '>']) || out.trim().is_empty();
        let ends = behind.trim_start().starts_with([')', ']', '}', '⟩', ',', ';', ':', '=', '→', '{', '≈', '↔']) || behind.trim().is_empty();
        out.push_str(&if alone && ends { text } else { format!("({text})") });
        rest = behind;
    }
    out + rest
}

/// A class says itself which sign its operation has, so nobody has to write
/// `K.mul(x, y)`: neither the library and the examples, nor the code in documents.
#[test]
fn an_operation_with_a_sign_is_written_with_it() {
    let signs = signs();
    let mut sources = Vec::new();
    for dir in ["lib", "examples", "book/src", "web"] { files_in(dir, |path| path.ends_with(".hthr"), &mut sources) }
    let documents = current_documents().into_iter().filter(|doc| Path::new(REPO).join(doc).exists());
    let mut long = Vec::new();
    for path in sources.into_iter().chain(documents) {
        let mut code = path.ends_with(".hthr");
        for (i, line) in read(&path).lines().enumerate() {
            if line.trim_start().starts_with("```") { code = !code }
            if !code { continue }
            let short = with_signs(line, &signs);
            if short != line { long.push(format!("{path}:{}\n    {}\n    can be\n    {}", i + 1, line.trim(), short.trim())) }
        }
    }
    assert!(long.is_empty(), "These operations have a sign. If the class is declared next to them, let it say so there, as in `mul as *: A → A → A`.\n\n{}\n", long.join("\n"));
}

#[test]
fn signs_replace_calls_and_nothing_else() {
    let signs = signs();
    for name in ["add", "mul", "neg", "same", "le", "lt"] { assert!(signs.contains_key(name), "{name} in {signs:?}") }
    for (long, short) in [
        ("K.mul(a, K.mul(b, c)) = K.mul(K.mul(a, b), c)", "a * (b * c) = (a * b) * c"),
        ("h: K.le(K.neg(K.add(x, y)), f(x, y))) {", "h: -(x + y) <= f(x, y)) {"),
        ("K.add(x, y) * z", "(x + y) * z"),
        ("K.add(x, y).pos", "(x + y).pos"),
        ("M.mul_assoc(a, b, M.mul(c, d))", "M.mul_assoc(a, b, c * d)"),
    ] { assert_eq!(with_signs(long, &signs), short) }
    // A function as a value, a method of a value, an operation with a proof, and a call that goes on in the next line.
    for fine in ["cong_args(M.mul, p, q)", "A.mul(b)", "K.inv(x, h)", "Nat::K.mul(a, b)", "x.mul(a, b)", "K.mul(a,", "1.5 + K.one"] { assert_eq!(with_signs(fine, &signs), fine) }
}

const INSTANCE_MODULE_STEMS: &[&str] = &[
    "ring", "field", "order", "setoid", "apart", "monoid", "group",
    "bitwise", "natural", "parts", "written", "forall2",
];

fn module_path(file: &str) -> Option<String> {
    file.strip_prefix("lib/")?.strip_suffix(".hthr").map(|s| s.replace('/', "::"))
}

/// Resolves every `export import ...;` statement in `files` to the known modules it re-exports.
fn exported_modules(files: &[(String, String)]) -> BTreeSet<String> {
    let known: BTreeSet<&str> = files.iter().map(|(m, _)| m.as_str()).collect();
    let mut exported = BTreeSet::new();
    for (module, text) in files {
        let pkg = module.rsplit_once("::").map_or("", |(p, _)| p);
        let mut stmt = String::new();
        for raw in text.lines() {
            let line = raw.split("//").next().unwrap_or("").trim();
            if stmt.is_empty() {
                let Some(rest) = line.strip_prefix("export import ") else { continue };
                stmt.push_str(rest);
            } else {
                stmt.push(' ');
                stmt.push_str(line);
            }
            let Some(spec) = stmt.trim().strip_suffix(';') else { continue };
            let targets: Vec<String> = if let Some((pre, brace)) = spec.split_once("::{")
                && let Some(inner) = brace.strip_suffix('}')
            {
                inner.split(',').map(str::trim).filter(|s| !s.is_empty()).map(|s| format!("{pre}::{s}")).collect()
            } else {
                vec![spec.trim().to_owned()]
            };
            for target in targets {
                let resolved = if let Some(rest) = target.strip_prefix("self::") {
                    if pkg.is_empty() { rest.to_owned() } else { format!("{pkg}::{rest}") }
                } else if let Some(rest) = target.strip_prefix("super::") {
                    let up = pkg.rsplit_once("::").map_or("", |(p, _)| p);
                    if up.is_empty() { rest.to_owned() } else { format!("{up}::{rest}") }
                } else {
                    target
                };
                if known.contains(resolved.as_str()) { exported.insert(resolved); }
            }
            stmt.clear();
        }
    }
    exported
}

fn detached_instance_modules(files: &[(String, String)]) -> Vec<String> {
    let exported = exported_modules(files);
    files.iter().filter(|(module, text)| {
        let stem = module.rsplit_once("::").map_or(module.as_str(), |(_, s)| s);
        let has_inst = text.lines().any(|line| {
            let t = line.trim_start();
            t.starts_with("instance ") || t.starts_with("instance<") || t.starts_with("instance(") || t.starts_with("inst fn ")
        });
        INSTANCE_MODULE_STEMS.contains(&stem) && has_inst && !exported.contains(module)
    }).map(|(module, _)| module.clone()).collect()
}

/// Standard instance modules (`*/ring.hthr`, `*/order.hthr`, `*/field.hthr`, etc.)
/// must be re-exported by a facade so users get instances when importing the carrier.
#[test]
fn instance_modules_are_exported() {
    let mut paths = Vec::new();
    files_in("lib/std", |path| path.ends_with(".hthr"), &mut paths);
    paths.sort();
    let files: Vec<_> = paths.into_iter().filter_map(|p| Some((module_path(&p)?, read(&p)))).collect();
    let detached = detached_instance_modules(&files);
    assert!(detached.is_empty(), "These instance modules are not `export import`ed by any facade in `lib/std`:\n  {}\n", detached.join("\n  "));
}

#[test]
fn detached_instance_modules_are_found() {
    let files = vec![
        ("std::foo".into(), "export import self::foo::ring;\nexport import self::foo::{ order, apart };\n".into()),
        ("std::foo::ring".into(), "instance CommRing<Foo> {\n".into()),
        ("std::foo::order".into(), "inst fn foo_order → Order<Foo> {\n".into()),
        ("std::foo::apart".into(), "instance Apart<Foo> {\n".into()),
        ("std::foo::field".into(), "instance Field<Foo> {\n".into()),
        ("std::foo::monoid".into(), "// only definitions, no instances\nfn helper → ℕ { 0 }\n".into()),
    ];
    assert_eq!(detached_instance_modules(&files), ["std::foo::field"]);
}

/// Parameter names from a comma-separated signature list (supporting grouped `a, b: T` and `{ n: ℕ }`).
fn param_names(params: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (i, c) in params.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => { parts.push(params[start..i].trim()); start = i + 1; }
            _ => {}
        }
    }
    let tail = params[start..].trim();
    if !tail.is_empty() { parts.push(tail); }
    let mut names = Vec::new();
    for part in parts {
        let head = part.split(':').next().unwrap_or("").trim().trim_start_matches('{').trim();
        let head = head.strip_prefix("implicit ").unwrap_or(head).trim();
        if !head.is_empty() && head.chars().all(in_name) { names.push(head.to_owned()); }
    }
    names
}

fn trivial_alias_wrappers(path: &str, text: &str) -> Vec<String> {
    // Existing identity helpers in `std/num` and `Nat::{add,mul}` themselves.
    const LEGACY_IDENTITY: &[&str] = &["lib/std/num/bounded.hthr", "lib/std/num/bounded_int.hthr", "lib/std/num/creal_lipschitz.hthr"];
    let mut hits = Vec::new();
    for (i, raw) in text.lines().enumerate() {
        let s = raw.trim();
        let Some(rest) = s.strip_prefix("fn ") else { continue };
        let Some((head, after_open)) = rest.split_once('(') else { continue };
        if head.contains(['{', '→']) { continue }
        let mut depth = 1usize;
        let mut close = None;
        for (idx, c) in after_open.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => { depth -= 1; if depth == 0 { close = Some(idx); break } }
                _ => {}
            }
        }
        let Some(close) = close else { continue };
        let params = &after_open[..close];
        let Some(after_arrow) = after_open[close + 1..].trim_start().strip_prefix("→") else { continue };
        let Some((_, body_rest)) = after_arrow.split_once('{') else { continue };
        let Some(body) = body_rest.strip_suffix('}').map(str::trim) else { continue };
        if body.contains(['{', '}', ';']) { continue }
        let names = param_names(params);
        let identity = names.len() == 1 && body == names[0] && !LEGACY_IDENTITY.contains(&path);
        let binary_op = names.len() == 2 && path != "lib/std/num/nat.hthr" && {
            let (a, b) = (&names[0], &names[1]);
            ["add", "mul", "sub", "div", "same", "leb", "ltb"].iter().any(|op| body == format!("{op}({a}, {b})"))
                || ["+", "*", "-"].iter().any(|op| body == format!("{a} {op} {b}"))
                || ["same", "Same"].iter().any(|m| body == format!("{a}.{m}({b})"))
        };
        if identity || binary_op { hits.push(format!("{path}:{}: {s}", i + 1)); }
    }
    hits
}

/// Public functions in `lib/std` (outside internal tactic builders) shouldn't be
/// 1-op identity or Nat/Bool/Setoid forwarding shims (`fn word_product(a, b) { mul(a, b) }`).
#[test]
fn no_trivial_alias_wrappers() {
    let mut paths = Vec::new();
    files_in("lib/std", |path| path.ends_with(".hthr") && !path.starts_with("lib/std/tactic/"), &mut paths);
    paths.sort();
    let hits: Vec<_> = paths.iter().flat_map(|p| trivial_alias_wrappers(p, &read(p))).collect();
    assert!(hits.is_empty(), "Trivial public 1-op alias wrappers in `lib/std`:\n  {}\n", hits.join("\n  "));
}

#[test]
fn trivial_alias_wrappers_are_found() {
    let src = "\
        fn word_product(a, b: ℕ) → ℕ { mul(a, b) }\n\
        fn foo_id<A>(x: A) → A { x }\n\
        fn Held::Same(a, b: Held) → Sort { a.Same(b) }\n\
        priv fn local_mul(a, b: ℕ) → ℕ { mul(a, b) }\n\
        fn flipped(a, b: ℕ) → ℕ { mul(b, a) }\n\
        fn shifted(a, b: ℕ) → ℕ { a + b + 1 }\n";
    let hits = trivial_alias_wrappers("lib/std/example.hthr", src);
    assert_eq!(hits.len(), 3, "{hits:?}");
    assert!(trivial_alias_wrappers("lib/std/num/nat.hthr", "fn add(a, b: ℕ) → ℕ { a + b }\n").is_empty());
}

fn unit_arg_types_or_instances(path: &str, text: &str) -> Vec<String> {
    // Earlier core/algebra/num modules still carry `inst fn foo() →` (and `sub_repr.hthr` has `Num{Iff,And,Or}()`); new modules omit `()`.
    let legacy_inst = path.starts_with("lib/std/core/") || path.starts_with("lib/std/algebra/") || path.starts_with("lib/std/num/");
    let mut hits = Vec::new();
    for (i, raw) in text.lines().enumerate() {
        let s = raw.trim();
        if path != "lib/std/num/sub_repr.hthr"
            && let Some(rest) = s.strip_prefix("fn ")
            && let Some((head, after)) = rest.split_once("()")
            && !head.is_empty() && head.chars().all(|c| in_name(c) || ":<> ,".contains(c))
            && let Some(ret) = after.trim_start().strip_prefix("→").map(str::trim_start)
            && ["Sort", "Type"].iter().any(|k| ret == *k || ret.starts_with(&format!("{k} ")) || ret.starts_with(&format!("{k}{{")) || ret.starts_with(&format!("{k}(")))
        {
            hits.push(format!("{path}:{}: {s}", i + 1));
        }
        let inst_rest = s.strip_prefix("inst fn ").or_else(|| s.strip_prefix("priv inst fn "));
        if !legacy_inst
            && let Some(rest) = inst_rest
            && let Some((head, after)) = rest.split_once("()")
            && !head.is_empty() && head.chars().all(|c| in_name(c) || ":<> ,".contains(c))
            && after.trim_start().starts_with('→')
        {
            hits.push(format!("{path}:{}: {s}", i + 1));
        }
    }
    hits
}

/// Type aliases (`fn Foo → Sort`) and parameterless instances (`inst fn foo → Class<T>`)
/// don't take a dummy `()` parameter.
#[test]
fn no_unit_arg_types_or_instances() {
    let mut paths = Vec::new();
    files_in("lib/std", |path| path.ends_with(".hthr") && !path.starts_with("lib/std/tactic/"), &mut paths);
    paths.sort();
    let hits: Vec<_> = paths.iter().flat_map(|p| unit_arg_types_or_instances(p, &read(p))).collect();
    assert!(hits.is_empty(), "Unit-argument type aliases or instances in `lib/std`:\n  {}\n", hits.join("\n  "));
}

#[test]
fn unit_arg_types_or_instances_are_found() {
    let src = "\
        fn Graph() → Sort { Store<Node> }\n\
        inst fn itree_setoid<E, R>() → Setoid<ITree<E, R>> {\n\
        fn Span → Sort { ℕ × ℕ }\n\
        fn Vec(n: ℕ) → Sort { List<ℕ> }\n\
        inst fn good_setoid → Setoid<Foo> {\n";
    let hits = unit_arg_types_or_instances("lib/std/example.hthr", src);
    assert_eq!(hits.len(), 2, "{hits:?}");
}

