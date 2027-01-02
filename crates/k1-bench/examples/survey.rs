//! What `by read` can't make code for, over all functions of the library.
//!
//!   survey <root> <cache> <folder of the library> [<part>/<parts>]
//!
//! Prints a line for each function without type parameters: its name, and `ok`
//! or why it was refused. `sort | uniq -c` over the reasons says what to do next.
use heather_k1_modules::files;
use heather_syntax_v2::{Ast, DeclId, Item, Mode, parse_file};
use std::{fs, path::{Path, PathBuf}};

/// The module that asks. No file has a space in its name.
const ASKING: &str = "the questions";

fn main() { heather_k1::nesting::deep(run) }

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() { sources(&path, out) } else if path.extension().is_some_and(|e| e == "hthr") { out.push(path) }
    }
}

fn functions(ast: &Ast<'_>, source: &str, ids: &[DeclId], scope: &str, out: &mut Vec<String>) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(name, inner) => functions(ast, source, inner, &format!("{scope}{}::", ast[name.kind]), out),
            Item::Fn(h, _, _) if !ast[id].kind.instance => {
                let plain = h.params.iter().all(|p| p.kind.mode == Mode::Explicit && !source[ast[p.kind.ty].span].contains("Sort"));
                if plain && !h.params.is_empty() { out.push(format!("{scope}{}", ast[h.name.kind])) }
            }
            _ => {}
        }
    }
}

fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [root, cache, folder, part @ ..] = &args[..] else { panic!("survey <root> <cache> <folder> [<part>/<parts>]") };
    let (part, parts) = part.first().map_or((0, 1), |p| { let (a, b) = p.split_once('/').unwrap(); (a.parse::<usize>().unwrap(), b.parse::<usize>().unwrap()) });
    let root = Path::new(root);
    let mut paths = vec![];
    sources(&root.join(folder), &mut paths);
    for path in paths.iter().skip(part).step_by(parts) {
        let text = fs::read_to_string(path).unwrap();
        let ast = parse_file(&text);
        let mut names = vec![];
        functions(&ast, &text, &ast.roots, "", &mut names);
        if names.is_empty() { continue }
        let module = path.strip_prefix(root).unwrap().with_extension("").to_str().unwrap().replace('/', "::");
        let head = format!("import native::native::{{ Native }};\nimport native::forms;\nimport {module};\n");
        let entries = [path.clone(), root.join("native/native.hthr"), root.join("native/forms.hthr")];
        let entries: Vec<_> = entries.iter().map(PathBuf::as_path).collect();
        let mut all = files::discover_all(&entries, files::Roots::from(root)).unwrap();
        all.push(files::Source { path: ASKING.into(), text: head.clone(), name: ASKING.into(), library: false, entry: false, refused: vec![], imports: vec!["native::native".into(), "native::forms".into(), module.clone()], ..Default::default() });
        let built = match heather_k1_modules::open_files(Path::new(cache), &all) { Ok(b) => b, Err(e) => { println!("{module}\tbuild: {}", e.to_string().lines().next().unwrap_or("")); continue } };
        built.with_client(ASKING, |client| {
            for name in &names {
                let source = format!("{head}fn code → Native({module}::{name}) {{ by read }}\n");
                let said = match client.elaborate(&source) { Ok(_) => "ok".into(), Err(e) => e.to_string().lines().next().unwrap_or("").to_owned() };
                println!("{module}::{name}\t{said}");
            }
            Ok(())
        }).unwrap();
    }
}
