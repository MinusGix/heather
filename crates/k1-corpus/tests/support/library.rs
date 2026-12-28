//! A part of the library, from its source to the independent kernel.
use super::arena::Module;
use heather_k1::{Env, Kind, Node, wire};
use heather_k1_modules::files;
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path, time::Instant};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

/// Elaborate a file of `lib/` and all that it imports, and replay it.
///
/// Nothing here is a number that somebody wrote down. A count of declarations
/// changes in each branch that adds one, and then no two of them fit together.
/// What is counted is in the source, so the source says how many there are.
pub fn load(entry: &str) -> (Module, Env) {
    let root = Path::new(ROOT);
    let path = root.join(entry);
    let sources = files::discover(&path, Some(root), fs::read_to_string(&path).unwrap()).unwrap();
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (i, file) in sources.iter().enumerate() {
        for import in &file.imports {
            assert!(sources[..i].iter().any(|s| s.name == *import), "{} imports {import}, which isn't there", file.name);
        }
        for word in ["sorry", "defer("] { assert!(!file.text.contains(word), "{}: {word}", file.name) }
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors.first());
        // The parser has read the whole file, and left nothing out.
        let written = file.text.lines().filter(|line| line.trim_start().trim_start_matches("priv ").starts_with("theorem ")).count();
        let read = ast.decls.iter().filter(|d| matches!(d.kind.item, Item::Theorem(..))).count();
        assert_eq!(read, written, "{}: theorems", file.name);
        ast.roots.drain(..file.imports.len());
        // So a name can be written with its module, `std::data::list::core::List::filter`.
        module.enter(&file.name);
        module.extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| panic!("{}", files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)));
    }
    let bytes = wire::encode(&decls).unwrap();
    let limits = wire::Limits::default();
    let mut env = Env::default();
    for decl in wire::decode_within(&bytes, limits).unwrap() {
        env.add(&decl, limits.fuel).unwrap();
    }
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{entry}: {} files, {} globals, {} bytes", sources.len(), env.len(), bytes.len());
    (module, env)
}

/// Load a part of the library, and compute these programs of it.
pub fn run(entry: &'static str, programs: &'static [(&str, bool)], bench: bool) {
    let test = move || {
        let (module, env) = load(entry);
        let global = |name: &str| Node::Const(module.lookup(name).unwrap_or_else(|| panic!("{entry} has no `{name}`")), vec![]).expr();
        for &(name, expected) in programs {
            let call = global(name);
            let answer = global(if expected { "true" } else { "false" });
            let mut times: Vec<_> = (0..if bench { 6 } else { 1 }).map(|_| {
                let start = Instant::now();
                let value = env.whnf(0, &call, 100_000_000).unwrap_or_else(|err| panic!("{name}: {err:?}"));
                let time = start.elapsed().as_nanos();
                assert_eq!(value, answer, "{name}");
                time
            }).collect();
            eprintln!("{name}={expected} first ns {}", times[0]);
            if bench {
                times[1..].sort_unstable();
                eprintln!("{name} median ns {}", times[3]);
            }
        }
    };
    std::thread::Builder::new().stack_size(128 << 20).spawn(test).unwrap().join().unwrap();
}
