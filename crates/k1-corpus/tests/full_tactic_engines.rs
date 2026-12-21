#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

#[path = "support/library.rs"]
mod library;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/tactic_engines");

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    assert_eq!(sources.len(), 10);
    let mut counts = (0, 0);
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        let compact: String = file.text.split_whitespace().collect();
        for bad in ["sorry", "defer(", "axiom"] {
            assert!(!compact.contains(bad), "{}: {bad}", file.name);
        }
        ast.roots.drain(..file.imports.len());
        library::count(&ast, &mut counts);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    assert_eq!(counts, (1285, 516));
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert_eq!(env.len(), 1857);
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);
    let dir = std::env::temp_dir().join(format!("k1-engines-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_tactic_engines_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_tactic_engines() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[(&str, bool)] = &[
    ("default_selected", true),
    ("sharedApplications", true),
    ("reversedEdge", true),
    ("noReplayDepth", false),
    ("scanSpines", true),
    ("distribute", true),
    ("diagnose_wrap", true),
    ("resolution_error", true),
    ("native_valid", true),
    ("native_forged", false),
    ("decoded", true),
    ("bad_decode", false),
    ("path_found", true),
    ("render_model", true),
    ("disabled", true),
    ("ring_commutes", true),
    ("ring_differs", false),
    ("cert_valid", true),
    ("cert_bad_weight", false),
    ("split_valid", true),
    ("split_invalid", false),
    ("solver_clash", true),
    ("eliminate_clash", true),
    ("fallbackClash", true),
    ("exhaustedSearch", false),
    ("unit_priority", true),
    ("residue_found", true),
    ("residue_excluded", false),
    ("merge_literals", true),
    ("fits", true),
    ("overflows", false),
    ("relaxed", true),
];

fn decisions(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &(name, expected) in PROBLEMS {
        let call = global(name);
        let answer = global(if expected { "True" } else { "False" });
        let mut times = Vec::new();
        for round in 0..=if bench { 5 } else { 0 } {
            let start = std::time::Instant::now();
            let value = env
                .whnf(0, &call, 100_000_000)
                .unwrap_or_else(|err| panic!("{name}: {err:?}"));
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(value, answer, "{name}");
            if round > 0 {
                times.push(elapsed);
            } else {
                eprintln!("{name}={expected} first ns {elapsed}");
            }
        }
        if bench {
            times.sort_unstable();
            eprintln!("{name} median {:.6} ms", times[2] as f64 / 1e6);
        }
    }
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_tactic_engines_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
