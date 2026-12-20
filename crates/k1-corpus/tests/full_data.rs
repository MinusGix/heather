#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/data");

// Every unlisted legacy declaration retains its original name.
fn port_name(name: &str) -> &str {
    match name {
        "Node" => "GraphNode",
        "Array::to_list_exact" => "to_list_exact",
        "Fintype::all" => "all",
        "Fintype::any" => "any",
        "Fintype::card" => "card",
        "Fintype::enumerate" => "enumerate",
        "Fintype::find" => "finite_find",
        "Fintype::complete_of" => "complete_of",
        "Fintype::nodup_of" => "nodup_of",
        "Fintype::find_sound" => "find_sound",
        "Fintype::find_none" => "find_none",
        "Fintype::all_sound" => "all_sound",
        "Fintype::all_refute" => "all_refute",
        "Fintype::any_sound" => "any_sound",
        "Fintype::any_refute" => "any_refute",
        "Fintype::All" => "All",
        "Fintype::Any" => "Any",
        "Fintype::all_dec" => "all_dec",
        "Fintype::any_dec" => "any_dec",
        "Fintype::agree" => "agree",
        "Fintype::agree_sound" => "agree_sound",
        "Fintype::agree_refute" => "agree_refute",
        "Fintype::Agree" => "Agree",
        "Fintype::agree_dec" => "agree_dec",
        "Graph::bump" => "bump",
        "Graph::bump_checked" => "bump_checked",
        "Graph::bump_checked_by" => "bump_checked_by",
        "Graph::bump_checked_by_invalid" => "bump_checked_by_invalid",
        "Graph::bump_checked_by_valid" => "bump_checked_by_valid",
        "Graph::bump_checked_invalid" => "bump_checked_invalid",
        "Graph::bump_checked_shared" => "bump_checked_shared",
        "Graph::bump_checked_valid" => "bump_checked_valid",
        "Graph::bump_edge" => "bump_edge",
        "Graph::bump_follow" => "bump_follow",
        "Graph::bump_keeps" => "bump_keeps",
        "Graph::bump_shared" => "bump_shared",
        "Graph::edge" => "edge",
        "Graph::follow" => "follow",
        "Key::coded" => "coded",
        "Key::copies" => "copies",
        "Key::rec" => "rec",
        "Key::rep" => "rep",
        "Key::table" => "table",
        "List::len_u64" => "len_u64",
        "List::len_u64_le" => "len_u64_le",
        "List::len_u64_toNat" => "len_u64_toNat",
        "List::put_at" => "put_at",
        "List::len_put_at" => "len_put_at",
        "List::len_eq_put_at" => "len_eq_put_at",
        "List::put_at_eq_update" => "put_at_eq_update",
        "List::nth_put_at_same" => "nth_put_at_same",
        "List::nth_put_at_other" => "nth_put_at_other",
        "List::at_put_at_same" => "at_put_at_same",
        "List::at_put_at_other" => "at_put_at_other",
        "List::sum_map_put_at" => "sum_map_put_at",
        "List::all_bit_ext" => "all_bit_ext",
        "List::all_bit_pointwise" => "all_bit_pointwise",
        "List::annotate" => "annotate",
        "List::annotate_complete" => "annotate_complete",
        "List::annotate_cons" => "annotate_cons",
        "List::annotate_refused" => "annotate_refused",
        "List::annotate_success" => "annotate_success",
        "List::annotations" => "annotations",
        "List::any_bit_ext" => "any_bit_ext",
        "List::any_bit_pointwise" => "any_bit_pointwise",
        "List::count_ext" => "count_ext",
        "List::count_pointwise" => "count_pointwise",
        "List::filter_ext" => "filter_ext",
        "List::filter_pointwise" => "filter_pointwise",
        "List::find_ext" => "find_ext",
        "List::find_pointwise" => "find_pointwise",
        "List::foldl_ext" => "foldl_ext",
        "List::foldl_pointwise" => "foldl_pointwise",
        "List::foldr_ext" => "foldr_ext",
        "List::foldr_pointwise" => "foldr_pointwise",
        "List::map_ext" => "map_ext",
        "List::map_pointwise" => "map_pointwise",
        "List::split_by_ext" => "split_by_ext",
        "List::split_by_pointwise" => "split_by_pointwise",
        "List::update_ext" => "update_ext",
        "List::update_pointwise" => "update_pointwise",
        "Node::bumped" => "bumped",
        "Slot::clone_value" => "clone_value",
        "Slot::clone_value_eq" => "clone_value_eq",
        "Store::frees" => "frees",
        "Store::frees_inj" => "frees_inj",
        "Store::no_codec" => "no_codec",
        "Store::not_copy_bytes" => "not_copy_bytes",
        _ => name,
    }
}

fn coverage(file: &files::Source, ast: &heather_syntax_v2::Ast<'_>) -> usize {
    use std::collections::BTreeMap;
    let mut declarations = BTreeMap::new();
    for d in &ast.decls {
        let (header, kind) = match &d.kind.item {
            Item::Import(..) | Item::Register(..) => continue,
            Item::Theorem(h, ..) => (h, "theorem"),
            Item::Fn(h, ..) => (h, "fn"),
            Item::Inductive(h, ..) | Item::Struct(h, ..) => (h, "data"),
            Item::Axiom(..) => panic!("axiom in {}", file.name),
            _ => panic!("unexpected declaration in {}", file.name),
        };
        assert!(declarations.insert(ast[header.name.kind], kind).is_none());
    }
    let proofs = declarations.values().filter(|&&k| k == "theorem").count();
    let loc = file.text.lines().count();
    let count = declarations.len();
    if matches!(file.name.as_str(), "support" | "entry") {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return 0;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/data")
        .join(format!("{}.hthr", file.name));
    let legacy = fs::read_to_string(path).unwrap();
    if file.name == "data" {
        // The facade contains only selective exports. Count matching module
        // imports separately so an empty declaration set earns no credit.
        let exports: Vec<_> = legacy
            .lines()
            .filter_map(|line| {
                line.strip_prefix("export ")?
                    .split_once("::")
                    .map(|(module, _)| module)
            })
            .collect();
        assert_eq!(exports.len(), 19);
        let reached: Vec<_> = exports
            .into_iter()
            .filter(|name| file.imports.iter().any(|import| import == name))
            .collect();
        assert_eq!(reached, ["fintype", "tree"]);
        assert_eq!(count, 0);
        eprintln!("data {loc} LOC, 2/19 legacy modules imported directly");
        return 0;
    }
    // All named legacy declarations in these files begin in column zero.
    // Remove each match once. Added lemmas cannot fill an unmapped slot.
    let mut mapped = 0;
    for line in legacy.lines() {
        let Some((tag, rest)) = line.trim_start_matches("evidence ").split_once(' ') else {
            continue;
        };
        let kind = match tag {
            "fn" | "def" => "fn",
            "theorem" => "theorem",
            "class" | "record" | "inductive" => "data",
            _ => continue,
        };
        let name = rest
            .split(['(', '<', ' '])
            .next()
            .unwrap()
            .trim_end_matches(':');
        assert_eq!(
            declarations.remove(port_name(name)),
            Some(kind),
            "{}: {name}",
            file.name
        );
        mapped += 1;
    }
    eprintln!(
        "{} {} -> {loc} LOC {count} decls {proofs} thms {mapped} mapped",
        file.name,
        legacy.lines().count()
    );
    mapped
}

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut mapped = 0;
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        mapped += coverage(&file, &ast);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    assert_eq!(mapped, 127);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    workloads(&module, &env, bench);
    let dir = std::env::temp_dir().join(format!("k1-full-data-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_data_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_data() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const WORKLOADS: &[(&str, bool)] = &[
    ("lookup_hit", true),
    ("insert_hit", true),
    ("update_hit", true),
    ("membership", false),
    ("cardinality", true),
    ("combined_card", true),
    ("agreement", true),
    ("count_matches", true),
    ("finite_search", true),
    ("finite_all", true),
    ("shared_write", true),
    ("stale_write", false),
    ("mirror_size", true),
    ("annotation", true),
    ("word_length", true),
    ("small_wrap", true),
    ("dense_read", true),
    ("cloned", true),
];

fn workloads(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &(name, expected) in WORKLOADS {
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
            eprintln!("{name} median ns {}", times[2]);
        }
    }
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_data_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
