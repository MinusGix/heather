#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/tactic_engines");

// Top-level declarations start in column zero, including the ring section.
// Registrations with a definition contribute one function each.
fn port_name(name: &str) -> &str {
    match name {
        "RingPoly::add_left_comm" => "add_left_comm",
        "RingPoly::add_swap_middle" => "add_swap_middle",
        "RingPoly::mul_left_comm" => "mul_left_comm",
        "RingPoly::pow_add" => "pow_add",
        "RingPoly::add_step_eval" => "add_step_eval",
        "RingPoly::add_into_eval" => "add_into_eval",
        "RingPoly::add_eval" => "add_eval",
        "RingPoly::neg_eval" => "neg_eval",
        "RingPoly::mono_mul" => "mono_mul",
        "RingPoly::scale_eval" => "scale_eval",
        "RingPoly::mul_eval" => "mul_eval",
        "RingExpr::norm_eval" => "norm_eval",
        "RingExpr::sound" => "sound",
        "RingExpr::eq_of_sub_zero" => "eq_of_sub_zero",
        "RingExpr::sound_with" => "sound_with",
        "RingNat::sound" => "nat_sound",
        "RingNat::sound_with" => "nat_sound_with",
        "RingPoly::add_step_eval_rel" => "add_step_eval_rel",
        "RingPoly::add_into_eval_rel" => "add_into_eval_rel",
        "RingPoly::add_eval_rel" => "add_eval_rel",
        "RingPoly::mono_mul_rel" => "mono_mul_rel",
        "RingPoly::scale_eval_rel" => "scale_eval_rel",
        "RingPoly::mul_eval_rel" => "mul_eval_rel",
        "RingExpr::norm_eval_rel" => "norm_eval_rel",
        "RingExpr::sound_rel" => "sound_rel",
        "RingExpr::sound_with_rel" => "sound_with_rel",
        "RingExpr::of_int_neg" => "of_int_neg",
        "RingExpr::neg_mul_rel" => "neg_mul_rel",
        "RingExpr::inv_add_rel" => "inv_add_rel",
        "RingExpr::rel_of_sub_unit" => "rel_of_sub_unit",
        "RingPoly::term_eval_rel" => "term_eval_rel",
        "RingPoly::neg_eval_rel" => "neg_eval_rel",
        "CutCtx::empty" => "cut_empty",
        "CutCtx::empty_mode" => "empty_mode",
        "CutCtx::with_omega_facts" => "with_omega_facts",
        "HGRefs::with_under" => "with_under",
        "RingNat::hyp" => "nat_hyp",
        "RingExpr::add_left_comm_rel" => "add_left_comm_rel",
        "RingExpr::mul_left_comm_rel" => "mul_left_comm_rel",
        "RingExpr::of_nat_add" => "of_nat_add",
        "RingExpr::of_nat_mul" => "of_nat_mul",
        "RingExpr::of_nat_succ" => "of_nat_succ",
        "RingExpr::hyp_add_rel" => "hyp_add_rel",
        "RingExpr::hyp_rel" => "hyp_rel",
        "RingPoly::mono_basis_rel" => "mono_basis_rel",
        "RingPoly::pow_add_rel" => "pow_add_rel",
        "RingExpr::eval" => "expr_eval",
        "RingExpr::eval_rel" => "expr_eval_rel",
        "RingPoly::eval_rel" => "poly_eval_rel",
        "RingPoly::eval" => "poly_eval",
        "RingPoly::neg" => "poly_neg",
        "RingPoly::add" => "poly_add",
        "RingPoly::mul" => "poly_mul",
        "RingNat::head" => "nat_head",
        "RingNat::tail" => "nat_tail",
        "RingNat::atom" => "nat_atom",
        "RingNat::eval" => "nat_eval",
        "CPoly::eval_add" => "eval_add",
        "CPoly::eval_comb" => "eval_comb",
        "CPoly::eval_scale" => "eval_scale",
        "CPoly::eval" => "linear_eval",
        "CPoly::neg" => "linear_neg",
        "CPoly::add" => "linear_add",
        "CPoly::scale" => "linear_scale",
        "IExpr::eval_to_poly" => "eval_to_poly",
        "IExpr::eval" => "int_eval",
        "CCBuild::empty" => "empty_build",
        "CCGraph::cc_of_snap" => "cc_of_snap",
        "CCGraph::node_at" => "node_at",
        "CCGraph::gen_of" => "gen_of",
        "CPoly::is_zero" => "is_zero",
        "CPoly::comb" => "comb",
        "CAtom::denote" => "denote",
        "IExpr::to_poly" => "to_poly",
        "RingExpr::head" => "head",
        "RingExpr::tail" => "tail",
        "RingExpr::atom" => "atom",
        "RingPoly::pow" => "pow",
        "RingPoly::mono" => "mono",
        "RingPoly::cmp_nat" => "cmp_nat",
        "RingPoly::then" => "then",
        "RingPoly::cmp" => "cmp",
        "RingPoly::SameNat" => "SameNat",
        "RingPoly::Same" => "Same",
        "RingPoly::term" => "term",
        "RingPoly::add_step" => "add_step",
        "RingPoly::add_into" => "add_into",
        "RingPoly::mul_mono" => "mul_mono",
        "RingPoly::scale" => "scale",
        "RingPoly::basis" => "basis",
        "RingExpr::norm" => "norm",
        "RingPoly::cmp_nat_succ" => "cmp_nat_succ",
        "RingPoly::cmp_nat_same" => "cmp_nat_same",
        "RingPoly::then_same" => "then_same",
        "RingPoly::cmp_same" => "cmp_same",
        "RingNat::lift" => "lift",
        "RingNat::lift_atoms" => "lift_atoms",
        "RingNat::atom_lift" => "atom_lift",
        "RingNat::eval_lift" => "eval_lift",
        "RingNat::lower" => "lower",
        "RingExpr::head_rel" => "head_rel",
        "RingExpr::tail_rel" => "tail_rel",
        "RingExpr::atom_rel" => "atom_rel",
        "RingPoly::pow_rel" => "pow_rel",
        "RingPoly::mono_rel" => "mono_rel",
        "RingPoly::term_eval" => "term_eval",
        "RingPoly::mono_basis" => "mono_basis",
        "RingExpr::hyp" => "hyp",
        "RingExpr::hyp_add" => "hyp_add",
        "CPoly::eval_is_zero" => "eval_is_zero",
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
            _ => panic!("unexpected declaration in {}", file.name),
        };
        assert!(declarations.insert(ast[header.name.kind], kind).is_none());
    }
    let proofs = declarations.values().filter(|&&k| k == "theorem").count();
    let loc = file.text.lines().count();
    let count = declarations.len();
    if matches!(file.name.as_str(), "support" | "arithmetic" | "entry") {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return 0;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/tactic")
        .join(format!("{}.hthr", file.name));
    let legacy = fs::read_to_string(path).unwrap();
    let mut mapped = 0;
    let mut total = 0;
    let mut mapped_proofs = 0;
    for line in legacy.lines() {
        let line = line.strip_prefix("register ").unwrap_or(line);
        let Some((tag, rest)) = line.split_once(' ') else {
            continue;
        };
        let kind = match tag {
            "fn" | "def" => "fn",
            "theorem" => "theorem",
            "record" | "inductive" => "data",
            _ => continue,
        };
        let name = rest
            .split(['(', '<', ' '])
            .next()
            .unwrap()
            .trim_end_matches(':');
        total += 1;
        if let Some(actual) = declarations.remove(port_name(name)) {
            assert_eq!(actual, kind);
            mapped += 1;
            mapped_proofs += usize::from(kind == "theorem");
        }
    }
    assert_eq!(
        (mapped, total, mapped_proofs),
        match file.name.as_str() {
            "simp_laws" => (8, 8, 0),
            "simp" => (25, 25, 6),
            "cutsat_diag" => (31, 31, 0),
            "ring" => (92, 92, 53),
            "cutsat_cert" => (224, 230, 142),
            "cutsat_solver" => (140, 140, 0),
            "hgrind_core" => (191, 191, 37),
            _ => panic!("unaccounted module {}", file.name),
        }
    );
    eprintln!(
        "{} {} -> {loc} LOC {count} decls {proofs} thms {mapped}/{total} mapped",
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
    assert_eq!(sources.len(), 10);
    let mut mapped = 0;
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
    assert_eq!(mapped, 711);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert_eq!(env.len(), 1739);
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
