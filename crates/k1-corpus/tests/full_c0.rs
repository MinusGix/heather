#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::collections::BTreeMap;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/c0");

// All legacy names are retained. These are the exact owners of the moved
// declarations. Unlisted names stay in their original module. The two
// partial and helper cases are handled separately below.
fn owner<'a>(file: &'a str, name: &str) -> &'a str {
    match (file, name) {
        (
            "k0_spec",
            "k0_max_level"
            | "K0Judge"
            | "K0PairData"
            | "K0CaseData"
            | "K0ElimNatData"
            | "K0JData"
            | "K0ElimSquashData"
            | "K0WData"
            | "K0WfData"
            | "K0BetaAppData"
            | "K0CongBinData"
            | "K0CongEqData"
            | "K0CongAppData"
            | "K0CongCtor3Data"
            | "K0CongSupData"
            | "K0CongSupfData"
            | "K0CongEmptyData"
            | "K0CongCaseData"
            | "K0CongElimNatData"
            | "K0CongJData"
            | "K0CongElimWData"
            | "K0CongElimWfData"
            | "CtxWFStep"
            | "HasTypeBaseStep"
            | "HasTypePairUnitStep"
            | "HasTypeSumStep"
            | "HasTypeNatIdStep"
            | "HasTypeIrrStep"
            | "HasTypeTreeStep"
            | "HasTypeStep"
            | "DefEqTyStep"
            | "DefEqEquivStep"
            | "DefEqBetaNatStep"
            | "DefEqIotaStep"
            | "DefEqEtaStep"
            | "DefEqCongFormStep"
            | "DefEqCongProjStep"
            | "DefEqCongTreeStep"
            | "DefEqCongElimStep"
            | "DefEqRuleStep"
            | "DefEqCongStep"
            | "DefEqStep"
            | "K0Step"
            | "K0Valid"
            | "K0CtxWF"
            | "K0HasType"
            | "K0DefEqTy"
            | "K0DefEq"
            | "K0IsType"
            | "k0_ctx_wf_nil"
            | "k0_def_eq_ty_top_sort",
        ) => "judgments",
        ("k0_spec", "k0_lift_aux") => "k0_exec",
        (
            "k0_spec",
            "k0_lift" | "k0_ctx_lookup" | "k0_subst_at" | "k0_subst" | "k0_subst2" | "k0_subst3"
            | "k0_mk_vec" | "k0_mk_fin" | "k0_mk_nth" | "k0_ctx_lookup_zero",
        ) => "k0_batch",
        (
            "k0_spec",
            "k0_expr_levels_within"
            | "k0_decl_levels_within"
            | "k0_lift_zero"
            | "k0_env_get_push_lt"
            | "k0_env_get_push_eq"
            | "K0StrictEnvWF"
            | "K0StrictEnvWFLe3"
            | "k0_env_wf_nil"
            | "k0_strict_env_wf_nil"
            | "k0_strict_env_wf_le3_nil"
            | "k0_list_take_append_le"
            | "k0_list_take_all"
            | "k0_nat_lt_dec"
            | "k0_env_take_push_lt"
            | "k0_env_take_push_eq"
            | "k0_env_get_push_gt"
            | "k0_env_wf_push_none"
            | "k0_option_some_inj"
            | "k0_env_wf_push_decl"
            | "k0_strict_env_wf_push_def"
            | "k0_strict_env_wf_le3_push_def",
        ) => "environment",
        ("k0_spec", "k0_nat_lit_pred") => "k0_lift",
        (
            "k0_spec",
            "K0EnvExt"
            | "ctx_wf_step_map"
            | "has_type_base_step_map"
            | "has_type_pair_unit_step_map"
            | "has_type_sum_step_map"
            | "has_type_nat_id_step_map"
            | "has_type_irr_step_map"
            | "has_type_tree_step_map"
            | "has_type_step_map"
            | "def_eq_ty_step_map"
            | "def_eq_equiv_step_map"
            | "def_eq_beta_nat_step_map"
            | "def_eq_iota_step_map"
            | "def_eq_eta_step_map"
            | "def_eq_cong_form_step_map"
            | "def_eq_cong_proj_step_map"
            | "def_eq_cong_tree_step_map"
            | "def_eq_cong_elim_step_map"
            | "def_eq_rule_step_map"
            | "def_eq_cong_step_map"
            | "def_eq_step_map"
            | "k0_valid_mono_ext"
            | "k0_valid_mono"
            | "K0EnvWF",
        ) => "k0_scope",
        (
            "k0_spec",
            "k0_ctx_wf_cons"
            | "k0_has_type_var"
            | "k0_has_type_const"
            | "k0_has_type_sort"
            | "k0_has_type_pi"
            | "k0_has_type_lam"
            | "k0_has_type_app"
            | "k0_has_type_nat"
            | "k0_has_type_zero"
            | "k0_has_type_succ"
            | "k0_has_type_conv"
            | "k0_def_eq_refl"
            | "k0_def_eq_symm"
            | "k0_def_eq_trans"
            | "k0_def_eq_conv"
            | "k0_def_eq_beta_app"
            | "k0_def_eq_ty_of_sort"
            | "k0_def_eq_ty_symm"
            | "k0_def_eq_ty_trans"
            | "k0_is_type_of_has_type"
            | "k0_is_type_left"
            | "k0_is_type_right"
            | "K0ArenaNode"
            | "K0ArenaDecl"
            | "k0_opt_map1"
            | "k0_opt_map2"
            | "k0_opt_map3"
            | "k0_opt_map4"
            | "k0_decode_b0"
            | "k0_decode_b1"
            | "k0_decode_b2"
            | "k0_decode_b3"
            | "k0_decode_node_step"
            | "k0_decode_arena_node"
            | "k0_decode_arena_decl"
            | "k0_decode_arena_env"
            | "k0_spec_arena_decode_id_nat"
            | "k0_spec_id_nat_typed"
            | "k0_spec_id_nat_beta",
        ) => "rules",
        ("k0_exec", "nat_max_le_l_inv" | "nat_max_le_r_inv") => "k0_spec",
        (
            "k0_batch",
            "sm_var"
            | "k0_subst_many"
            | "k0_lift_aux_eq_traverse"
            | "k0_subst_many_noop_of_loose_le"
            | "k0_lift_add_split"
            | "k0_batch_eqb_refl"
            | "k0_batch_eq_of_eqb"
            | "k0_subst_many_lift_cancel"
            | "k0_subst_many_snoc"
            | "k0_subst_many_nil"
            | "k0_subst_lift_cancel"
            | "k0_eta_cancel_var"
            | "k0_eta_cancel"
            | "k0_apps"
            | "k0_lams"
            | "k0_apps_snoc"
            | "k0_reduces_apps_head"
            | "k0_subst_at_lams"
            | "list_snoc_of_pos"
            | "k0_reduces_beta_empty"
            | "k0_reduces_beta_many_aux"
            | "k0_reduces_beta_many",
        ) => "spines",
        ("k0_transport", "k0_eta_cancel_under") => "spines",
        _ => file,
    }
}

fn coverage(mut actual: BTreeMap<(String, String), &str>) {
    let mut mapped = 0;
    for (file, total, expected) in [
        ("k0_spec", 158, 158),
        ("k0_batch", 34, 34),
        ("k0_exec", 40, 40),
        ("k0_lift", 19, 19),
        ("k0_subst", 13, 13),
        ("k0_scope", 15, 15),
        ("k0_primitive_levels", 9, 9),
        ("k0_transport", 6, 1),
    ] {
        let legacy = fs::read_to_string(
            Path::new(ROOT)
                .join("../../../../lib/c0")
                .join(format!("{file}.hthr")),
        )
        .unwrap();
        let mut found = 0;
        let mut count = 0;
        for line in legacy.lines() {
            let Some((tag, tail)) = line.split_once(' ') else {
                continue;
            };
            let mut kind = match tag {
                "fn" | "def" => "fn",
                "theorem" => "theorem",
                "record" => "struct",
                "inductive" => "inductive",
                _ => continue,
            };
            let name = tail.split(['(', '<', ' ', ':']).next().unwrap();
            count += 1;
            if file == "k0_transport" && name != "k0_eta_cancel_under" {
                continue;
            }
            // The existential reduction witness is a dependent pair.
            if (file, name) == ("k0_exec", "K0Reduces") {
                assert_eq!(kind, "fn");
                kind = "struct";
            }
            let key = (owner(file, name).to_owned(), name.to_owned());
            assert_eq!(actual.remove(&key), Some(kind), "{file}: {key:?}");
            found += 1;
        }
        assert_eq!((count, found), (total, expected), "{file}");
        eprintln!("{file} {found}/{count}");
        mapped += found;
    }
    assert_eq!(mapped, 289);
    eprintln!(
        "mapped {mapped}, {} helpers and client declarations excluded",
        actual.len()
    );
}

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut actual = BTreeMap::new();
    assert_eq!(sources.len(), 12);

    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer", "axiom"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        for d in &ast.decls {
            let (h, kind) = match &d.kind.item {
                Item::Import(..) | Item::Register(..) => continue,
                Item::Namespace(..) if file.name == "entry" => continue,
                Item::Theorem(h, ..) => (h, "theorem"),
                Item::Fn(h, ..) => (h, "fn"),
                Item::Inductive(h, ..) => (h, "inductive"),
                Item::Struct(h, ..) => (h, "struct"),
                _ => panic!("unexpected item in {}", file.name),
            };
            assert!(
                actual
                    .insert((file.name.clone(), ast[h.name.kind].to_string()), kind)
                    .is_none()
            );
        }
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }

    coverage(actual);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);

    let dir = std::env::temp_dir().join(format!("k1-full-c0-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_c0_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_c0() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_c0_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[(&str, bool)] = &[
    ("benchSubst", true),
    ("benchScope", true),
    ("benchOpen", false),
    ("benchDag", true),
    ("benchDecode", true),
    ("benchCycle", false),
    ("benchBatch", true),
    ("benchCheck", true),
    ("benchReject", false),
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
            eprintln!("{name} median ns {}", times[2]);
        }
    }
}
