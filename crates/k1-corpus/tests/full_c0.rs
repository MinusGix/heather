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
// declarations. Unlisted names stay in their original module.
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
        ("k0_subst_cong", "k0_eta_cancel_at") => "spines",
        ("k0_substitution", "k0_lookup_tail") => "k0_weaken",
        _ => file,
    }
}

// Only these declarations are claimed for partial modules. Keep source order.
fn partial(file: &str) -> Option<&'static [&'static str]> {
    Some(match file {
        "k0_transport" => &["k0_eta_cancel_under"],
        "k0_weaken" => &[
            "k0_insert",
            "K0InsertOk",
            "k0_shift_index",
            "k0_lift_index",
            "k0_shift_succ",
            "k0_lookup_succ",
            "k0_lookup_insert",
            "k0_shift_judge",
            "K0WeakPremise",
            "k0_weak_context",
            "k0_lift_eq",
            "k0_lift_closed",
            "k0_weak_has_type_base",
            "k0_weak_def_eq_ty",
        ],
        "k0_substitution" => &[
            "k0_drop_binder",
            "K0CanSubst",
            "k0_subst_judge",
            "k0_sub_bound",
            "k0_sub_bound_ge",
            "k0_sub_bound_extra",
            "K0SubLookup",
            "K0SubResult",
            "K0SubPremise",
            "k0_lookup_tail",
            "k0_sub_lookup_zero",
            "k0_sa_eq_of_eq",
        ],
        "k0_subst_cong" => &[
            "k0_v_max3",
            "k0_le3_1",
            "k0_le3_2",
            "k0_le3_3",
            "k0_app_cong",
            "k0_ctx_domain_at",
            "k0_eta_cancel_at",
            "K0MoveTyping",
            "K0SubPair",
            "K0SortValidity",
            "K0VariedType",
            "k0_ctx_wf_of_def_eq_ty",
        ],
        "k0_fund_main" => &["k0_def_eq_delta_intro"],
        "k0_uniqueness" => &[
            "K0ConvOpt",
            "k0_conv_opt_to_def_eq_ty",
            "k0_conv_opt_trans_right",
            "k0_conv_opt_def_eq",
            "k0_has_type_s_eq",
            "k0_has_type_squash",
            "k0_id_up_subst",
        ],
        "k0_5_arena" => &[
            "imm64",
            "compute_b0",
            "compute_b1",
            "compute_b2",
            "arena_eq",
            "arena_lt",
            "check_child_h",
            "set_b0_h",
            "set_b1_h",
            "set_b2_h",
            "guard_child_h",
            "process_internal_node_h",
            "process_leaf_node_h",
            "store_node_meta_h",
            "validate_one_node_h",
            "arena_loop_cond",
            "k0_5_arena_hbody",
            "k0_5_arena_fcmd",
            "compile_k0_5_arena_elf",
            "k0_5_arena_prog",
            "len_k0_5_arena_fcmd_le",
        ],
        "k0_5_dag" => &[
            "DagNode",
            "dag_nodes_at",
            "node_ok0",
            "node_ok1",
            "dag_nodes_acyclic",
            "k05_init_stmt",
            "k05_ptr_step_stmt",
            "k05_check_node_body",
            "k05_prog_init",
            "k05_prog_tested",
            "k05_prog_branched",
            "k05_prog_l0",
            "k05_prog_a0",
            "k05_prog_l1",
            "k05_prog_a1",
            "k05_prog_l2",
            "k05_prog_a2",
            "k05_prog_called",
            "k05_prog_looped",
            "k05_prog_ret_val",
            "k05_prog_skip_callee",
            "k05_dag_acyclic_prog",
            "k05_dag_acyclic_bytes",
            "k05_exit_lands",
            "k05_back_lands",
            "k05_add_10",
            "k05_add_195",
            "k05_callee_body_len",
            "k05_lbl3_eq",
            "k05_lbl4_eq",
            "k05_call_d_eq",
            "k05_skip_d_eq",
            "k05_call_lands",
            "k05_skip_lands",
            "k05_check_node_hex",
            "k05_check_node_bytes_eq",
            "k05_dag_acyclic_hex",
            "k05_dag_acyclic_bytes_eq",
        ],
        "k0_5_whnf" => &[
            "load_ctx",
            "store_ctx",
            "store_ctx_imm",
            "load_arena",
            "store_arena",
            "load_work",
            "store_work",
            "alloc_reserve",
            "push_sub_frame",
            "pop_sub_frame",
            "accum_loose",
            "alloc_leaf_into_L1",
            "rebuild_loose_calc",
            "rebuild_cmp_prefix",
            "rebuild_alloc_prefix",
            "rebuild_top_frame_of",
            "rebuild_top_frame",
            "subst_stage0_var",
            "subst_stage0_internal",
            "subst_s0_hdr",
            "subst_s0_tag_chk",
            "subst_stage0_of",
            "subst_stage0",
            "subst_stage1",
            "subst_stage2",
            "subst_stage3",
            "subst_lift_hdr",
            "subst_lift_step_of",
            "subst_lift_step",
            "sub_loop_cond",
            "rps_push_prefix",
            "rps_post_suffix",
            "run_pending_subst_of",
            "run_pending_subst",
            "whnf_push_and_descend",
            "alloc_elim_nat",
            "rebuild_stuck_frame_dyn",
            "whnf_elim_nat_succ",
            "whnf_elim_nat_lit",
            "whnf_unwind_elim_nat_of",
            "whnf_unwind_elim_nat",
            "whnf_unwind_hdr",
            "whnf_unwind_pop",
            "whnf_unwind_app_br",
            "whnf_unwind_fst_br",
            "whnf_unwind_snd_br",
            "whnf_unwind_j_br",
            "whnf_unwind_case_br",
            "whnf_unwind_step_of",
            "whnf_unwind_step",
            "whnf_loop_cond",
            "whnf_outer_dispatch",
            "whnf_outer_step_of",
            "whnf_outer_step",
            "k0_5_whnf_init",
            "k0_5_whnf_body_of",
            "k0_5_whnf_body",
            "len_rebuild_loose_calc",
            "len_rebuild_top_frame",
            "len_subst_stage0_var",
            "len_subst_stage0_internal",
            "len_subst_stage0",
            "len_subst_stage1",
            "len_subst_stage2",
            "len_subst_stage3",
            "len_subst_lift_step",
            "len_run_pending_subst",
            "len_whnf_elim_nat_succ",
            "len_whnf_elim_nat_lit",
            "len_whnf_unwind_elim_nat",
            "len_rebuild_stuck_frame_dyn",
            "len_whnf_unwind_step",
            "len_whnf_outer_step",
            "len_k0_5_whnf_body",
            "k0_5_whnf_prog",
        ],

        "k0_5_check" => &[
            "k0_5_ep_cap",
            "hc_infer_sort",
            "hc_check",
            "hc_type_err",
            "hc_subst2",
            "hc_mk_vec",
            "hc_mk_fin",
            "infer_sort_hbody",
            "infer_sort_fcmd",
            "check_hbody",
            "check_fcmd",
            "hc_lctx_word",
            "hc_lctx_store",
            "infer_leaves_0_9_h",
            "infer_10_19_h",
            "infer_20_24_h",
            "infer_cache_sync_h",
            "infer_hbody_of",
            "infer_hbody",
            "infer_fcmd",
            "infer_25_30_h",
            "infer_31_32_h",
            "infer_33_elimw_h",
            "infer_34_elimwf_h",
            "infer_33_34_w_wf_h_of",
            "infer_35_37_intro_h",
            "infer_38_case_h",
            "infer_39_elimnat_h",
            "infer_hi_hbody_of",
            "infer_hi_hbody",
            "infer_hi_fcmd",
            "hc_deps_push_child",
            "check_deps_step_h",
            "check_deps_hbody",
            "check_deps_fcmd",
            "hc_inc_summary",
            "hc_store_decl_slot",
            "check_env_one_decl_h",
            "check_env_hbody_of",
            "check_env_hbody",
            "check_env_fcmd",
            "compile_k0_5_check",
            "k0_5_check_size",
            "len_chk_0_le",
            "len_chk_1_le",
            "len_chk_2_le",
            "len_chk_3_le",
            "len_chk_4_le",
            "len_chk_5_le",
            "k0_5_check_size_le",
        ],
        "k0_5_conv_sound" => &["d_sub_ge_conv"],
        "k0_5_check_sound" => &["check_r0", "check_r1", "check_r2", "check_r3", "check_r4"],
        "k0_5_elf" => &[
            "k0_5_bss_phdr",
            "k0_5_elf_header",
            "k0_5_elf_header_len",
            "k0_5_elf_bytes",
            "k0_5_elf_entry_bytes",
            "k0_5_elf_header_nats",
            "elf_p12",
            "elf_p20",
            "elf_hdr",
            "elf_arena",
            "elf_stdin",
            "elf_stdin_cap",
            "elf_ctx",
            "elf_summary",
            "elf_meta",
            "elf_lctx",
            "elf_decl_bodies",
            "elf_decl_tys",
            "elf_decls_in",
            "elf_visited",
            "elf_work",
            "elf_arena_cap",
            "elf_decl_cap",
            "elf_work_cap",
            "elf_fuel",
            "store_imm64_at",
            "copy_qword_at",
            "k0_5_init_ctx",
            "k0_5_start_prog",
            "k0_5_start_prog_len_le",
            "k0_5_arena_len_le",
            "k0_5_pow2_14_eq",
            "k0_5_nat_le_pow2_14",
            "k0_5_pow2_add_le",
            "k0_5_nat_le_pow2_17_81920",
        ],
        _ => return None,
    })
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
        ("k0_weaken", 33, 14),
        ("k0_substitution", 39, 12),
        ("k0_subst_cong", 26, 12),
        ("k0_inversion", 17, 17),
        ("k0_fund_main", 25, 1),
        ("k0_uniqueness", 42, 7),
        ("k0_5_arena", 29, 21),
        ("k0_5_dag", 42, 38),
        ("k0_5_whnf", 77, 75),
        ("k0_5_check", 52, 50),
        ("k0_5_conv_sound", 22, 1),
        ("k0_5_elf", 42, 35),
        ("k0_5_check_sound", 21, 5),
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
            if partial(file).is_some_and(|names| names.get(found) != Some(&name)) {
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
    assert_eq!(mapped, 577);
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
    assert_eq!(sources.len(), 25);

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
    assert_eq!(env.len(), 1957);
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
    ("benchWeaken", true),
    ("benchInversion", false),
    ("benchWhnf", true),
    ("benchWhnfError", false),
    ("benchAcyclic", true),
    ("benchBackEdge", false),
    ("benchCheckBody", true),
    ("benchMismatch", false),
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
