#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/statements.rs"]
mod library;

use heather_k1::{Decl, wire};
use heather_k1_modules::{files, reference};
use heather_syntax_v2::{Item, parse_file};
use library::{LIMITS, statements};
use std::collections::BTreeMap;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/c0");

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

    assert_eq!(actual.len(), 1938);
    coverage(actual);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    // The small kernel checks every proof. Evaluation needs only definitions.
    let decls = wire::decode(&bytes).unwrap();
    let report = reference(&decls, 400_000_000).unwrap();
    assert_eq!((report.entries, report.axioms), (3196, 0));
    assert!(report.unfinished.is_empty() && report.dependent.is_empty(), "{report:?}");
    let env = wire::replay(&statements(&decls), LIMITS).unwrap();
    assert_eq!(env.len(), module.env().len());
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);

    // Editing proofs in a cached project is tested on std, in k1-modules.
    if !bench { return }
    let dir = std::env::temp_dir().join(format!("k1-full-c0-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_c0_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg("bench")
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

// Frozen from legacy-final-2026-12:lib/c0. No checkout of the tag is needed.
// Each line lists the promoted owner, kind and names. Removing each key
// prevents a helper or a shared declaration from earning credit twice.
// Records and the existential K0Reduces map to structs.
// The fund_ prefix disambiguates the context theorem also defined in k0_subst_cong.
fn coverage(mut actual: BTreeMap<(String, String), &str>) {
    let mut mapped = 0;
    let mut theorems = 0;
    for (source, expected, rows) in [
        (
            "k0_spec",
            158,
            "
            judgments fn k0_max_level K0Step K0Valid K0CtxWF K0HasType K0DefEqTy K0DefEq K0IsType
            k0_spec fn k0_nat_eqb k0_nat_ltb K0Ctx K0Env k0_env_get k0_env_body k0_env_push
            k0_spec fn k0_ctx_push k0_loose_bvars
            k0_spec inductive K0Expr
            k0_spec struct K0Decl
            k0_exec fn k0_lift_aux
            k0_batch fn k0_lift k0_ctx_lookup k0_subst_at k0_subst k0_subst2 k0_subst3 k0_mk_vec
            k0_batch fn k0_mk_fin k0_mk_nth
            environment fn k0_expr_levels_within k0_decl_levels_within K0StrictEnvWF
            environment fn K0StrictEnvWFLe3
            environment theorem k0_lift_zero k0_env_get_push_lt k0_env_get_push_eq k0_env_wf_nil
            environment theorem k0_strict_env_wf_nil k0_strict_env_wf_le3_nil k0_list_take_append_le
            environment theorem k0_list_take_all k0_nat_lt_dec k0_env_take_push_lt
            environment theorem k0_env_take_push_eq k0_env_get_push_gt k0_env_wf_push_none
            environment theorem k0_option_some_inj k0_env_wf_push_decl k0_strict_env_wf_push_def
            environment theorem k0_strict_env_wf_le3_push_def
            k0_batch theorem k0_ctx_lookup_zero
            judgments inductive K0Judge CtxWFStep HasTypeBaseStep HasTypePairUnitStep HasTypeSumStep
            judgments inductive HasTypeNatIdStep HasTypeIrrStep HasTypeTreeStep HasTypeStep
            judgments inductive DefEqTyStep DefEqEquivStep DefEqBetaNatStep DefEqIotaStep
            judgments inductive DefEqEtaStep DefEqCongFormStep DefEqCongProjStep DefEqCongTreeStep
            judgments inductive DefEqCongElimStep DefEqRuleStep DefEqCongStep DefEqStep
            k0_lift fn k0_nat_lit_pred
            judgments struct K0PairData K0CaseData K0ElimNatData K0JData K0ElimSquashData K0WData
            judgments struct K0WfData K0BetaAppData K0CongBinData K0CongEqData K0CongAppData
            judgments struct K0CongCtor3Data K0CongSupData K0CongSupfData K0CongEmptyData
            judgments struct K0CongCaseData K0CongElimNatData K0CongJData K0CongElimWData
            judgments struct K0CongElimWfData
            k0_scope fn K0EnvExt ctx_wf_step_map has_type_base_step_map has_type_pair_unit_step_map
            k0_scope fn has_type_sum_step_map has_type_nat_id_step_map has_type_irr_step_map
            k0_scope fn has_type_tree_step_map has_type_step_map def_eq_ty_step_map
            k0_scope fn def_eq_equiv_step_map def_eq_beta_nat_step_map def_eq_iota_step_map
            k0_scope fn def_eq_eta_step_map def_eq_cong_form_step_map def_eq_cong_proj_step_map
            k0_scope fn def_eq_cong_tree_step_map def_eq_cong_elim_step_map def_eq_rule_step_map
            k0_scope fn def_eq_cong_step_map def_eq_step_map K0EnvWF
            k0_scope theorem k0_valid_mono_ext k0_valid_mono
            judgments theorem k0_ctx_wf_nil k0_def_eq_ty_top_sort
            rules theorem k0_ctx_wf_cons k0_has_type_var k0_has_type_const k0_has_type_sort
            rules theorem k0_has_type_pi k0_has_type_lam k0_has_type_app k0_has_type_nat
            rules theorem k0_has_type_zero k0_has_type_succ k0_has_type_conv k0_def_eq_refl
            rules theorem k0_def_eq_symm k0_def_eq_trans k0_def_eq_conv k0_def_eq_beta_app
            rules theorem k0_def_eq_ty_of_sort k0_def_eq_ty_symm k0_def_eq_ty_trans
            rules theorem k0_is_type_of_has_type k0_is_type_left k0_is_type_right
            rules theorem k0_spec_arena_decode_id_nat k0_spec_id_nat_typed k0_spec_id_nat_beta
            rules struct K0ArenaNode K0ArenaDecl
            rules fn k0_opt_map1 k0_opt_map2 k0_opt_map3 k0_opt_map4 k0_decode_b0 k0_decode_b1
            rules fn k0_decode_b2 k0_decode_b3 k0_decode_node_step k0_decode_arena_node
            rules fn k0_decode_arena_decl k0_decode_arena_env
        ",
        ),
        (
            "k0_batch",
            34,
            "
            k0_batch fn k0_traverse lift_var sa_var
            k0_batch theorem k0_cong1 k0_cong2 k0_cong3 k0_cong4 k0_traverse_id k0_traverse_comp
            k0_batch theorem k0_traverse_noop_of_loose_le k0_lift_eq_traverse
            k0_batch theorem k0_subst_at_eq_traverse
            spines fn sm_var k0_subst_many k0_apps k0_lams
            spines theorem k0_lift_aux_eq_traverse k0_subst_many_noop_of_loose_le k0_lift_add_split
            spines theorem k0_batch_eqb_refl k0_batch_eq_of_eqb k0_subst_many_lift_cancel
            spines theorem k0_subst_many_snoc k0_subst_many_nil k0_subst_lift_cancel
            spines theorem k0_eta_cancel_var k0_eta_cancel k0_apps_snoc k0_reduces_apps_head
            spines theorem k0_subst_at_lams list_snoc_of_pos k0_reduces_beta_empty
            spines theorem k0_reduces_beta_many_aux k0_reduces_beta_many
        ",
        ),
        (
            "k0_exec",
            40,
            "
            k0_spec theorem nat_max_le_l_inv nat_max_le_r_inv
            k0_exec theorem nat_max4_inv nat_sub_le_add_r k0_nat_ltb_false_of_le nat_leb_true_of_le
            k0_exec theorem k0_nat_ltb_true_of_lt k0_nat_eqb_false_of_lt nat_leb_false_of_lt
            k0_exec theorem k0_lift_aux_noop_of_loose_le k0_lift_noop_of_loose_le
            k0_exec theorem k0_subst_at_noop_of_loose_le k0_red_cong_a_mono k0_red_cong_b_mono
            k0_exec theorem k0_red_step_mono k0_red_n_mono k0_reduces_refl k0_reduces_head_a
            k0_exec theorem k0_reduces_head_b k0_reduces_trans k0_reduces_cong_app
            k0_exec theorem k0_reduces_cong_fst k0_reduces_cong_snd k0_reduces_cong_unsq
            k0_exec theorem k0_reduces_cong_case k0_reduces_cong_elimnat k0_reduces_cong_j
            k0_exec theorem k0_reduces_cong_elimsq k0_reduces_cong_elimw k0_reduces_cong_elimwf
            k0_exec fn k0_elimw_rhs k0_elimwf_rhs K0RedN
            k0_exec inductive K0HeadRedexA K0HeadRedexB K0RedCongA K0RedCongB K0RedStep
            k0_exec struct K0Reduces K0SoundnessMeta
        ",
        ),
        (
            "k0_lift",
            19,
            "
            k0_lift theorem k0_traverse_square k0_lift_traverse k0_lift_var_lt k0_lift_var_ge
            k0_lift theorem k0_lift_comm_var k0_lift_comm k0_sa_lt k0_sa_eq k0_sa_gt
            k0_lift theorem k0_lift_subst_var k0_sa_traverse k0_lift_subst_at k0_lift_subst2
            k0_lift theorem k0_lift_subst3 k0_lift_vec k0_lift_nth k0_lift_pred k0_lift_subst
            k0_lift theorem k0_lift_twice
        ",
        ),
        (
            "k0_subst",
            13,
            "
            k0_subst theorem k0_lift_inside k0_sa_closed k0_sa_cancel k0_sa_lift_var k0_sa_lift
            k0_subst theorem k0_sa_comp_var k0_sa_comp k0_sa_subst k0_sa_subst2 k0_sa_subst3
            k0_subst theorem k0_sa_vec k0_sa_nth k0_sa_pred
        ",
        ),
        (
            "k0_scope",
            15,
            "
            k0_scope theorem k0_env_take_ext k0_has_type_ext k0_env_well_typed k0_lookup_bound
            k0_scope theorem k0_scope_max2 k0_scope_max3 k0_scope_max4 k0_scope_step k0_scope_at
            k0_scope theorem k0_has_type_loose_bvars k0_closed_of_has_type k0_env_closed
            k0_scope fn K0EnvWellTyped K0Scope K0EnvClosed
        ",
        ),
        (
            "k0_primitive_levels",
            9,
            "
            k0_primitive_levels fn K0PrimitiveBound
            k0_primitive_levels theorem k0_primitive_bound_at k0_primitive_bound k0_level_unit
            k0_primitive_levels theorem k0_level_triv k0_level_empty k0_level_sempty
            k0_primitive_levels theorem k0_top_primitives k0_primitive_overflow
        ",
        ),
        (
            "k0_transport",
            6,
            "
            k0_weaken theorem k0_weaken_eq k0_weaken_eq_ty k0_weaken_eq_under
            k0_substitution theorem k0_elim_nat_step_conv k0_ctx_conv_under
            spines theorem k0_eta_cancel_under
        ",
        ),
        (
            "k0_weaken",
            33,
            "
            k0_weaken fn k0_insert K0InsertOk k0_shift_index k0_shift_judge K0WeakPremise
            k0_weaken theorem k0_lift_index k0_shift_succ k0_lookup_succ k0_lookup_insert
            k0_weaken theorem k0_weak_context k0_lift_eq k0_lift_closed k0_weak_has_type_base
            k0_weaken theorem k0_weak_has_type_pair_unit k0_weak_has_type_sum
            k0_weaken theorem k0_weak_has_type_nat_id k0_weak_has_type_irr k0_weak_has_type_tree
            k0_weaken theorem k0_weak_def_eq_ty k0_weak_def_eq_equiv k0_weak_def_eq_beta_nat
            k0_weaken theorem k0_weak_def_eq_iota k0_weak_def_eq_eta k0_weak_def_eq_cong_form
            k0_weaken theorem k0_weak_def_eq_cong_proj k0_weak_def_eq_cong_tree
            k0_weaken theorem k0_weak_def_eq_cong_elim k0_weak_has_type k0_weak_def_eq k0_weak_step
            k0_weaken theorem k0_weaken_at k0_weaken_has_type k0_weaken_under
        ",
        ),
        (
            "k0_substitution",
            39,
            "
            k0_substitution fn k0_drop_binder K0CanSubst k0_subst_judge k0_sub_bound K0SubLookup
            k0_substitution fn K0SubResult K0SubPremise
            k0_substitution theorem k0_sub_bound_ge k0_sub_bound_extra k0_sub_lookup_zero
            k0_substitution theorem k0_sub_lookup_push k0_sub_context k0_sa_eq_of_eq
            k0_substitution theorem k0_sub_has_type_base k0_sub_has_type_pair_unit
            k0_substitution theorem k0_sub_has_type_sum k0_sub_has_type_nat_id k0_sub_has_type_irr
            k0_substitution theorem k0_sub_has_type_tree k0_sub_def_eq_ty k0_sub_def_eq_equiv
            k0_substitution theorem k0_sub_def_eq_beta_nat k0_sub_def_eq_iota k0_sub_def_eq_eta
            k0_substitution theorem k0_sub_def_eq_cong_form k0_sub_def_eq_cong_proj
            k0_substitution theorem k0_sub_def_eq_cong_tree k0_sub_def_eq_cong_elim k0_sub_has_type
            k0_substitution theorem k0_sub_def_eq k0_sub_pad k0_sub_step k0_substitution_at
            k0_substitution theorem k0_subst_has_type k0_subst_def_eq_ty k0_ctx_conv_var
            k0_substitution theorem k0_ctx_conv_has_type k0_ctx_conv_def_eq_ty
            k0_weaken theorem k0_lookup_tail
        ",
        ),
        (
            "k0_subst_cong",
            26,
            "
            k0_subst_cong fn k0_v_max3 K0MoveTyping K0SortValidity K0VariedType
            k0_subst_cong theorem k0_le3_1 k0_le3_2 k0_le3_3 k0_app_cong k0_ctx_domain_at
            k0_subst_cong theorem k0_subst_val_cong k0_move_suffix k0_move_push k0_pi_cong_ty
            k0_subst_cong theorem k0_open_beta k0_open_cong k0_pair_zero k0_subst_has_type_at
            k0_subst_cong theorem k0_sub_pair_sort k0_pair_push k0_sub_pair_pi k0_sub_pair_types
            k0_subst_cong theorem k0_ctx_wf_of_def_eq_ty k0_subst_cong_ty k0_subst2_cong_ty
            spines theorem k0_eta_cancel_at
            k0_subst_cong struct K0SubPair
        ",
        ),
        (
            "k0_inversion",
            17,
            "
            k0_inversion fn K0TypingView K0TypeView K0DefEqRegular K0NeedsSort
            k0_inversion theorem k0_view_cast k0_view_base k0_view_pair_unit k0_view_sum
            k0_inversion theorem k0_view_nat_id k0_view_irr k0_view_tree k0_typing_view_at
            k0_inversion theorem k0_ctx_wf_of_has_type_at k0_ctx_wf_of_has_type k0_type_views_at
            k0_inversion theorem k0_is_type_inv k0_is_type_has_sort
        ",
        ),
        (
            "k0_fund_main",
            25,
            "
            k0_fund_main theorem fund_prefix_at fund_hasType_prefix fund_defEqTy_prefix
            k0_fund_main theorem fund_defEq_prefix k0_def_eq_delta_intro deltaInf_none_eq_bot
            k0_fund_main theorem deltaInf_some_eq_pD constRel_step_slot constRel_all consEnv_bot_eq
            k0_fund_main theorem relSubst_id_of_ctxWF_at relSubst_id_of_ctxWF
            k0_fund_main theorem k0_ctx_wf_of_def_eq_ty_at fund_ctx_wf_of_def_eq_ty fund_hasType
            k0_fund_main theorem fund_defEqTy fund_defEq k0_def_eq_ty_pi_inj k0_def_eq_ty_sigma_inj
            k0_fund_main theorem k0_def_eq_ty_sum_inj k0_def_eq_ty_id_inj k0_def_eq_ty_squash_inj
            k0_fund_main theorem k0_def_eq_ty_w_inj k0_def_eq_ty_wf_inj_same_level
            k0_fund_main theorem k0_def_eq_ty_wf_inj
        ",
        ),
        (
            "k0_uniqueness",
            42,
            "
            k0_uniqueness fn K0ConvOpt K0RawInv K0ValidityAt K0UniqAt K0SmallTyEquiv
            k0_uniqueness theorem k0_conv_opt_to_def_eq_ty k0_conv_opt_trans_right
            k0_uniqueness theorem k0_conv_opt_def_eq k0_has_type_s_eq k0_has_type_squash
            k0_uniqueness theorem k0_id_up_subst k0_raw_inv_cast k0_raw_inv_base
            k0_uniqueness theorem k0_raw_inv_pair_unit k0_raw_inv_sum k0_raw_inv_nat_id
            k0_uniqueness theorem k0_raw_inv_irr k0_raw_inv_tree k0_has_type_raw_inv_at
            k0_uniqueness theorem k0_has_type_raw_inv k0_validity_base k0_validity_pair_unit
            k0_uniqueness theorem k0_validity_sum_nat_id k0_validity_irr_tree k0_validity_at
            k0_uniqueness theorem k0_validity_of_env_wf k0_uniq_base k0_uniq_pair_unit
            k0_uniqueness theorem k0_uniq_sum_nat_id k0_uniq_irr_tree k0_type_uniqueness_at
            k0_uniqueness theorem k0_type_uniqueness k0_def_eq_ty_small_iff_at
            k0_uniqueness theorem k0_def_eq_ty_small_iff k0_def_eq_ty_to_def_eq_of_env_wf
            k0_uniqueness theorem k0_pi_inj_small k0_sigma_inj_small k0_sum_inj_small
            k0_uniqueness theorem k0_id_inj_small k0_squash_inj_small k0_w_inj_small k0_wf_inj_small
        ",
        ),
        (
            "k0_5_arena",
            29,
            "
            k0_5_arena fn imm64 compute_b0 compute_b1 compute_b2 arena_eq arena_lt check_child_h
            k0_5_arena fn set_b0_h set_b1_h set_b2_h guard_child_h process_internal_node_h
            k0_5_arena fn process_leaf_node_h store_node_meta_h validate_one_node_h arena_loop_cond
            k0_5_arena fn k0_5_arena_hbody k0_5_arena_fcmd compile_k0_5_arena_elf k0_5_arena_prog
            k0_5_arena fn k0_5_arena_bytes k0_5_arena_fast_bytes
            k0_5_arena theorem compile_k0_5_arena_elf_fits prog_len_compile_k0_5_arena_elf
            k0_5_arena theorem len_k0_5_arena_fcmd_le k0_5_arena_fits prog_len_k0_5_arena
            k0_5_arena theorem k0_5_arena_prog_bound k0_5_arena_returns
        ",
        ),
        (
            "k0_5_dag",
            42,
            "
            k0_5_dag struct DagNode
            k0_5_dag fn dag_nodes_at node_ok0 node_ok1 dag_nodes_acyclic k05_init_stmt
            k0_5_dag fn k05_ptr_step_stmt k05_check_node_body k05_prog_init k05_prog_tested
            k0_5_dag fn k05_prog_branched k05_prog_l0 k05_prog_a0 k05_prog_l1 k05_prog_a1
            k0_5_dag fn k05_prog_l2 k05_prog_a2 k05_prog_called k05_prog_looped k05_prog_ret_val
            k0_5_dag fn k05_prog_skip_callee k05_dag_acyclic_prog k05_dag_acyclic_bytes
            k0_5_dag fn k05_check_node_hex k05_dag_acyclic_hex
            k0_5_dag theorem near_forward_1024 k05_exit_lands k05_back_lands k05_add_10 k05_add_195
            k0_5_dag theorem k05_callee_body_len k05_lbl3_eq k05_lbl4_eq k05_call_d_eq k05_skip_d_eq
            k0_5_dag theorem k05_call_lands k05_skip_lands site_moves_c0_call_mem k05_dag_loop
            k0_5_dag theorem k05_dag_acyclic_runs k05_check_node_bytes_eq k05_dag_acyclic_bytes_eq
        ",
        ),
        (
            "k0_5_whnf",
            77,
            "
            k0_5_whnf fn load_ctx store_ctx store_ctx_imm load_arena store_arena load_work
            k0_5_whnf fn store_work alloc_reserve push_sub_frame pop_sub_frame accum_loose
            k0_5_whnf fn alloc_leaf_into_L1 rebuild_loose_calc rebuild_cmp_prefix
            k0_5_whnf fn rebuild_alloc_prefix rebuild_top_frame_of rebuild_top_frame
            k0_5_whnf fn subst_stage0_var subst_stage0_internal subst_s0_hdr subst_s0_tag_chk
            k0_5_whnf fn subst_stage0_of subst_stage0 subst_stage1 subst_stage2 subst_stage3
            k0_5_whnf fn subst_lift_hdr subst_lift_step_of subst_lift_step sub_loop_cond
            k0_5_whnf fn rps_push_prefix rps_post_suffix run_pending_subst_of run_pending_subst
            k0_5_whnf fn whnf_push_and_descend alloc_elim_nat rebuild_stuck_frame_dyn
            k0_5_whnf fn whnf_elim_nat_succ whnf_elim_nat_lit whnf_unwind_elim_nat_of
            k0_5_whnf fn whnf_unwind_elim_nat whnf_unwind_hdr whnf_unwind_pop whnf_unwind_app_br
            k0_5_whnf fn whnf_unwind_fst_br whnf_unwind_snd_br whnf_unwind_j_br whnf_unwind_case_br
            k0_5_whnf fn whnf_unwind_step_of whnf_unwind_step whnf_loop_cond whnf_outer_dispatch
            k0_5_whnf fn whnf_outer_step_of whnf_outer_step k0_5_whnf_init k0_5_whnf_body_of
            k0_5_whnf fn k0_5_whnf_body k0_5_whnf_prog
            k0_5_whnf theorem len_rebuild_loose_calc len_rebuild_top_frame len_subst_stage0_var
            k0_5_whnf theorem len_subst_stage0_internal len_subst_stage0 len_subst_stage1
            k0_5_whnf theorem len_subst_stage2 len_subst_stage3 len_subst_lift_step
            k0_5_whnf theorem len_run_pending_subst len_whnf_elim_nat_succ len_whnf_elim_nat_lit
            k0_5_whnf theorem len_whnf_unwind_elim_nat len_rebuild_stuck_frame_dyn
            k0_5_whnf theorem len_whnf_unwind_step len_whnf_outer_step len_k0_5_whnf_body
            k0_5_whnf theorem k0_5_whnf_prog_bound k0_5_whnf_returns
        ",
        ),
        (
            "k0_5_check",
            52,
            "
            k0_5_check fn k0_5_ep_cap hc_infer_sort hc_check hc_type_err hc_subst2 hc_mk_vec
            k0_5_check fn hc_mk_fin infer_sort_hbody infer_sort_fcmd check_hbody check_fcmd
            k0_5_check fn hc_lctx_word hc_lctx_store infer_leaves_0_9_h infer_10_19_h infer_20_24_h
            k0_5_check fn infer_cache_sync_h infer_hbody_of infer_hbody infer_fcmd infer_25_30_h
            k0_5_check fn infer_31_32_h infer_33_elimw_h infer_34_elimwf_h infer_33_34_w_wf_h_of
            k0_5_check fn infer_35_37_intro_h infer_38_case_h infer_39_elimnat_h infer_hi_hbody_of
            k0_5_check fn infer_hi_hbody infer_hi_fcmd hc_deps_push_child check_deps_step_h
            k0_5_check fn check_deps_hbody check_deps_fcmd hc_inc_summary hc_store_decl_slot
            k0_5_check fn check_env_one_decl_h check_env_hbody_of check_env_hbody check_env_fcmd
            k0_5_check fn compile_k0_5_check k0_5_check_size
            k0_5_check theorem compile_k0_5_check_fits prog_len_compile_k0_5_check len_chk_0_le
            k0_5_check theorem len_chk_1_le len_chk_2_le len_chk_3_le len_chk_4_le len_chk_5_le
            k0_5_check theorem k0_5_check_size_le
        ",
        ),
        (
            "k0_5_conv_sound",
            22,
            "
            k0_5_conv_sound fn host_extract_ge host_step_ge conv_r0 conv_r1 conv_r2 conv_r3 conv_r4
            k0_5_conv_sound fn conv_r5 conv_r6 conv_all_locs mk_conv_callee_core_lifted
            k0_5_conv_sound fn mk_conv_callee_same_leaf mk_conv_callee_delta_head
            k0_5_conv_sound fn mk_conv_callee_unfold_once mk_conv_callee_reduce_eq
            k0_5_conv_sound fn mk_conv_callee_eq_ty mk_conv_callee_eq_tm mk_conv_callee_eq_neut
            k0_5_conv_sound fn mk_conv_callee_eq_neut_hi
            k0_5_conv_sound struct ProgAfterConv ConvAllLocs
            k0_5_conv_sound theorem d_sub_ge_conv
        ",
        ),
        (
            "k0_5_elf",
            42,
            "
            k0_5_elf fn k0_5_bss_phdr k0_5_elf_header k0_5_elf_bytes k0_5_elf_header_nats elf_p12
            k0_5_elf fn elf_p20 elf_hdr elf_arena elf_stdin elf_stdin_cap elf_ctx elf_summary
            k0_5_elf fn elf_meta elf_lctx elf_decl_bodies elf_decl_tys elf_decls_in elf_visited
            k0_5_elf fn elf_work elf_arena_cap elf_decl_cap elf_work_cap elf_fuel store_imm64_at
            k0_5_elf fn copy_qword_at k0_5_init_ctx k0_5_start_prog k0_5_elf_prog
            k0_5_elf theorem k0_5_elf_header_len k0_5_elf_entry_bytes k0_5_elf_fits
            k0_5_elf theorem k0_5_elf_prog_len_eq k0_5_start_prog_len_le k0_5_arena_len_le
            k0_5_elf theorem k0_5_parse_text_len_le k0_5_pow2_14_eq k0_5_nat_le_pow2_14
            k0_5_elf theorem k0_5_pow2_add_le k0_5_nat_le_pow2_17_81920 k0_5_elf_const_fits_19
            k0_5_elf theorem k0_5_elf_file_fits_1m k0_5_elf_exit_contract
        ",
        ),
        (
            "k0_5_check_sound",
            21,
            "
            k0_5_check_sound struct ProgAfterCheck CheckAllLocs
            k0_5_check_sound fn check_r0 check_r1 check_r2 check_r3 check_r4 check_all_locs
            k0_5_check_sound fn mk_check_callee_infer_sort mk_check_callee_check
            k0_5_check_sound fn mk_check_callee_infer mk_check_callee_infer_hi cc_vac_target
            k0_5_check_sound fn cc_step_30 cc_step_26 cc_step_21 cc_step_15 cc_step_10 cc_step_5
            k0_5_check_sound theorem conv_check_callees_le k0_5_conv_check_callees
        ",
        ),
    ] {
        let mut found = 0;
        for row in rows.lines().filter(|row| !row.trim().is_empty()) {
            let mut fields = row.split_whitespace();
            let owner = fields.next().unwrap();
            let kind = fields.next().unwrap();
            for name in fields {
                let key = (owner.to_owned(), name.to_owned());
                assert_eq!(actual.remove(&key), Some(kind), "{source} {key:?}");
                found += 1;
                theorems += usize::from(kind == "theorem");
            }
        }
        assert_eq!(found, expected, "{source}");
        mapped += found;
    }
    assert_eq!((mapped, theorems), (761, 387));
}
