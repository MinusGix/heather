//! Rung 2 + Rung 2b `C0` ABI + complete `K0.5` native x86-64 type checker
//! (`k0_5_arena`, `k0_5_core`, `k0_5_conv`, `k0_5_check`, and standalone static
//! Linux ELF64 `k0_5_elf`) strict `K0` verification test.
//!
//! Elaborates the full Rung 2b closure (`lib/c0/k0_5_elf.hthr`, importing
//! `c0_ir`, `c0_func`, `k0_5_arena`, `k0_5_core`, `k0_5_conv`, and `k0_5_check`)
//! once, translates Ψ→`K0`, and verifies each root cone strictly
//! (`allow_axioms = false`) after a `.k0` wire encode/decode round-trip.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_cli::export_k0::{select_decls, translate_psi};
use heather_cli::loader;
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::{decode, encode};
use heather_elab::Elaborator;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[test]
fn k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly() {
    let root = repo_root();
    let search_dirs = [root.join("lib/std"), root.join("lib")];
    let modules = loader::load(&root.join("lib/c0/k0_5_elf.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load k0_5_elf closure");
    let parse_sound_modules = loader::load(&root.join("lib/c0/k0_5_parse_sound.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load k0_5_parse_sound closure");
    let alg_modules = loader::load(&root.join("lib/c0/k0_alg.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load k0_alg closure");

    let regularity_modules = loader::load(&root.join("lib/c0/k0_regularity.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load declarative regularity lemmas");
    let level_modules = loader::load(&root.join("lib/c0/k0_primitive_levels.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load primitive level regressions");
    let batch_modules = loader::load(&root.join("lib/c0/k0_batch.hthr"), &search_dirs)
        .map_err(|e| e.msg)
        .expect("load k0_batch closure");

    let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
    let (cache, _) = heather_cache::Cache::open(decl_cache);
    let cache = Arc::new(cache);
    let mut e = Elaborator::with_prelude_for_export().expect("prelude");
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut loaded = std::collections::HashSet::new();
    for m in modules
        .iter()
        .chain(parse_sound_modules.iter())
        .chain(alg_modules.iter())
        .chain(regularity_modules.iter())
        .chain(level_modules.iter())
        .chain(batch_modules.iter())
    {
        if loaded.insert(m.name.clone()) {
            e.elab_module_source(&m.name, &m.src)
                .unwrap_or_else(|err| panic!("{}: {err}", m.name));
        }
    }
    let whnf_src = std::fs::read_to_string(root.join("lib/c0/k0_5_whnf.hthr"))
        .expect("read lib/c0/k0_5_whnf.hthr");
    e.elab_module_source("k0_5_whnf", &whnf_src)
        .unwrap_or_else(|err| panic!("k0_5_whnf: {err}"));
    e.set_gate(Arc::new(heather_elab::gate::NoGate));

    let all_roots: &[&str] = &[
        // lib/c0/c0_func.hthr
        "c0_func::compile_fcmd_sound",
        "c0_func::compile_c0_fn_returns",
        "c0_func::compile_c0_fn_callee",
        "c0_func::compile_sysv_fn_returns",
        "c0_func::compile_sysv_entry_returns",
        "c0_func::prog_len_compile_sysv_fn_at_imm",
        "c0_func::compile_c0_fn_fits",
        "c0_func::prog_len_compile_c0_fn_step",
        "c0_func::sample_sysv_prog_bound",
        "c0_func::sample_sysv_returns",
        // lib/c0/c0_high.hthr
        "c0_high::compile_hexpr_sound",
        "c0_high::compile_hcmd_sound",
        "c0_high::compile_hfn_callee",
        "c0_high::compile_hsysv_returns",
        "c0_high::compile_hfn2_callee",
        "c0_high::compile_hsysv2_returns",
        "c0_high::demo_hash_prog_bound",
        "c0_high::demo_mix_is_callee",
        "c0_high::demo_hash_array_returns",
        "c0_high::demo_ergo_returns",
        // lib/c0/k0_5_parse.hthr + k0_5_parse_helpers_sound.hthr + k0_5_parse_sound.hthr
        "k0_5_parse::k0_5_parse_returns",
        "k0_5_parse::parse_u64_spec_of_hstep",
        "k0_5_parse::match_tag_spec_of_hstep",
        "k0_5_parse_helpers_sound::match_tag_spec_of_buf",
        "k0_5_parse_helpers_sound::parse_u64_spec_of_buf",
        "k0_5_parse_sound::k0_5_parse_machine_sound",
        // lib/c0/k0_spec.hthr
        "k0_spec::k0_valid_mono",
        "k0_spec::k0_strict_env_wf_le3_push_def",
        "k0_spec::k0_spec_id_nat_typed",
        // Endpoint typing for three groups of declarative equality rules.
        "k0_regularity::k0_reg_equiv",
        "k0_regularity::k0_reg_eta",
        "k0_regularity::k0_reg_beta_nat",
        // The maximum level is legal on primitives, but it has no successor sort.
        "k0_primitive_levels::k0_top_primitives",
        "k0_primitive_levels::k0_primitive_overflow",
        // lib/c0/k0_5_sound.hthr
        "k0_5_sound::k0_5_arena_sound",
        "k0_5_sound::k0_5_arena_decls_decode",
        "k0_5_sound::k0_5_whnf_step_trans",
        "k0_5_sound::k0_5_whnf_beta_sound",
        "k0_5_sound::k0_5_conv_ty_sound",
        "k0_5_sound::k0_5_check_env_sound",
        "k0_5_sound::k0_5_mem_sound",
        "k0_5_sound::k0_5_sound_id_nat_env",
        // lib/c0/k0_5_arena.hthr
        "k0_5_arena::k0_5_arena_prog_bound",
        "k0_5_arena::k0_5_arena_returns",
        // lib/c0/k0_5_core.hthr
        "k0_5_core::compile_k0_5_core_fits",
        "k0_5_core::prog_len_compile_k0_5_core",
        // lib/c0/k0_5_conv.hthr
        "k0_5_conv::compile_k0_5_conv_fits",
        "k0_5_conv::prog_len_compile_k0_5_conv",
        // lib/c0/k0_5_check.hthr
        "k0_5_check::compile_k0_5_check_fits",
        "k0_5_check::prog_len_compile_k0_5_check",
        // lib/c0/k0_5_whnf.hthr
        "k0_5_whnf::k0_5_whnf_prog_bound",
        "k0_5_whnf::k0_5_whnf_returns",
        // lib/c0/k0_5_elf.hthr
        "k0_5_elf::k0_5_elf_header_len",
        "k0_5_elf::k0_5_elf_entry_bytes",
        "k0_5_elf::k0_5_elf_fits",
        "k0_5_elf::k0_5_elf_file_fits_1m",
        "k0_5_elf::k0_5_elf_exit_contract",
        // Prefix transport also covers bodies, beyond the closedness needed by weakening.
        "k0_scope::k0_env_well_typed",
        // lib/c0/k0_alg.hthr (algorithmic-to-declarative K0 metatheory)
        "k0_alg::k0_alg_check_env_sound",
        "k0_alg::k0_alg_check_env_le3_sound",
        "k0_batch::k0_reduces_beta_many",
    ];

    let root_strings: Vec<String> = all_roots.iter().map(|s| (*s).to_string()).collect();
    let pruned = select_decls(translate_psi(&e), &root_strings, false)
        .unwrap_or_else(|err| panic!("k0_5_sweep: select_decls failed: {err}"));
    let wire_text = encode(&pruned);
    let decoded = decode(&wire_text).expect("decode K0 wire");
    assert_eq!(decoded.len(), pruned.len());

    let report = check_env(
        &decoded,
        CheckConfig {
            fuel_per_decl: 20_000_000,
            allow_axioms: false,
            max_level: Some(3),
        },
    );
    eprintln!(
        "K0 Rung 2b unified sweep: {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
        decoded.len(),
        report.verified_count(),
        report.skipped_fuel_count(),
        report.skipped_dep_count(),
        report.rejected_count(),
        wire_text.len(),
    );
    assert_eq!(
        report.verified_count(),
        decoded.len(),
        "k0_5_sweep: expected 100% strict K0 verification"
    );
    for name in all_roots {
        let idx = decoded.iter().position(|d| d.name == *name).unwrap();
        assert_eq!(
            report.statuses[idx],
            DeclStatus::Verified,
            "k0_5_sweep: root {name} not verified"
        );
    }
}
