//! Rung 1 `C0` micro-compiler strict `K0` verification tests.
//!
//! Verifies all three Rung 1 `C0` modules with `allow_axioms = false`:
//! 1. `lib/c0/c0.hthr` — straight-line + branchless conditional x86-64 codegen
//!    and end-to-end soundness (`compile_prog_sound`, `sample_abs_diff_sound`).
//! 2. `lib/c0/c0_asm.hthr` — structured x86-64 short-branch (`if_nz`) and
//!    backward-jump loop (`while_nz`) lowering and fetched-code soundness
//!    (`site_runs_c0_if_nz`, `sample_branch_prog_runs`, `site_runs_c0_while_nz`,
//!    `sample_sum_prog_runs`).
//! 3. `lib/c0/c0_mem.hthr` — flat 64-bit word memory loads and stores
//!    (`site_moves_c0_load`, `site_moves_c0_store`, `sample_mem_inc_runs`,
//!    `site_moves_c0_while_nz`, `sample_mem_sum_runs`).
//! 4. `lib/c0/c0_call.hthr` — near `CALL`/`RET` subroutines with stack
//!    discipline (`near_forward_small`, `site_returns_c0_stmt`,
//!    `site_moves_c0_call`, `sample_call_prog_moves`).

use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_cli::export_k0::{DEFAULT_K0_FUEL, select_decls, translate_psi};
use heather_cli::loader;
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::{decode, encode};
use heather_elab::Elaborator;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn elab_c0_closure(rel_path: &str) -> Elaborator {
    let root = repo_root();
    let modules = loader::load(
        &root.join(rel_path),
        &[root.join("lib/std"), root.join("lib")],
    )
    .map_err(|e| e.msg)
    .expect("load C0 module");
    let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
    let (cache, _) = heather_cache::Cache::open(decl_cache);
    let cache = Arc::new(cache);
    let mut e = Elaborator::with_prelude_for_export().expect("prelude");
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    for m in &modules {
        e.elab_module_source(&m.name, &m.src)
            .unwrap_or_else(|err| panic!("{}: {err}", m.name));
    }
    e.set_gate(Arc::new(heather_elab::gate::NoGate));
    e
}

fn check_c0_roots(e: &Elaborator, label: &str, roots: &[&str]) {
    let bridged = translate_psi(e);
    let root_strings: Vec<String> = roots.iter().map(|s| (*s).to_string()).collect();
    let pruned = select_decls(bridged, &root_strings, false).expect("select C0 roots");
    let wire_text = encode(&pruned);
    let decoded = decode(&wire_text).expect("decode C0 wire");
    assert_eq!(decoded.len(), pruned.len());

    let report = check_env(
        &decoded,
        CheckConfig {
            fuel_per_decl: DEFAULT_K0_FUEL,
            allow_axioms: false,
            max_level: None,
        },
    );
    eprintln!(
        "K0 C0 sweep ({label}): {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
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
        "{label}: expected 100% strict K0 verification"
    );
    for name in roots {
        let idx = decoded.iter().position(|d| d.name == *name).unwrap();
        assert_eq!(
            report.statuses[idx],
            DeclStatus::Verified,
            "root {name} not verified"
        );
    }
}

#[test]
fn k0_verifies_rung1_c0_and_k05_dag_strictly() {
    let e = elab_c0_closure("lib/c0/k0_5_dag.hthr");
    check_c0_roots(
        &e,
        "lib/c0/c0.hthr",
        &[
            "c0::compile_prog_sound",
            "c0::sample_abs_diff_sound",
            "c0::compile_bytes",
            "c0::sample_abs_diff_bytes_eq",
        ],
    );
    check_c0_roots(
        &e,
        "lib/c0/c0_asm.hthr",
        &[
            "c0_asm::site_runs_c0_if_nz",
            "c0_asm::sample_branch_prog_runs",
            "c0_asm::sample_branch_bytes",
            "c0_asm::sample_branch_bytes_eq",
            "c0_asm::site_runs_c0_while_nz",
            "c0_asm::sample_sum_prog_runs",
            "c0_asm::sample_sum_bytes",
            "c0_asm::sample_sum_bytes_eq",
        ],
    );
    check_c0_roots(
        &e,
        "lib/c0/c0_mem.hthr",
        &[
            "c0_mem::site_moves_c0_load",
            "c0_mem::site_moves_c0_store",
            "c0_mem::sample_mem_inc_runs",
            "c0_mem::sample_mem_inc_bytes",
            "c0_mem::sample_mem_inc_bytes_eq",
            "c0_mem::site_moves_c0_while_nz",
            "c0_mem::sample_mem_sum_runs",
            "c0_mem::sample_mem_sum_bytes",
            "c0_mem::sample_mem_sum_bytes_eq",
        ],
    );
    check_c0_roots(
        &e,
        "lib/c0/c0_call.hthr",
        &[
            "c0_call::near_forward_small",
            "c0_call::site_returns_c0_stmt",
            "c0_call::site_moves_c0_call",
            "c0_call::sample_call_prog_moves",
            "c0_call::sample_call_bytes",
            "c0_call::sample_call_bytes_eq",
        ],
    );
    check_c0_roots(
        &e,
        "lib/c0/k0_5_dag.hthr",
        &[
            "k0_5_dag::k05_dag_acyclic_runs",
            "k0_5_dag::k05_dag_acyclic_bytes",
            "k0_5_dag::k05_dag_acyclic_bytes_eq",
        ],
    );
}

#[test]
fn k0_verifies_c0_ir_structured_compiler_strictly() {
    let e = elab_c0_closure("lib/c0/c0_ir.hthr");
    check_c0_roots(
        &e,
        "lib/c0/c0_ir.hthr",
        &[
            "c0_ir::near_forward_any",
            "c0_ir::near_back_any",
            "c0_ir::compile_cmd_extends",
            "c0_ir::compile_cmd_sound",
            "c0_ir::sample_ir_prog_runs",
            "c0_ir::sample_ir_bytes",
        ],
    );
}
