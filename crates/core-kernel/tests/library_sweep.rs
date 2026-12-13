//! Sweeps real Heather library modules (`lib/std/data/list.hthr`,
//! `lib/kernel_model/`, `itree`, `world`, `semiring`, `utf8`, `x86_64_asm_runs`)
//! through the shared `heather_cli::export_k0` Ψ→`K0` bridge and `.k0` wire
//! format, verifying them strictly in `K0` (`allow_axioms = false`).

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

fn elab_for_export(modules: &[loader::Module]) -> Elaborator {
    let root = repo_root();
    let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
    let (cache, _) = heather_cache::Cache::open(decl_cache);
    let cache = Arc::new(cache);
    let mut e = Elaborator::with_prelude_for_export().expect("prelude");
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    for m in modules {
        e.elab_module_source(&m.name, &m.src)
            .unwrap_or_else(|err| panic!("{}: {err}", m.name));
    }
    e.set_gate(Arc::new(heather_elab::gate::NoGate));
    e
}

fn sweep_file(
    rel_path: &str,
    out_stem: &str,
    fuel_per_decl: u64,
    prune_roots: Option<&[&str]>,
    require_all_verified: bool,
) {
    let root = repo_root();
    let modules = loader::load(
        &root.join(rel_path),
        &[root.join("lib/std"), root.join("lib")],
    )
    .map_err(|e| e.msg)
    .expect("load modules");
    let e = elab_for_export(&modules);
    let bridged = translate_psi(&e);
    let root_strings: Vec<String> = prune_roots
        .unwrap_or(&[])
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let to_check = select_decls(bridged, &root_strings, false)
        .unwrap_or_else(|err| panic!("{rel_path}: {err}"));

    // Round-trip through `.k0` wire format (with structural hash-consing).
    let wire_text = encode(&to_check);
    if let Some(dir) = std::env::var_os("HEATHER_K0_OUT") {
        let dir = PathBuf::from(dir);
        std::fs::create_dir_all(&dir).expect("create HEATHER_K0_OUT");
        std::fs::write(dir.join(format!("{out_stem}.k0")), &wire_text).expect("write .k0");
    }
    let decoded = decode(&wire_text).expect("wire decode");
    assert_eq!(decoded.len(), to_check.len());

    let report = check_env(
        &decoded,
        CheckConfig {
            fuel_per_decl,
            allow_axioms: false,
            max_level: None,
        },
    );

    let rejected: Vec<_> = report
        .statuses
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match s {
            DeclStatus::Rejected(err) => Some((i, &decoded[i].name, err)),
            _ => None,
        })
        .collect();
    let skipped_fuel: Vec<_> = report
        .statuses
        .iter()
        .enumerate()
        .filter_map(|(i, s)| matches!(s, DeclStatus::SkippedFuel).then_some((i, &decoded[i].name)))
        .collect();

    eprintln!(
        "K0 sweep {out_stem} ({rel_path}): {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
        decoded.len(),
        report.verified_count(),
        skipped_fuel.len(),
        report.skipped_dep_count(),
        report.rejected_count(),
        wire_text.len(),
    );
    if !skipped_fuel.is_empty() {
        eprintln!(
            "  skipped-fuel (first 10): {:?}",
            &skipped_fuel[..skipped_fuel.len().min(10)]
        );
    }
    assert!(
        rejected.is_empty(),
        "{rel_path}: K0 rejected {} declarations (first 5): {:?}",
        rejected.len(),
        &rejected[..rejected.len().min(5)]
    );
    if require_all_verified {
        assert_eq!(
            report.verified_count(),
            decoded.len(),
            "{rel_path}: unexpected non-verified decls ({} fuel, {} dep)",
            report.skipped_fuel_count(),
            report.skipped_dep_count(),
        );
    }
    if let Some(root_names) = prune_roots {
        for name in root_names {
            let idx = decoded.iter().position(|d| d.name == *name).unwrap();
            assert_eq!(
                report.statuses[idx],
                DeclStatus::Verified,
                "root theorem {name} was not verified by K0"
            );
        }
    }
}

#[test]
fn k0_checks_std_list_closure() {
    sweep_file("lib/std/data/list.hthr", "std_list", 5_000_000, None, true);
}

#[test]
fn k0_checks_kernel_model_pruned() {
    let roots = [
        "kernel_model/reduction::Tm::whnf_inst",
        "kernel_model/reduction::Tm::whnf_inst_settled",
        "kernel_model/runs::Tm::fold_affine",
        "kernel_model/runs::Tm::fold_affine_peeled",
        "kernel_model/runs::Tm::fold_sync",
    ];
    sweep_file(
        "lib/kernel_model/runs.hthr",
        "kernel_model",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_itree_w_types_pruned() {
    // Exercises tier-2 W-types (`Sup`, `ElimW`) via the ITree monad laws.
    let roots = [
        "itree::ITree::bind_ret_r",
        "itree::ITree::bind_assoc",
        "itree::ITree::map_id",
    ];
    sweep_file(
        "lib/std/itree/itree.hthr",
        "std_itree",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_world_squash_pruned() {
    // Exercises `Squash`, `MkSquash`, `ElimSquash`, and `UnsquashEmpty`.
    let roots = ["world::Squash::exit", "world::Trunc::exit_dec"];
    sweep_file(
        "lib/std/core/world.hthr",
        "std_world",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_semiring_pruned() {
    // Exercises relation-indexed algebraic structures (`Semiring`, `Ring`, `Int` casts).
    let roots = [
        "semiring::Semiring::mul_sum_l",
        "semiring::Ring::neg_mul_neg",
        "semiring::Ring::int_cast_mul",
    ];
    sweep_file(
        "lib/std/algebra/semiring.hthr",
        "std_semiring",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_utf8_pruned() {
    // Exercises bitvector-heavy certified UTF-8 codec including `2^11 = 2048`
    // (`encode_2_of`, regression test for iterative `Nat` conversion).
    // Note: full `utf8::toString_ofString` transitively hits `0x110000`
    // (`decode_char_encode_width`), which soundly skips via fuel-skipping
    // with 0 rejections in both Rust `k0_check` and Lean `k0_lean`.
    let roots = [
        "utf8::decode_step",
        "utf8::encode_2_of",
    ];
    sweep_file(
        "lib/std/text/utf8.hthr",
        "std_utf8",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_x86_64_asm_runs_pruned() {
    // Exercises Heather's verified x86_64 machine & fetched-code assembly semantics
    // (`Site::runs_block`, `Site::runs_jump`, `Site::runs_branch`).
    let roots = [
        "x86_64_asm_runs::Site::runs_block",
        "x86_64_asm_runs::Site::runs_jump",
        "x86_64_asm_runs::Site::runs_branch",
    ];
    sweep_file(
        "lib/std/arch/x86_64/x86_64_asm_runs.hthr",
        "std_x86_64_asm_runs",
        5_000_000,
        Some(&roots),
        true,
    );
}
