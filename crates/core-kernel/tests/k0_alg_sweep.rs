//! Constructive `K0` metatheory strict `K0` verification test
//! (`lib/c0/k0_scope.hthr`, `lib/c0/k0_domain_tok.hthr`,
//! `lib/c0/k0_domain_proj.hthr`, and `lib/c0/k0_domain_eval.hthr`).
//!
//! Kept in its own integration test binary separate from `k0_5_sweep.rs` so
//! the Token-Set `D_∞` semantic model + finitary projectors + evaluation
//! soundness + universe-level injectivities (`1,700+` declarations, strictly
//! `allow_axioms = false`, `max_level = Some(3)`) stay well inside the 300s
//! single-target CPU rail under `scripts/test`.
//!
//! The full 4,204-declaration unconditional `k0_alg::k0_alg_check_env_sound`
//! and 9,006-declaration end-to-end `k0_5_start_strict_sound` closure is
//! independently replayed in both Rust `k0_check` and Lean 4 `k0_lean` by
//! `scripts/k0-5-verify`.

use heather_cli::export_k0::{select_decls, translate_psi_roots};
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::{decode, encode};

mod support;

#[test]
fn k0_verifies_domain_model_and_scope_strictly() {
    let e = support::elaborate(&[
        "lib/c0/k0_scope.hthr",
        "lib/c0/k0_domain_eval.hthr",
    ]);

    let all_roots: &[&str] = &[
        // Prefix transport also covers bodies, beyond the closedness needed by weakening.
        "k0_scope::k0_env_well_typed",
        // Token-Set D_inf finitary projectors and evaluation soundness / level injectivities.
        "k0_domain_proj::nthNoLen_pD_finD",
        "k0_domain_eval::k0_def_eq_ty_sort_inj",
        "k0_domain_eval::k0_def_eq_ty_unit_inj",
        "k0_domain_eval::k0_def_eq_ty_wf_level_inj",
    ];

    let root_strings: Vec<String> = all_roots.iter().map(|s| (*s).to_string()).collect();
    let bridged = translate_psi_roots(&e, &root_strings);
    drop(e);
    let pruned = select_decls(bridged, &root_strings, false)
        .unwrap_or_else(|err| panic!("k0_alg_sweep: select_decls failed: {err}"));
    let pruned_len = pruned.len();
    let wire_text = encode(&pruned);
    drop(pruned);
    let wire_len = wire_text.len();
    let decoded = decode(&wire_text).expect("decode K0 wire");
    drop(wire_text);
    assert_eq!(decoded.len(), pruned_len);

    let report = check_env(
        &decoded,
        CheckConfig {
            fuel_per_decl: 20_000_000,
            allow_axioms: false,
            max_level: Some(3),
        },
    );
    eprintln!(
        "K0 metatheory domain/scope sweep: {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
        decoded.len(),
        report.verified_count(),
        report.skipped_fuel_count(),
        report.skipped_dep_count(),
        report.rejected_count(),
        wire_len,
    );
    assert_eq!(
        report.verified_count(),
        decoded.len(),
        "k0_alg_sweep: expected 100% strict K0 verification"
    );
    for name in all_roots {
        let idx = decoded.iter().position(|d| d.name == *name).unwrap();
        assert_eq!(
            report.statuses[idx],
            DeclStatus::Verified,
            "k0_alg_sweep: root {name} not verified"
        );
    }
}
