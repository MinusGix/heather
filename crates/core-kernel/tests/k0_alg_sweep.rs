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
//! The full cone of `k0_alg::k0_alg_check_env_sound` (which takes no
//! `K0AlgMeta` argument) and of the K0.5 start theorems is replayed in both
//! Rust `k0_check` and Lean 4 `k0_lean` by `scripts/k0-5-verify`; what those
//! theorems assume is in `docs/kernel/trust-claims.md`.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_cli::export_k0::{select_decls, translate_psi_roots};
use heather_cli::loader;
use heather_cli::semantic::SemanticSession;
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::{decode, encode};
use heather_elab::Elaborator;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[test]
fn k0_verifies_domain_model_and_scope_strictly() {
    let root = repo_root();
    let search_dirs = [root.join("lib/std"), root.join("lib")];
    let scope_path = root.join("lib/c0/k0_scope.hthr");
    let eval_path = root.join("lib/c0/k0_domain_eval.hthr");
    let graph = loader::load_graph(&[scope_path.as_path(), eval_path.as_path()], &search_dirs)
        .map_err(|e| e.msg)
        .expect("load k0_scope + k0_domain_eval closure");
    let modules = graph.modules;
    let raw_imports = graph.raw_imports;

    let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
    let (cache, _) = heather_cache::Cache::open(decl_cache);
    let cache = Arc::new(cache);
    let mut e = Elaborator::with_prelude_for_export().expect("prelude");
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);

    let image_dir = heather_cache::shared_store(&root, "k0-export-images");
    let mut session = SemanticSession::new(Some(image_dir));
    let stdlib_dir = root.join("lib/std").canonicalize().ok();
    let common_at = modules.iter().position(|m| m.name == heather_elab::COMMON_MODULE);
    let imports: Vec<Vec<String>> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            let mut imps: Vec<String> = raw_imports[i]
                .iter()
                .filter(|d| modules[i..].iter().all(|later| later.name != **d))
                .cloned()
                .collect();
            let common = heather_elab::COMMON_MODULE;
            if common_at.is_some_and(|c| c < i)
                && m.name != common
                && !imps.iter().any(|d| d == common)
            {
                imps.push(common.to_string());
            }
            imps
        })
        .collect();
    session.expect_load(
        modules
            .iter()
            .zip(&imports)
            .map(|(m, i)| (m.name.as_str(), i.as_slice())),
    );
    for (i, m) in modules.iter().enumerate() {
        let profile = m.lint_profile_with(stdlib_dir.as_deref());
        let outcome = session.check_with_imports(&mut e, m, profile, Some(&imports[i]));
        assert!(
            outcome.errors.is_empty(),
            "{}: {:?}",
            m.name,
            outcome.errors
        );
    }
    e.set_gate(Arc::new(heather_elab::gate::NoGate));
    let _ = cache.save();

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
    drop(cache);
    drop(session);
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
