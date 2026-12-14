//! Horizon 2 optimizing native compiler (`bytes_level_whole`, `bytes_level_arena`,
//! and `bytes_level_replay`) strict `K0` verification test.
//!
//! Elaborates the `bytes_level_whole` + `bytes_level_arena` + `bytes_level_replay`
//! closure once via `SemanticSession`, translates Ψ→`K0` over the 10 headline
//! roots, round-trips through the `.k0` wire format, and verifies every
//! declaration strictly under `K0` (`allow_axioms = false`, `max_level = Some(3)`).
//!
//! Kept within the 300s debug single-target CPU rail under `scripts/test`; the
//! full 13-root / 6,507-declaration closure including `bytes_level_start`
//! (`lower_started_runs`, `lower_started_runs_at`, `lower_started_arena_runs`)
//! is replayed in both release Rust `k0_check` and Lean 4 `k0_lean` (`diff = 0`)
//! by `scripts/k0-bytes-level-verify`.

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
fn k0_verifies_bytes_level_compiler_and_optimizer_strictly() {
    let root = repo_root();
    let search_dirs = [root.join("lib/std"), root.join("lib")];
    let whole_path = root.join("lib/native/bytes_level/bytes_level_whole.hthr");
    let arena_path = root.join("lib/native/bytes_level/bytes_level_arena.hthr");
    let replay_path = root.join("lib/native/bytes_level/bytes_level_replay.hthr");
    let graph = loader::load_graph(
        &[whole_path.as_path(), arena_path.as_path(), replay_path.as_path()],
        &search_dirs,
    )
    .map_err(|e| e.msg)
    .expect("load bytes_level_whole + bytes_level_arena + bytes_level_replay closure");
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
        // lib/native/bytes_level/bytes_level_whole.hthr
        "bytes_level_whole::Site::linux_runs_of",
        "bytes_level_whole::Site::linux_runs_suffix",
        "bytes_level_whole::Site::linux_runs_as",
        "bytes_level_whole::Site::reached_ends",
        "bytes_level_whole::Site::tracked_runs_as",
        "bytes_level_whole::Site::tracks_runs_as",
        // lib/native/bytes_level/bytes_level_arena.hthr
        "bytes_level_arena::Spans::prophesy_arena_consistent",
        "bytes_level_arena::Loan::arena_alloc",
        // lib/native/bytes_level/bytes_level_replay.hthr
        "bytes_level_replay::replay_sound",
        "bytes_level_replay::replay_with_sound",
    ];

    let root_strings: Vec<String> = all_roots.iter().map(|s| (*s).to_string()).collect();
    let bridged = translate_psi_roots(&e, &root_strings);
    drop(e);
    drop(cache);
    let pruned = select_decls(bridged, &root_strings, false)
        .unwrap_or_else(|err| panic!("bytes_level_sweep: select_decls failed: {err}"));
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
            fuel_per_decl: 5_000_000,
            allow_axioms: false,
            max_level: Some(3),
        },
    );
    eprintln!(
        "K0 Horizon 2 bytes_level sweep: {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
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
        "bytes_level_sweep: expected 100% strict K0 verification"
    );
    for name in all_roots {
        let idx = decoded.iter().position(|d| d.name == *name).unwrap();
        assert_eq!(
            report.statuses[idx],
            DeclStatus::Verified,
            "bytes_level_sweep: root {name} not verified"
        );
    }
}
