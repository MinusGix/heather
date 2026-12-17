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

use heather_cli::export_k0::{select_decls, translate_psi_roots};
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::{decode, encode};

mod support;

#[test]
fn k0_verifies_bytes_level_compiler_and_optimizer_strictly() {
    let e = support::elaborate(&[
        "lib/native/bytes_level/bytes_level_whole.hthr",
        "lib/native/bytes_level/bytes_level_arena.hthr",
        "lib/native/bytes_level/bytes_level_replay.hthr",
    ]);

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
