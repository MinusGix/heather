#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
mod library;

const PROGRAMS: &[(&str, bool)] = &[
    ("default_selected", true),
    ("shared_applications", true),
    ("reversed_edge", true),
    ("no_replay_depth", false),
    ("scan_spines", true),
    ("engine_distribute", true),
    ("diagnose_wrap", true),
    ("resolution_error", true),
    ("native_valid", true),
    ("native_forged", false),
    ("decoded", true),
    ("bad_decode", false),
    ("path_found", true),
    ("render_model", true),
    ("disabled", true),
    ("ring_commutes", true),
    ("ring_differs", false),
    ("cert_valid", true),
    ("cert_bad_weight", false),
    ("split_valid", true),
    ("split_invalid", false),
    ("solver_clash", true),
    ("eliminate_clash", true),
    ("fallback_clash", true),
    ("exhausted_search", false),
    ("unit_priority", true),
    ("residue_found", true),
    ("residue_excluded", false),
    ("merge_literals", true),
    ("engine_fits", true),
    ("overflows", false),
    ("relaxed", true),
];

#[test]
fn full_tactic_engines() { library::run("std/tactic/engines_smoke.hthr", PROGRAMS, false) }

#[test]
#[ignore = "K1 evaluation benchmark"]
fn full_tactic_engines_bench() { library::run("std/tactic/engines_smoke.hthr", PROGRAMS, true) }
