#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
mod library;

const PROGRAMS: &[(&str, bool)] = &[
    ("lookup_hit", true),
    ("insert_hit", true),
    ("update_hit", true),
    ("membership", false),
    ("cardinality", true),
    ("combined_card", true),
    ("agreement", true),
    ("count_matches", true),
    ("finite_search", true),
    ("finite_all", true),
    ("shared_write", true),
    ("stale_write", false),
    ("mirror_size", true),
    ("annotation", true),
    ("word_length", true),
    ("small_wrap", true),
    ("dense_read", true),
    ("cloned", true),
    ("list_reverse", true),
    ("duplicate_image", true),
    ("bit_count", true),
    ("vector_search", true),
    ("ring_read", true),
    ("slot_reuse", true),
    ("table_set", true),
    ("table_delete", false),
    ("list_prefix_zip", true),
    ("list_equal_roundtrip", true),
    ("packed_boundary", true),
    ("table_scan_hit", true),
    ("table_scan_miss", true),
    ("table_walk", true),
    ("table_physical", true),
];

#[test]
fn full_data() { library::run("std/data/smoke.hthr", PROGRAMS, false) }

#[test]
#[ignore = "K1 evaluation benchmark"]
fn full_data_bench() { library::run("std/data/smoke.hthr", PROGRAMS, true) }
