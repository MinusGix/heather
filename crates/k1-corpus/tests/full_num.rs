#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
mod library;

const PROGRAMS: &[(&str, bool)] = &[
    ("nat_product", true),
    ("nat_root", true),
    ("int_product", true),
    ("int_remainder", true),
    ("bounded_sum", true),
    ("word_wrap", true),
    ("bounded_clamp", true),
    ("rational_sum", true),
    ("rational_midpoint", true),
    ("rational_recip_zero", true),
];

#[test]
fn full_num() { library::run("std/num/smoke.hthr", PROGRAMS, false) }

#[test]
#[ignore = "K1 evaluation benchmark"]
fn full_num_bench() { library::run("std/num/smoke.hthr", PROGRAMS, true) }
