#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
mod library;

const PROGRAMS: &[(&str, bool)] = &[
    ("distribute", true),
    ("parity", true),
    ("non_equivalent", false),
    ("witness", true),
    ("reified_xor", true),
    ("captured_twice", true),
    ("different_captures", false),
    ("forward_chain", true),
    ("wrong_hint", false),
    ("moved_watch", true),
    ("budget_exhausted", true),
    ("validated_sat", true),
    ("units", true),
    ("learn_and_jump", true),
];

#[test]
fn full_tactic() { library::run("std/tactic/base_smoke.hthr", PROGRAMS, false) }

#[test]
#[ignore = "K1 evaluation benchmark"]
fn full_tactic_bench() { library::run("std/tactic/base_smoke.hthr", PROGRAMS, true) }
