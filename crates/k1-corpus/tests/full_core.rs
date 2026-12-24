#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
mod library;

#[test]
fn full_core() { library::run("std/core/when.hthr", &[], false) }
