//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C99 header (`lib/native/object/header.hthr`, `lib/native/c_abi/sound.hthr`)
//! and optional Rust Edition 2024 bindings (`lib/native/object/rust.hthr`,
//! `lib/native/c_abi/rust.hthr`) are emitted and proved against Heather's ABI
//! models; real C/Rust compiler conformance remains in the trust base.
pub(crate) mod program;
pub(crate) mod runner;
mod routines;
mod with_files;
mod with_memory;
mod types;
mod questions;
mod compile;
mod resources;

use super::{*, report::Report};
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Client, Elaborated, Hash, Number, digest};
use heather_syntax_v2::{Ast, DeclId, Item, parse_file};
use heather_trace as trace;
use routines::{Choice, Stuck};
use std::{cell::{Cell, RefCell}, collections::BTreeSet};

pub(crate) use types::{Compiled, Param, Proofs, Type, Wishes};
pub(super) use compile::{build, report, short};
pub(super) use types::{bad_name, valid};
use types::*;
use questions::*;
use compile::*;

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
pub(super) const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and that the proof is checked in. No
/// file of a project has a space in its name.
const QUESTIONS: &str = "the questions";

/// The modules that a proof is written with, and then those for an object file.
const LIBRARY: [&[&str]; 4] = [&["native", "native"], &["native", "forms"], &["native", "copies"], &["native", "machine", "names"]];
const OBJECT: [&[&str]; 9] = [&["native", "guard"], &["native", "object", "format"], &["native", "object", "outcome"], &["native", "object", "placed"], &["native", "object", "exported"], &["native", "object", "guarded"], &["native", "object", "header"], &["native", "object", "rust"], &["native", "c_abi", "sound"]];

/// What tells what the optimizer did, and which facts would have helped it.
const REPORT: &[&str] = &["native", "optimize", "report"];

/// Optional modules loaded only when `--contract`, `--note`, `--archive`, `--extern`, or linear resources are present,
/// keeping default builds byte-for-byte identical.
const CONTRACT: &[&str] = &["native", "contract"];
const OBJECT_CONTRACT: &[&str] = &["native", "contract", "object"];
const NOTE: &[&str] = &["native", "elf", "note"];
const ARCHIVE: [&[&str]; 2] = [&["native", "archive", "format"], &["native", "archive", "write"]];
const COMPOSE: &[&str] = &["native", "object", "compose"];
const RESOURCE: &[&str] = &["native", "resource", "asked"];
