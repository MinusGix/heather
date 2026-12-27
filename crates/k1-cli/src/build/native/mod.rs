//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C header is the one output that no proof is about.
pub(crate) mod program;
mod routines;
mod with_memory;
mod types;
mod questions;
mod compile;
mod c_header;

use super::{*, report::Report};
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Client, Elaborated, Hash, Number, digest};
use heather_syntax_v2::{Ast, DeclId, Item, parse_file};
use heather_trace as trace;
use routines::{Choice, Stuck};
use std::{cell::{Cell, RefCell}, collections::BTreeSet};

pub(crate) use types::{Argument, Call, Compiled, Param, Proofs, Type, Wishes};
pub(crate) use compile::make;
pub(super) use compile::{build, report, short};
pub(super) use c_header::bad_name;
use types::*;
use questions::*;
use compile::*;
use c_header::*;

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
pub(super) const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and that the proof is checked in. No
/// file of a project has a space in its name.
const QUESTIONS: &str = "the questions";

/// The modules that a proof is written with, and then those for an object file.
const LIBRARY: [&[&str]; 4] = [&["native", "native"], &["native", "forms"], &["native", "copies"], &["native", "machine", "names"]];
const OBJECT: [&[&str]; 7] = [&["native", "guard"], &["native", "object", "outcome"], &["native", "object", "placed"], &["native", "object", "exported"], &["native", "object", "guarded"], &["native", "executable", "runs"], &["native", "executable", "outcome"]];

/// What tells what the optimizer did, and which facts would have helped it.
const REPORT: &[&str] = &["native", "optimize", "report"];
