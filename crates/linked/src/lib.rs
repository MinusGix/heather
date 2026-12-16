//! Certified Heather programs called from Rust on x86-64 Linux.
//!
//! The crate links the assembly in `generated/` directly. Building it
//! needs no Heather compiler. `scripts/linked` checks each certificate
//! and generates both the assembly and Rust declarations. The CLI tests
//! `native_linked` and `linked_exports` compare the checked-in files with
//! the compiler and wrapper generator.
//!
//! # What a linked call promises
//!
//! For a `runtime fn`, the certificate's `_returns` theorem proves the
//! source result for a machine call. Its `_sysv_entry` theorem connects
//! that call to a label in the emitted bytes. Several labels may share
//! one program. For example, the scanner and its automaton share code
//! and each entry has its own argument and stack contract.
//!
//! For an `owned fn`, `_end_to_end` relates the reflected program to the
//! private machine entry. `_sysv_entry` covers the public adapter, including
//! argument normalization, stack layout and result delivery. The linked
//! exports also have `_pres_total` for well-coded inputs and a separate
//! `_source_sysv_entry` relating the answer and permitted writes to a call
//! of the Heather source function under its declared encoders.
//!
//! The wrappers pass slices as addresses and lengths. A shared borrow
//! supplies readable memory. A mutable borrow also supplies exclusive
//! access to the bytes the program may change. The call preserves the
//! callee-saved registers and the caller's memory outside the result and
//! writable spans. The assembly headers record the required stack space.
//!
//! The platform must supply that room and implement the stated System V
//! convention. The assembler, linker, Rust declarations and availability
//! of the lent memory are outside the machine proof. Tests exercise these
//! boundaries against independent implementations and protected pages.
//!
//! # Linked implementations
//!
//! [`sha256`] and [`sha512`] expose individual round functions.
//! [`sha256::block`] compresses a whole block and [`sha256::stream`]
//! handles incremental input including final padding.
//!
//! [`scanner`] exposes the scanner and token decoding used by the CLI's
//! optional `HEATHER_LEXER=linked` path. [`spans`] exercises byte reads,
//! writes and copies over caller-owned slices.
//!
//! [`owned`] contains the generated wrappers for `OWNED.tsv`. Clients
//! include [`union_find`], [`snapshot`], [`cc`] and [`cutsat`]. Source
//! agreement and the validity of a solver witness are separate claims.

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod scanner;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod spans;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod sha256;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod sha512;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod union_find;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod snapshot;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod cutsat;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod cc;

// The two generated modules contain the assembly, raw declarations and
// wrappers. Only their public Rust interfaces are used elsewhere.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[allow(unsafe_code)]
#[path = "../generated/exports.rs"]
mod exports;

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[allow(unsafe_code)]
#[path = "../generated/owned.rs"]
pub mod owned;

// The values the Rust here reads the linked code's answers with, each the
// `def` the code itself uses, written by `scripts/linked` from
// `generated/CONSTANTS.tsv` and held to the modules by
// `crates/cli/tests/linked_exports.rs`: none is a hand's.
#[path = "../generated/constants.rs"]
pub mod constants;
