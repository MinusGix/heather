//! Reusable driver pieces shared by the CLI, benchmarks and future resident
//! consumers. Import discovery and semantic module replay live here so each
//! command does not grow its own subtly different module walk.
//!
//! `heather` is a binary, and the loader was a private module of it until the
//! frontend benchmark corpus needed the *same* closure the CLI computes
//! (`crates/elab/benches/frontend/fixtures/corpus.rs`). It had been carrying
//! a hand-written list of `lib/certgen/ir_v1.hthr`'s imports instead, which drifted
//! the day `lib/std/core/bool.hthr` gained `import logic;`
//! (issues/frontend-bench-ir-closure-stale.md): the closure no longer
//! satisfied its own imports, every module of it failed, and the corpus timed
//! an elaborator that was not doing the work.
//!
//! A second implementation of "which files does this root pull in" would have
//! drifted again, so the answer is that there is one implementation and the
//! bench links it. That is why this crate has a `lib` target at all; nothing
//! else here is meant to be a public API.

// `check --expectations`' reader, here so its unit tests run with the lib.
pub mod args;
// `heather cache` (`status` / `prune`).
pub mod cache_cmd;
// `.heather/config.toml` (docs/infrastructure/cli-design.md §5.1).
pub mod config;
// `heather.toml` standalone project manifest.
pub mod project;
// Toolchain library discovery and version pinning.
pub mod toolchain;
// `heather fix --diff`.
pub mod diff;
// `heather x`: the workspace's tasks.
pub mod x;
pub mod expect;
pub mod explain;
pub mod explain_import;
// Untrusted Ψ→K0 exporter and `heather export-k0` driver.
pub mod export_k0;
// The declarations of the functions `crates/linked` links, generated: here
// so the gate reads the generator the script runs.
pub mod linked;
pub mod loader;
// `heather new` and `heather init`.
pub mod new_cmd;
pub mod owned_image;
// Run records: `target/heather/runs/` (docs/infrastructure/cli-design.md §6.5).
pub mod runs;
pub mod semantic;
// The showcase manifest is here for the same reason the loader is: four
// consumers each carried their own copy of "which showcase, over which `-L`
// dirs", and a second implementation is what drifts
// (issues/showcase-harness.md).
pub mod showcase;
// `-Z` and `--trace`: names for the variables that select or trace (§5.2).
pub mod switches;
pub mod targets;
// One prefix for every process that checks the library
// (`docs/archive/library-world-design.md`).
pub mod world;
