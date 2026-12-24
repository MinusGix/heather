#![forbid(unsafe_code)]
//! Language Server Protocol implementation for Heather (K1).
//!
//! Run as `heather lsp`: a lightweight supervisor spawns `heather lsp --worker`
//! under a virtual-memory cap (`ulimit -v` on Linux) and a per-declaration time
//! limit, restarting the worker if a proof hits a limit and skipping the
//! offending declaration until it is edited.

pub mod actions;
pub mod complete;
pub mod hover;
pub mod nav;
pub mod protocol;
pub mod signs;
pub mod supervisor;
pub mod worker;

use heather_k1_modules::files::Roots;
use std::path::{Path, PathBuf};

/// Resolves the import roots and optional cache directory for a Heather file,
/// matching `heather check`'s project and library discovery.
pub trait Resolver: Send + Sync {
    fn resolve(&self, file: &Path) -> Result<(Roots, Option<PathBuf>), String>;
    fn library_dir(&self) -> Option<PathBuf> { None }
}
