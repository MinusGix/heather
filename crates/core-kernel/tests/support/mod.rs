//! Run the strict sweeps through the CLI's proof-retaining export path.
use std::path::{Path, PathBuf};

pub fn elaborate(paths: &[&str]) -> heather_elab::Elaborator {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let roots: Vec<_> = paths.iter().map(|p| repo.join(p)).collect();
    heather_cli::export_k0::elaborate_for_export(
        &roots.iter().map(PathBuf::as_path).collect::<Vec<_>>(),
        &[repo.join("lib/std"), repo.join("lib")],
        &heather_cache::shared_store(&repo, heather_cache::DECL_CACHE),
        heather_cache::shared_store(&repo, "k0-export-images"),
    ).unwrap_or_else(|_| panic!("failed to elaborate {paths:?} for K0 export"))
}
