//! Where an installed Heather keeps its library.
use std::{env, fs, path::{Path, PathBuf}};

/// Set this when the library is not where `heather` looks for it.
pub const VARIABLE: &str = "HEATHER_LIB_DIR";

/// A folder with `std` in it. It need not be the one this program uses.
pub fn is_library(dir: &Path) -> bool { dir.join("std/core.hthr").is_file() }

/// The folder with `std`, or what to do about a missing one. It belongs to the
/// program, never to the working directory: a project may have its own `lib`.
pub fn find() -> Result<PathBuf, String> {
    if let Some(dir) = env::var_os(VARIABLE).filter(|dir| !dir.is_empty()) {
        let dir = PathBuf::from(dir);
        return if is_library(&dir) { Ok(dir) } else {
            Err(format!("{VARIABLE} is {}, which has no std/core.hthr\nSet it to the folder that contains `std`.", dir.display()))
        }
    }
    let program = env::current_exe().map_err(|e| format!("cannot tell where heather is: {e}"))?;
    let bin = program.parent().unwrap_or(Path::new("/"));
    let installed = bin.parent().unwrap_or(bin).join("share/heather/lib");
    // A program built in a checkout, such as target/release/heather, uses the
    // library of that checkout.
    let checkout = bin.ancestors().map(|dir| dir.join("lib"));
    [installed.clone()].into_iter().chain(checkout).find(|dir| is_library(dir)).ok_or_else(|| format!(
        "Heather's library was not found\nIt belongs in {}, next to {}.\nIf it is somewhere else, set {VARIABLE} to the folder that contains `std`.",
        installed.display(), bin.display()))
}

/// Where the checked modules of the library are kept, for all projects of this
/// user. Deleting the folder is safe. A project keeps them itself if this
/// one can't be written to.
pub fn cache() -> Option<PathBuf> {
    let absolute = |name: &str| env::var_os(name).map(PathBuf::from).filter(|dir| dir.is_absolute());
    let dir = absolute("XDG_CACHE_HOME").or_else(|| Some(absolute("HOME")?.join(".cache")))?.join("heather");
    fs::create_dir_all(&dir).ok()?;
    let probe = dir.join(format!("probe-{}", std::process::id()));
    fs::write(&probe, "").and_then(|()| fs::remove_file(&probe)).ok()?;
    Some(dir)
}
