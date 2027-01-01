use super::build::Stage;
use heather_k1_modules::folder;
use std::{fs, io, path::Path};

// Use the real sweep on a private copy for dry runs. The pruner reads
// segment headers but only needs the names of sidecars.
pub fn run(cache: &str, dry: bool) -> Result<(), String> {
    let temp = std::env::temp_dir().join("gc");
    let scratch = if dry {
        Some(Stage::new(
            temp.to_str().ok_or("expected UTF-8 temporary directory")?,
        )?)
    } else {
        None
    };
    let root = Path::new(cache);
    let target = scratch.as_ref().map_or(root, |s| s.dir.as_path());
    let sweep = || -> io::Result<_> {
        let dir = folder(root).join("segments");
        for p in dir.ancestors().filter(|p| !p.as_os_str().is_empty()) {
            if !fs::symlink_metadata(p)?.is_dir() {
                return Err(io::Error::other("expected cache directory"));
            }
        }
        if dry {
            fs::create_dir_all(folder(target).join("segments"))?;
        }
        let mut sizes = Vec::new();
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if kind.is_symlink() {
                return Err(io::Error::other("cache symlink"));
            }
            if !kind.is_file() {
                continue;
            }
            let path = folder(target).join("segments").join(entry.file_name());
            match path.extension().and_then(|s| s.to_str()) {
                Some("k1r" | "k1p") => {
                    if dry {
                        fs::File::create_new(&path)?;
                    }
                    sizes.push((path, entry.metadata()?.len()));
                }
                Some("k1s" | "idx") if dry => {
                    fs::copy(entry.path(), path)?;
                }
                _ => {}
            }
        }
        let files = heather_k1_modules::prune_registry_sidecars(target)?;
        let mut bytes = 0;
        for (path, size) in sizes {
            if !path.try_exists()? {
                bytes += size
            }
        }
        Ok((files, bytes))
    };
    let (files, bytes) = sweep().map_err(|e| format!("{cache}: {e}"))?;
    let action = if dry { "would reclaim" } else { "reclaimed" };
    println!("{action} {files} files, {bytes} bytes");
    Ok(())
}
