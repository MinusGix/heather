//! `heather watch` checks a project, and again whenever a file changes.
use super::project::{self, FILE, NO_PROJECT};
use std::{collections::BTreeMap, env, fs, io::{self, IsTerminal, Write}, path::{Path, PathBuf}, process::Command, thread, time::{Duration, SystemTime}};

type Files = BTreeMap<PathBuf, (SystemTime, u64)>;

/// Asking for the times of a few hundred files is cheap, and works the same
/// on every system and with every editor.
fn look(path: &Path, files: &mut Files) {
    let Ok(entries) = fs::read_dir(path) else { return };
    for entry in entries.flatten() {
        let (path, Ok(meta)) = (entry.path(), entry.metadata()) else { continue };
        if meta.is_dir() { look(&path, files) }
        else if path.extension().is_some_and(|x| x == "hthr") || path.ends_with(FILE) {
            files.insert(path, (meta.modified().unwrap_or(SystemTime::UNIX_EPOCH), meta.len()));
        }
    }
}

pub fn run(options: &[&str], root: Option<&str>) -> Result<(), String> {
    let (folder, shown) = match root {
        Some(root) => (PathBuf::from(root), root.to_owned()),
        // A mistake in `heather.toml` is one of the things to wait for.
        None => (project::folder(&project::here()?).ok_or(NO_PROJECT)?, "this project".to_owned()),
    };
    let look = || {
        let mut files = Files::new();
        look(&if root.is_some() { folder.clone() } else { folder.join("src") }, &mut files);
        if let Ok(meta) = fs::metadata(folder.join(FILE)) {
            files.insert(FILE.into(), (meta.modified().unwrap_or(SystemTime::UNIX_EPOCH), meta.len()));
        }
        files
    };
    let program = env::current_exe().map_err(|e| format!("cannot tell where heather is: {e}"))?;
    loop {
        let before = look();
        if io::stdout().is_terminal() { print!("\x1b[2J\x1b[H"); let _ = io::stdout().flush(); }
        // A process of its own, so that nothing it runs into ends the watch.
        Command::new(&program).arg("check").args(options).status().map_err(|e| format!("{}: {e}", program.display()))?;
        println!("\nWatching {shown}. Save a file to check again, or press Ctrl-C to stop.");
        while look() == before { thread::sleep(Duration::from_millis(200)) }
    }
}
