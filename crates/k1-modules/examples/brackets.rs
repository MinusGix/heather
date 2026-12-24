//! Which calls have no `()`, and which proofs and fields have one?
//!
//!     cargo run --release -p heather-k1-modules --example brackets -- --cache DIR ROOT FILE...
//!
//! Prints what `heather check` warns about as edits, tab-separated: the file, where the text begins and ends
//! that has to go, in bytes, what comes there, and the warning. `scripts/respell` makes these edits. It is
//! deleted with the pass.
use heather_k1_modules::{build_files, files};
use std::{path::{Path, PathBuf}, process::ExitCode};

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [flag, cache, root, named @ ..] = &args[..] else { return Err("expected --cache DIR ROOT FILE...".into()) };
    if flag != "--cache" { return Err("expected --cache".into()) }
    let named = named.iter().map(|f| Path::new(f).canonicalize()).collect::<Result<Vec<PathBuf>, _>>()?;
    let sources = files::discover_all(&named.iter().map(PathBuf::as_path).collect::<Vec<_>>(), &*Path::new(root).canonicalize()?)?;
    let build = build_files(Path::new(cache), &sources)?;
    for file in sources.iter().filter(|s| named.contains(&s.path)) {
        for w in build.warnings.get(&file.name).into_iter().flatten() {
            let new = if w.brackets.start == w.brackets.end { "()" } else { "" };
            println!("{}\t{}\t{}\t{new}\t{}", file.path.display(), w.brackets.start, w.brackets.end, w.message(&file.text));
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let shown = || run().inspect_err(|e| eprintln!("{e}")).is_ok();
    if heather_k1::nesting::deep(shown) { ExitCode::SUCCESS } else { ExitCode::from(2) }
}
