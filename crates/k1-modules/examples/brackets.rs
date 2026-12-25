//! Which calls have no `()`, and which proofs and fields have one?
//!
//!     cargo run --release -p heather-k1-modules --example brackets -- --cache DIR ROOT FILE...
//!
//! Prints what `heather check` refuses as edits, tab-separated: the file, where the text begins and ends
//! that has to go, in bytes, what comes there, and the warning. `scripts/respell` makes these edits. It is
//! deleted with the pass.
//!
//! ROOT is `lib` or a folder that imports from it. Run this where `lib` is.
//!
//! With `--receivers` in front, the edits write `x.f(y)` for `T::f(x, y)`, where both are the same function.
//! What it finds is kept with the checked modules, so that takes a cache of its own.
use heather_elab_v2_arena::{LENIENT, RECEIVERS, Warning, Wrong};
use heather_k1_modules::{build_files, files};
use std::{path::{Path, PathBuf}, process::ExitCode};

/// The two edits that put the first argument before a dot.
fn moved(w: &Warning, text: &str) -> Option<[(usize, usize, String); 2]> {
    let brackets = match w.wrong { Wrong::Receiver => false, Wrong::ReceiverInBrackets => true, _ => return None };
    let [start, x, after, next] = [w.head.start, w.name.start, w.name.end, w.brackets.end].map(|at| at as usize);
    let open = text[start..x].strip_prefix(&text[start..w.head.end as usize])?.strip_prefix('(')?.trim();
    if !matches!(open, "" | "&mut") { return None }
    let (end, space) = if next == after {
        // It is the only argument.
        let rest = text[after..].trim_start();
        let rest = rest.strip_prefix(',').unwrap_or(rest).trim_start();
        if !rest.starts_with(')') { return None }
        (text.len() - rest.len(), "")
    } else {
        let space = text[after..next].trim_start().strip_prefix(',')?;
        if !space.trim().is_empty() { return None }
        (next, if space.contains('\n') { space } else { "" })
    };
    let name = text[start..w.head.end as usize].rsplit("::").next()?.trim();
    let (left, right) = if brackets { ("(", ")") } else { ("", "") };
    Some([(start, x, left.to_owned()), (after, end, format!("{right}.{name}({space}"))])
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let receivers = args.first().is_some_and(|x| x == "--receivers");
    if receivers { args.remove(0); }
    RECEIVERS.store(receivers, std::sync::atomic::Ordering::Relaxed);
    let [flag, cache, root, named @ ..] = &args[..] else { return Err("expected --cache DIR ROOT FILE...".into()) };
    if flag != "--cache" { return Err("expected --cache".into()) }
    let named = named.iter().map(|f| Path::new(f).canonicalize()).collect::<Result<Vec<PathBuf>, _>>()?;
    let sources = files::discover_all(&named.iter().map(PathBuf::as_path).collect::<Vec<_>>(), files::Roots::new(Path::new(root), &Ok("lib".into()))?)?;
    let build = build_files(Path::new(cache), &sources)?;
    for file in sources.iter().filter(|s| named.contains(&s.path)) {
        for w in build.warnings.get(&file.name).into_iter().flatten() {
            if receivers {
                for (start, end, new) in moved(w, &file.text).into_iter().flatten() {
                    println!("{}\t{start}\t{end}\t{}\treceivers", file.path.display(), new.replace('\n', "\\n"));
                }
                continue
            }
            let new = if w.brackets.start == w.brackets.end { "()" } else { "" };
            println!("{}\t{}\t{}\t{new}\t{}", file.path.display(), w.brackets.start, w.brackets.end, w.message(&file.text));
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    LENIENT.store(true, std::sync::atomic::Ordering::Relaxed);
    let shown = || run().inspect_err(|e| eprintln!("{e}")).is_ok();
    if heather_k1::nesting::deep(shown) { ExitCode::SUCCESS } else { ExitCode::from(2) }
}
