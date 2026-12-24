//! `heather new` and `heather init`: a small project that checks and runs.
use super::project::{self, FILE};
use heather_k1_modules::files::label;
use std::{fs, io::{self, Write}, path::Path};

const EXPORT: &str = "main::sum";
const STARTER: &str = "import std::word;
import std::tactic::bv_decide;

// What it means to add up a list. Like everything on u64, it wraps around at 2^64.
fn total(xs: List<u64>) → u64 {
    match xs {
        Nil => 0,
        Cons(x, rest) => x + total(rest),
    }
}

// A loop that does it. Try it: heather run main::sum 10,20,12
fn sum(xs: List<u64>) → u64 {
    let mut so_far = 0;
    for x in xs {
        so_far := so_far + x;
    }
    so_far
}

// Both sides compute to 42.
theorem sums_to_42: sum([10, 20, 12]) = 42 { Refl() }

// For all lists, the loop is right. What stays true from round to round is that
// `so_far` and the total of the rest make up the total of the whole list.
theorem sum_is_total(xs: List<u64>): sum(xs) = total(xs) {
    have at_the_end: sum(xs) + total(Nil) = total(xs) :=
        Loop::each_rule(sum::loop, Refl(), λ rest so_far => so_far + total(rest) = total(xs),
            λ x rest so_far before => by bv_decide, xs, 0, by bv_decide);
    by bv_decide
}
";

fn manifest(name: &str, starter: bool) -> String {
    let build = if starter { format!("[build]\nexports = [\"{EXPORT}\"]") } else { "# [build]\n# exports = [\"module::function\"]".into() };
    format!("[package]
name = \"{name}\"
heather = \"{}\"    # the version of Heather this is written for

# The functions that `heather build` compiles, so that C can call them.
{build}
", env!("CARGO_PKG_VERSION"))
}

/// The name of the folder, without what a project's name can't have.
fn name(dir: &Path) -> String {
    let folder = dir.file_name().map(|name| name.to_string_lossy()).unwrap_or_default();
    let name: String = folder.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '-' }).collect();
    let name = name.trim_matches('-');
    if name.is_empty() { "project".into() } else { name.into() }
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    fs::File::create_new(path).and_then(|mut file| file.write_all(text.as_bytes())).map_err(|e| format!("{}: {e}", label(path)))
}

pub fn new(path: &str) -> Result<(), String> {
    let dir = Path::new(path);
    match fs::read_dir(dir).map(|mut entries| entries.next().is_some()) {
        Ok(true) => return Err(format!(
            "{path} already exists and is not empty. Choose another name, or run `heather init` in that folder.")),
        Ok(false) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => fs::create_dir_all(dir).map_err(|e| format!("{path}: {e}"))?,
        Err(e) => return Err(format!("{path}: {e}")),
    }
    create(dir)?;
    println!("Created {path}. Next:\n\n  cd {path}\n  heather check\n  heather run {EXPORT} 10,20,12\n\nThe program and its proof are in src/main.hthr.");
    Ok(())
}

pub fn init() -> Result<(), String> {
    let dir = project::here()?;
    if dir.join(FILE).exists() { return Err(format!("this folder has a {FILE} already, so it is a project. Run `heather check`.")) }
    if create(&dir)? {
        println!("Made this folder a Heather project. Next:\n\n  heather check\n  heather run {EXPORT} 10,20,12\n\nThe program and its proof are in src/main.hthr.")
    } else {
        println!("Made this folder a Heather project, with the files that are in src. Next:\n\n  heather check")
    }
    Ok(())
}

/// Never touches a file that is there, except to add a line to `.gitignore`.
/// Returns whether the starter was written.
fn create(dir: &Path) -> Result<bool, String> {
    let full = dir.canonicalize().map_err(|e| format!("{}: {e}", dir.display()))?;
    // First, since a file that can't be read must stop this before it writes.
    let ignore = full.join(".gitignore");
    let ignored = match fs::read_to_string(&ignore) {
        Ok(text) => text,
        Err(e) if e.kind() == io::ErrorKind::NotFound => String::new(),
        Err(e) => return Err(format!("cannot read {}: {e}\nNothing was changed. Repair or move the file, and run `heather init` again.", label(&ignore))),
    };
    let src = full.join("src");
    fs::create_dir_all(&src).map_err(|e| format!("{}: {e}", label(&src)))?;
    let starter = super::Args::collect(&src)?.is_empty();
    if starter { write(&src.join("main.hthr"), STARTER)? }
    if !ignored.lines().any(|line| line.trim().trim_matches('/') == "target") {
        let end = if ignored.is_empty() || ignored.ends_with('\n') { "" } else { "\n" };
        fs::write(&ignore, format!("{ignored}{end}/target\n")).map_err(|e| format!("{}: {e}", label(&ignore)))?
    }
    // Last, so that a folder is a project only once it has everything.
    write(&full.join(FILE), &manifest(&name(&full), starter))?;
    Ok(starter)
}
