//! What `check` and `goals` are asked to work on: one target grammar
//! (docs/infrastructure/cli-design.md §4.2), read at the front door and
//! written out as the files and `--only` names the commands have always
//! taken, so nothing below the front door, the daemon included, learns a
//! new spelling.
//!
//! | target | becomes |
//! |---|---|
//! | `lib/std/data/list.hthr`, `lib/std/data` | itself |
//! | `list` | the file `import list;` would load |
//! | `list::List::len_append` | that file, and `--only list::List::len_append` |
//! | `lib/std/data/list.hthr:103` | that file, and `--only` the declaration around line 103 |
//! | `@failed` | the files the last recorded `check` refused (`runs::failed`) |
//! | `@changed` | the `.hthr` files that differ from git's `HEAD`, untracked ones included |
//!
//! A word that names an existing file or directory is always that path. A
//! declaration target is `--only`, with its rules unchanged
//! (docs/infrastructure/check-only-design.md): declarations of one module,
//! over the cache.

use std::path::{Path, PathBuf};

use crate::args::CliError;
use crate::loader;

/// One target, read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    /// Paths, written as the commands take them.
    Paths(Vec<String>),
    /// A declaration: its module's file and the `--only` name.
    Decl { file: String, name: String },
}

fn refuse(message: String, helps: Vec<String>) -> CliError {
    let mut err = CliError::new("cli/unknown-target", message);
    err.helps = helps;
    err.notes.push(
        "a target is a file, a directory, a module (`list`), a declaration (`list::List::len_append`), \
         `file.hthr:<line>`, `@failed` or `@changed`"
            .into(),
    );
    err
}

fn is_name(word: &str) -> bool {
    !word.is_empty() && word.chars().all(|c| c.is_alphanumeric() || c == '_') && !word.starts_with(|c: char| c.is_ascii_digit())
}

/// Reads one target word in `cwd` over `search`. `None`: the word is left
/// as it is (a path, or something the command reports itself, such as `-`).
pub fn resolve(word: &str, cwd: &Path, search: &[PathBuf]) -> Result<Option<Target>, CliError> {
    let at = |w: &str| if Path::new(w).is_absolute() { PathBuf::from(w) } else { cwd.join(w) };
    if word == "-" || at(word).exists() {
        return Ok(None);
    }
    match word {
        "@failed" => {
            let failed = crate::runs::failed(cwd).map_err(|why| {
                let mut err = CliError::new("cli/nothing-failed", why);
                err.notes.push("`heather show runs` lists the recorded runs".into());
                err
            })?;
            return Ok(Some(Target::Paths(failed.targets)));
        }
        "@changed" => return changed(cwd).map(|files| Some(Target::Paths(files))),
        _ => {}
    }
    if let Some((file, line)) = word.rsplit_once(':')
        && file.ends_with(".hthr")
        && let Ok(line) = line.parse::<usize>()
    {
        if !at(file).is_file() {
            return Err(refuse(format!("no file `{file}`"), Vec::new()));
        }
        let src = std::fs::read_to_string(at(file)).map_err(|e| refuse(format!("cannot read `{file}`: {e}"), Vec::new()))?;
        let decls = declarations(&src);
        return match decls.iter().find(|d| d.lines.0 <= line && line <= d.lines.1) {
            Some(d) => Ok(Some(Target::Decl { file: file.to_string(), name: d.name.clone() })),
            None => {
                let near = decls.iter().min_by_key(|d| d.lines.0.abs_diff(line));
                Err(refuse(
                    format!("line {line} of `{file}` is not inside a declaration"),
                    near.map(|d| vec![format!("the nearest is `{}` (lines {}–{})", d.name, d.lines.0, d.lines.1)]).unwrap_or_default(),
                ))
            }
        };
    }
    if let Some((module, name)) = word.split_once("::") {
        if !is_name(module) || name.is_empty() {
            return Ok(None);
        }
        let file = match loader::find_module(module, search) {
            Ok(file) => file,
            Err(_) => {
                let mut helps = Vec::new();
                if let Some((m, _)) = declared_in(word, search) {
                    helps.push(format!("`{word}` is declared in module `{m}`: `{m}::{word}`"));
                } else if let Some(near) = crate::args::nearest(module, loader::module_names(search).iter().map(String::as_str)) {
                    helps.push(format!("did you mean the module `{near}`?"));
                }
                return Err(refuse(format!("no module `{module}` for `{word}`"), helps));
            }
        };
        let src = std::fs::read_to_string(&file).unwrap_or_default();
        let decls = declarations(&src);
        if !decls.iter().any(|d| d.name == name) {
            let mut helps = Vec::new();
            if let Some(near) = crate::args::nearest(name, decls.iter().map(|d| d.name.as_str())) {
                helps.push(format!("did you mean `{module}::{near}`?"));
            }
            return Err(refuse(format!("module `{module}` ({}) declares no `{name}`", shown(&file, cwd)), helps));
        }
        return Ok(Some(Target::Decl { file: shown(&file, cwd), name: word.to_string() }));
    }
    if is_name(word) {
        return match loader::find_module(word, search) {
            Ok(file) => Ok(Some(Target::Paths(vec![shown(&file, cwd)]))),
            Err(why) if why.contains("two search directories") => Err(refuse(why, Vec::new())),
            Err(_) => {
                let mut helps = Vec::new();
                if let Some(near) = crate::args::nearest(word, loader::module_names(search).iter().map(String::as_str)) {
                    helps.push(format!("did you mean the module `{near}`?"));
                }
                let place = if search.is_empty() {
                    "and there is no search path".to_string()
                } else {
                    format!("and no module `{word}` in {}", search.iter().map(|d| format!("`{}`", d.display())).collect::<Vec<_>>().join(", "))
                };
                Err(refuse(format!("no file or directory `{word}` here, {place}"), helps))
            }
        };
    }
    Ok(None)
}

/// A path as a person in `cwd` would write it.
fn shown(file: &Path, cwd: &Path) -> String {
    let here = cwd.canonicalize().unwrap_or_else(|_| cwd.to_path_buf());
    let abs = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
    match abs.strip_prefix(&here) {
        Ok(rel) => rel.display().to_string(),
        Err(_) => file.display().to_string(),
    }
}

/// A top-level declaration: its name and first and last lines.
struct Decl {
    name: String,
    lines: (usize, usize),
}

fn declarations(src: &str) -> Vec<Decl> {
    let Ok(file) = heather_syntax::parse_file(src) else { return Vec::new() };
    let line_of = |byte: usize| src[..byte.min(src.len())].matches('\n').count() + 1;
    file.items
        .iter()
        .filter_map(|item| match item {
            heather_syntax::ast::Item::Decl(d) => {
                let span = item.span();
                Some(Decl { name: d.name.clone(), lines: (line_of(span.start), line_of(span.end.saturating_sub(1))) })
            }
            _ => None,
        })
        .collect()
}

/// The module that declares `name` at its top level, by a scan of the
/// search path's sources (a did-you-mean, never a resolution).
fn declared_in(name: &str, search: &[PathBuf]) -> Option<(String, PathBuf)> {
    const KEYWORDS: &[&str] = &["fn ", "theorem ", "lemma ", "def ", "axiom ", "owned fn ", "runtime fn ", "meta fn "];
    for module in loader::module_names(search) {
        let Ok(file) = loader::find_module(&module, search) else { continue };
        let Ok(src) = std::fs::read_to_string(&file) else { continue };
        let hit = src.lines().any(|l| {
            KEYWORDS.iter().any(|k| {
                l.strip_prefix(k).is_some_and(|rest| {
                    rest.strip_prefix(name).is_some_and(|after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
                })
            })
        });
        if hit {
            return Some((module, file));
        }
    }
    None
}

/// `@changed`: the `.hthr` files under `cwd` that differ from `HEAD`, and
/// the untracked ones git does not ignore, as paths from `cwd`.
fn changed(cwd: &Path) -> Result<Vec<String>, CliError> {
    let git = |args: &[&str]| -> Result<String, CliError> {
        let out = std::process::Command::new("git")
            .current_dir(cwd)
            .args(args)
            .output()
            .map_err(|e| refuse(format!("`@changed` asks git, which did not run: {e}"), Vec::new()))?;
        if !out.status.success() {
            return Err(refuse(
                format!("`@changed` asks git, which said: {}", String::from_utf8_lossy(&out.stderr).trim()),
                Vec::new(),
            ));
        }
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let tracked = git(&["diff", "--name-only", "--relative", "HEAD", "--", "*.hthr"])?;
    let untracked = git(&["ls-files", "--others", "--exclude-standard", "--", "*.hthr"])?;
    let mut files: Vec<String> =
        tracked.lines().chain(untracked.lines()).filter(|f| cwd.join(f).is_file()).map(String::from).collect();
    files.sort();
    files.dedup();
    if files.is_empty() {
        return Err(refuse("`@changed`: no `.hthr` file here differs from git's `HEAD`".into(), Vec::new()));
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_is_inside_the_declaration_around_it() {
        let src = "import nat;\n\ntheorem a(): Nat::zero = Nat::zero {\n  refl\n}\n\nfn b() -> Nat { Zero }\n";
        let decls = declarations(src);
        let names: Vec<(&str, (usize, usize))> = decls.iter().map(|d| (d.name.as_str(), d.lines)).collect();
        assert_eq!(names, vec![("a", (3, 5)), ("b", (7, 7))]);
    }
}
