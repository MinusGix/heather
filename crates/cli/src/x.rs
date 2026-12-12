//! `heather x <task> [args…]`: the workspace's repository tasks
//! (docs/infrastructure/cli-design.md §9), the `[x]` table of
//! `.heather/config.toml`. The scripts stay where they are; this only finds
//! and runs them, so a task is reachable without knowing where it lives.

use std::path::Path;

use crate::args::CliError;
use crate::config::{Task, Workspace};

/// The tasks a workspace declares, as `heather x` lists them.
pub fn listing(ws: &Workspace) -> String {
    let mut out = String::from("Tasks of this workspace (`heather x <task> [args...]`):\n\n");
    let width = ws.tasks.iter().map(|t| t.name.chars().count()).max().unwrap_or(0).max(8);
    for t in &ws.tasks {
        let about = t.about.as_deref().unwrap_or("");
        out.push_str(&format!("  {:<width$}  {about}{}({})\n", t.name, if about.is_empty() { "" } else { "  " }, t.run));
    }
    out.push_str(&format!("\nDeclared in {}.\nArguments after the task go to it as they are: `heather x test --help` is the task's own help.\n", ws.file.display()));
    out
}

/// The task `name`, or why there is none.
pub fn find<'w>(ws: Option<&'w Workspace>, name: &str) -> Result<&'w Task, CliError> {
    let Some(ws) = ws else {
        let mut err = CliError::new("cli/unknown-task", format!("no task `{name}`: there is no workspace here"));
        err.notes.push("`heather x` runs the tasks of the nearest `.heather/config.toml` (its `[x]` table)".into());
        return Err(err);
    };
    if let Some(t) = ws.tasks.iter().find(|t| t.name == name) {
        return Ok(t);
    }
    let mut err = CliError::new("cli/unknown-task", format!("no task `{name}` in {}", ws.file.display()));
    if let Some(near) = crate::args::nearest(name, ws.tasks.iter().map(|t| t.name.as_str())) {
        err.helps.push(format!("did you mean `heather x {near}`?"));
    }
    let names: Vec<&str> = ws.tasks.iter().map(|t| t.name.as_str()).collect();
    err.notes.push(format!("its tasks are {}", if names.is_empty() { "none".to_string() } else { names.join(", ") }));
    Err(err)
}

/// The shell line a task runs: its `run`, the first word made absolute when
/// it is a file under the workspace's root (so the task runs from any
/// directory, in the directory it was asked from), then `"$@"`.
pub fn shell_line(task: &Task, root: &Path) -> String {
    let run = task.run.trim();
    let (first, rest) = run.split_once(char::is_whitespace).unwrap_or((run, ""));
    let first = if !Path::new(first).is_absolute() && root.join(first).is_file() {
        let path = root.join(first).display().to_string();
        format!("'{}'", path.replace('\'', "'\\''"))
    } else {
        first.to_string()
    };
    let rest = rest.trim();
    if rest.is_empty() { format!("{first} \"$@\"") } else { format!("{first} {rest} \"$@\"") }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_task_runs_its_script_from_the_root_with_the_arguments_after_it() {
        let root = std::env::temp_dir().join(format!("heather-x-{}", std::process::id()));
        std::fs::create_dir_all(root.join("scripts")).unwrap();
        std::fs::write(root.join("scripts/test"), "").unwrap();
        let task = |run: &str| Task { name: "t".into(), run: run.into(), about: None };
        let at = root.join("scripts/test").display().to_string();
        assert_eq!(shell_line(&task("scripts/test"), &root), format!("'{at}' \"$@\""));
        assert_eq!(shell_line(&task("scripts/test --fast"), &root), format!("'{at}' --fast \"$@\""));
        // Not a file of the workspace: a command on the PATH.
        assert_eq!(shell_line(&task("cargo doc"), &root), "cargo doc \"$@\"");
        std::fs::remove_dir_all(&root).ok();
    }
}
