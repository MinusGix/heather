//! The command lines the documentation shows are ones `heather` accepts
//! (docs/infrastructure/cli-design.md §7.4).
//!
//! Docs, agent notes and READMEs are full of `heather …` lines, and an
//! agent copies them. Each one is read here by the binary's own front door
//! (`heather_cli::args`), without running it: a renamed or removed flag then
//! fails this test where it is still written, instead of misleading a reader
//! later. Partial lines are fine (an inline mention of `heather check
//! --cache` names no file); what fails is an option or a command that does
//! not exist, or a value given to a switch.

use std::path::{Path, PathBuf};

use heather_cli::args::{front_door, nearest, spec};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Documents whose command lines are not today's interface: the archive,
/// and the proposal of the interface's next shape.
const NOT_TODAYS: &[&str] = &[
    "docs/archive/",
    "docs/infrastructure/cli-design.md",
    "docs/infrastructure/projects-and-packaging-design.md",
];

fn documents(root: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = ["CLAUDE.md", "AGENTS.md", "README.md", "PRINCIPLES.md", "perf/CLAUDE.md"]
        .iter()
        .map(|p| root.join(p))
        .filter(|p| p.is_file())
        .collect();
    for dir in ["docs", "crates", "examples", ".claude"] {
        walk(&root.join(dir), &mut out);
    }
    out.retain(|p| {
        let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
        !NOT_TODAYS.iter().any(|n| rel.starts_with(n)) && !rel.contains("/target/")
    });
    out.sort();
    out
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    // Nested checkouts document the CLI at their own revisions.
    if dir.ends_with(".claude/worktrees") {
        return;
    }
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|x| x == "md") {
            out.push(p);
        }
    }
}

/// Every stretch of code in a markdown file, with its line: each line of a
/// fenced block, and each inline span.
fn code(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut fenced = false;
    for (n, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            out.push((n + 1, line.to_string()));
            continue;
        }
        let mut rest = line;
        while let Some(open) = rest.find('`') {
            let ticks = rest[open..].chars().take_while(|&c| c == '`').count();
            let after = &rest[open + ticks..];
            let close = "`".repeat(ticks);
            let Some(end) = after.find(&close) else { break };
            out.push((n + 1, after[..end].to_string()));
            rest = &after[end + ticks..];
        }
    }
    out
}

/// The words after each `heather` that starts a command in `code`, up to a
/// shell operator. `None` for a line written as a synopsis (`[--cache]`,
/// `a | b`, `...`), which is notation, not a command line.
fn command_lines(code: &str) -> Vec<Vec<String>> {
    let words = shell_words(code);
    let mut out = Vec::new();
    let mut i = 0;
    while i < words.len() {
        let w = words[i].as_str();
        let is_heather = w == "heather" || w.ends_with("/heather");
        if !is_heather {
            i += 1;
            continue;
        }
        let mut line = Vec::new();
        let mut j = i + 1;
        while j < words.len() {
            let x = words[j].as_str();
            // `#` starts a shell comment (`cargo build --bin heather  # outside any ulimit`).
            if matches!(x, "|" | "||" | "&&" | ";" | ">" | ">>" | "2>" | "2>&1" | "&" | "<") || x.starts_with('>') || x.starts_with("2>") || x.starts_with('#') {
                break;
            }
            line.push(words[j].clone());
            j += 1;
        }
        let notation = line.iter().any(|x| x.contains('[') || x.contains('…') || x.contains("...") || x.contains('|') || x.contains('{') || x.contains('$') || x.contains('<') && !x.starts_with('<'));
        if !line.is_empty() && !notation {
            out.push(line);
        }
        i = j;
    }
    out
}

/// Whitespace-separated words, with `'…'` and `"…"` quoting.
fn shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    let mut any = false;
    for c in s.chars() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), c) => cur.push(c),
            (None, '\'' | '"') => {
                quote = Some(c);
                any = true;
            }
            (None, c) if c.is_whitespace() => {
                if !cur.is_empty() || any {
                    out.push(std::mem::take(&mut cur));
                    any = false;
                }
            }
            (None, c) => cur.push(c),
        }
    }
    if !cur.is_empty() || any {
        out.push(cur);
    }
    out
}

/// Refusals that say the line names something that does not exist. A
/// missing value or argument is a partial line, which prose writes often.
const WRONG: &[&str] = &["cli/unknown-flag", "cli/unexpected-value", "cli/unknown-command"];

#[test]
fn documented_command_lines_parse() {
    let root = repo_root();
    // Old names stay accepted (`compile-x86`), so a doc that still uses one is held to it too.
    let commands: Vec<&str> =
        spec::COMMANDS.iter().map(|c| c.name).chain(spec::RENAMED.iter().map(|(old, _)| *old)).chain(["help"]).collect();
    let mut failures = Vec::new();
    let mut read = 0usize;
    for doc in documents(&root) {
        let text = std::fs::read_to_string(&doc).unwrap();
        let rel = doc.strip_prefix(&root).unwrap().display().to_string();
        for (line_no, span) in code(&text) {
            for line in command_lines(&span) {
                let first = line[0].as_str();
                // A word after `heather` that is no command and near none is
                // prose about something else (`heather search`, still a plan).
                let is_flag = first.starts_with('-');
                if !is_flag && !commands.contains(&first) && nearest(first, commands.iter().copied()).is_none() {
                    continue;
                }
                read += 1;
                if let Err(e) = front_door(&line)
                    && WRONG.contains(&e.code)
                {
                    failures.push(format!("{rel}:{line_no}: `heather {}`\n    error[{}]: {}{}", line.join(" "), e.code, e.message,
                        e.helps.first().map(|h| format!("\n    help: {h}")).unwrap_or_default()));
                }
            }
        }
    }
    assert!(read > 50, "found only {read} command lines in the docs: is the scan broken?");
    assert!(failures.is_empty(), "{} documented command line(s) the CLI refuses:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn the_scan_reads_what_it_should() {
    assert_eq!(command_lines("target/release/heather check --cache f.hthr | head"), vec![vec!["check", "--cache", "f.hthr"]]);
    assert_eq!(command_lines("heather check [-L <dir>]... <file>"), Vec::<Vec<String>>::new());
    assert_eq!(command_lines("heather eval f.hthr 'Cons(1, Nil).len()'"), vec![vec!["eval", "f.hthr", "Cons(1, Nil).len()"]]);
    assert_eq!(code("a `heather fmt x` b\n```\nheather sat f.cnf\n```"), vec![(1, "heather fmt x".to_string()), (3, "heather sat f.cnf".to_string())]);
}

fn heather(args: &[&str]) -> (Option<i32>, String, String) {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(repo_root())
        .args(args)
        .env_remove("HEATHER_LIMITS")
        .output()
        .expect("run heather");
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// The front door, through the binary: a refusal is one coded diagnostic on
/// stderr with exit 2, plain when redirected.
#[test]
fn a_mistyped_option_is_refused_with_a_suggestion() {
    let (code, stdout, stderr) = heather(&["check", "--acept-stale-images", "lib/std/data/list.hthr"]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(stderr.starts_with("error[cli/unknown-flag]: unknown option `--acept-stale-images` for `heather check`\n"), "{stderr}");
    assert!(stderr.contains("= help: did you mean `--accept-stale-images`?"), "{stderr}");
    assert!(!stderr.contains('\x1b'), "redirected output is plain: {stderr:?}");
    assert!(stderr.lines().count() <= 5, "no usage dump: {stderr}");
}

#[test]
fn help_and_version_print_to_stdout() {
    let (code, stdout, _) = heather(&["check", "--help"]);
    assert_eq!(code, Some(0));
    assert!(stdout.contains("usage: heather check [options] <target>...") && stdout.contains("--accept-stale-images"), "{stdout}");
    let (code, stdout, _) = heather(&["help", "--json"]);
    assert_eq!(code, Some(0));
    assert!(stdout.starts_with("{\"schema\":\"heather-cli-spec/1\""), "{stdout}");
    let (code, stdout, _) = heather(&["--version"]);
    assert_eq!(code, Some(0));
    assert!(stdout.starts_with("heather "), "{stdout}");
    // A bare `heather` is still a usage error.
    let (code, stdout, stderr) = heather(&[]);
    assert_eq!(code, Some(2));
    assert!(stdout.is_empty() && stderr.contains("usage: heather <command>"), "{stderr}");
}

/// What used to work still does: a resource rail before the command, in
/// both spellings, reaches the command's own parser.
#[test]
fn old_spellings_reach_the_command() {
    for limits in [&["--limits", "dev"][..], &["--limits=dev"][..]] {
        let mut line = limits.to_vec();
        line.extend(["fmt", "--check", "lib/std/data/list.hthr"]);
        let (code, stdout, stderr) = heather(&line);
        assert_eq!(code, Some(0), "{line:?}: {stdout}{stderr}");
    }
    let (code, _, stderr) = heather(&["sat"]);
    assert_eq!(code, Some(2));
    assert!(stderr.contains("error[cli/missing-argument]: `heather dev sat` needs <file.cnf>"), "{stderr}");
}
