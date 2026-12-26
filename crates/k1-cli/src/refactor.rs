//! `heather find-usages` and `heather rename` CLI commands backed by `heather-k1-refactor`.
use super::{Args, Workspace, library, project};
use heather_k1_modules::files::{self, Roots};
use heather_k1_refactor::{
    FindOptions, RefactorPlan, RenameOptions, ResolvedTarget, TargetSpec, WorkspaceSnapshot,
    byte_to_line_col, find_usages, plan_batch_rename, plan_prefix_rename, plan_rename,
};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Resolve workspace roots + cache for refactor commands.
fn open_workspace(
    args: &Args,
    hint_path: Option<&Path>,
) -> Result<(WorkspaceSnapshot, Workspace), String> {
    let cache_opt = args.get("--cache").map(Path::new);
    let (roots, proj_cache) = if let Some(root) = args.get("--root") {
        (Roots::new(Path::new(root), &library::find())?, None)
    } else if let Some(hint) = hint_path {
        let dir = if hint.is_dir() {
            hint.to_path_buf()
        } else {
            hint.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."))
                .to_path_buf()
        };
        let dir = dir.canonicalize().unwrap_or(dir);
        if let Some(proj_dir) = project::folder(&dir) {
            let proj = project::Project::find(&proj_dir)?.ok_or(project::NO_PROJECT)?;
            (proj.roots()?, Some(proj.target().join("cache")))
        } else {
            (project::alone(&dir)?, None)
        }
    } else if let Ok(proj) = project::current() {
        (proj.roots()?, Some(proj.target().join("cache")))
    } else {
        let here = project::here()?;
        (project::alone(&here)?, None)
    };

    let workspace = Workspace::new(cache_opt, proj_cache)?;
    let snap = WorkspaceSnapshot::load(roots, workspace.own.clone(), BTreeMap::new(), &[])
        .map_err(|e| e.to_string())?;
    Ok((snap, workspace))
}

fn hint_path_from_target(spec: &TargetSpec, in_filter: Option<&str>) -> Option<PathBuf> {
    match spec {
        TargetSpec::Location { path, .. } | TargetSpec::ByteOffset { path, .. } => {
            Some(path.clone())
        }
        TargetSpec::SymbolPath { .. } => in_filter
            .map(Path::new)
            .filter(|p| p.exists())
            .map(Path::to_path_buf),
    }
}

pub fn run_find_usages(args: &Args) -> Result<(), String> {
    let raw_target = match args.paths.as_slice() {
        [t] => *t,
        [] => return Err("missing target (<file:line:col> or <Symbol::path>)".into()),
        _ => return Err("expected exactly one target (<file:line:col> or <Symbol::path>)".into()),
    };
    let in_filter = args.get("--in").map(str::to_owned);
    let spec = TargetSpec::parse_cli(raw_target, in_filter.clone()).map_err(|e| e.to_string())?;
    let hint = hint_path_from_target(&spec, in_filter.as_deref());
    let (mut snap, _ws) = open_workspace(args, hint.as_deref())?;

    let opts = FindOptions {
        include_declaration: true,
        allow_errors: args.has("--allow-errors"),
    };
    let report = find_usages(&mut snap, &spec, &opts, None).map_err(|e| e.to_string())?;

    if args.has("--json") {
        let target_json = report.target.as_ref().map(|t| target_to_json(&snap, t));
        let usages_json: Vec<Value> = report
            .usages
            .iter()
            .map(|u| {
                let text = snap.file_text(&u.path).unwrap_or("");
                let (line, col) = byte_to_line_col(text, u.span.start);
                let (end_line, end_col) = byte_to_line_col(text, u.span.end);
                let snippet = text
                    .get(u.span.start as usize..u.span.end as usize)
                    .unwrap_or("");
                json!({
                    "file": files::label(&u.path),
                    "line": line,
                    "col": col,
                    "end_line": end_line,
                    "end_col": end_col,
                    "start_byte": u.span.start,
                    "end_byte": u.span.end,
                    "kind": u.kind.as_str(),
                    "text": snippet,
                })
            })
            .collect();
        let out = json!({
            "target": target_json,
            "usages": usages_json,
            "warnings": report.warnings,
        });
        println!("{}", serde_json::to_string_pretty(&out).unwrap());
        return Ok(());
    }

    for w in &report.warnings {
        eprintln!("warning: {w}");
    }
    let mut distinct_files = std::collections::BTreeSet::new();
    for u in &report.usages {
        distinct_files.insert(&u.path);
        let text = snap.file_text(&u.path).unwrap_or("");
        let (line, col) = byte_to_line_col(text, u.span.start);
        let line_text = text.lines().nth(line.saturating_sub(1)).unwrap_or("").trim();
        println!(
            "{}:{line}:{col} [{}]  {line_text}",
            files::label(&u.path),
            u.kind.as_str()
        );
    }
    println!(
        "{} {} across {} {}",
        report.usages.len(),
        if report.usages.len() == 1 { "usage" } else { "usages" },
        distinct_files.len(),
        if distinct_files.len() == 1 { "file" } else { "files" },
    );
    Ok(())
}

pub fn run_rename(args: &Args) -> Result<(), String> {
    let mode_count = usize::from(args.has("--dry-run"))
        + usize::from(args.has("--diff"))
        + usize::from(args.has("--write"));
    if mode_count > 1 {
        return Err("--dry-run, --diff, and --write are mutually exclusive".into());
    }
    let mode = if args.has("--write") {
        Mode::Write
    } else if args.has("--diff") {
        Mode::Diff
    } else {
        Mode::DryRun
    };

    let prefix_arg = args.get("--prefix");
    let batch_arg = args.get("--batch");
    if prefix_arg.is_some() && batch_arg.is_some() {
        return Err("--prefix and --batch cannot be used together".into());
    }

    let in_filter = args.get("--in").map(str::to_owned);
    let opts = RenameOptions {
        to_method: args.has("--to-method"),
        comments: args.has("--comments"),
        allow_errors: args.has("--allow-errors"),
    };

    let (snap, _ws, plan) = if let Some(prefix_spec) = prefix_arg {
        if !args.paths.is_empty() {
            return Err("`--prefix` does not take positional arguments".into());
        }
        let Some(in_f) = in_filter.as_deref() else {
            return Err("`--prefix` requires `--in <file-or-module>`".into());
        };
        let (old_p, new_p) = prefix_spec
            .split_once('=')
            .ok_or_else(|| format!("invalid `--prefix` value `{prefix_spec}` (expected `<old_>=<Ns::>`)"))?;
        let hint = Path::new(in_f).exists().then(|| PathBuf::from(in_f));
        let (mut snap, ws) = open_workspace(args, hint.as_deref())?;
        let plan = plan_prefix_rename(&mut snap, old_p, new_p, in_f, &opts)
            .map_err(|e| e.to_string())?;
        (snap, ws, plan)
    } else if let Some(batch_spec) = batch_arg {
        if !args.paths.is_empty() {
            return Err("`--batch` does not take positional arguments".into());
        }
        let specs = parse_batch_specs(batch_spec, in_filter.as_deref())?;
        let hint = specs
            .iter()
            .find_map(|(s, _)| hint_path_from_target(s, in_filter.as_deref()));
        let (mut snap, ws) = open_workspace(args, hint.as_deref())?;
        let plan = plan_batch_rename(&mut snap, &specs, &opts).map_err(|e| e.to_string())?;
        (snap, ws, plan)
    } else {
        let [raw_target, new_name] = args.paths.as_slice() else {
            return Err(
                "expected `<file:line:col | Symbol::path> <NewName | Ns::NewName>`, or `--prefix` / `--batch`"
                    .into(),
            );
        };
        let spec =
            TargetSpec::parse_cli(raw_target, in_filter.clone()).map_err(|e| e.to_string())?;
        let hint = hint_path_from_target(&spec, in_filter.as_deref());
        let (mut snap, ws) = open_workspace(args, hint.as_deref())?;
        let plan = plan_rename(&mut snap, &spec, new_name, &opts, None)
            .map_err(|e| e.to_string())?;
        (snap, ws, plan)
    };

    let diff_text = if mode == Mode::Diff {
        Some(plan.unified_diff(&snap).map_err(|e| e.to_string())?)
    } else {
        None
    };

    if mode == Mode::Write {
        plan.apply().map_err(|e| e.to_string())?;
    }

    if args.has("--json") {
        print_rename_json(&snap, &plan, mode, diff_text.as_deref());
        return Ok(());
    }

    for w in &plan.warnings {
        eprintln!("warning: {w}");
    }

    match mode {
        Mode::DryRun => {
            for (path, edits) in &plan.edits {
                let text = snap.file_text(path).unwrap_or("");
                let lbl = files::label(path);
                for e in edits {
                    let (line, col) = byte_to_line_col(text, e.span.start);
                    let old_text = text
                        .get(e.span.start as usize..e.span.end as usize)
                        .unwrap_or("");
                    println!("{lbl}:{line}:{col}: `{old_text}` -> `{}`", e.new_text);
                }
            }
            println!(
                "dry-run: {} {} across {} {} (pass --write to apply, or --diff to preview)",
                plan.summary.edits_count,
                if plan.summary.edits_count == 1 { "edit" } else { "edits" },
                plan.summary.files_modified,
                if plan.summary.files_modified == 1 { "file" } else { "files" },
            );
        }
        Mode::Diff => {
            if let Some(d) = diff_text {
                print!("{d}");
            }
        }
        Mode::Write => {
            println!(
                "applied {} {} across {} {}",
                plan.summary.edits_count,
                if plan.summary.edits_count == 1 { "edit" } else { "edits" },
                plan.summary.files_modified,
                if plan.summary.files_modified == 1 { "file" } else { "files" },
            );
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    DryRun,
    Diff,
    Write,
}

impl Mode {
    fn as_str(self) -> &'static str {
        match self {
            Self::DryRun => "dry-run",
            Self::Diff => "diff",
            Self::Write => "write",
        }
    }
}

fn parse_batch_specs(
    raw: &str,
    in_filter: Option<&str>,
) -> Result<Vec<(TargetSpec, String)>, String> {
    let entries: Vec<String> = if let Some(path) = raw.strip_prefix('@') {
        let content = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        content
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .flat_map(|l| l.split(',').map(str::trim).filter(|s| !s.is_empty()))
            .map(str::to_owned)
            .collect()
    } else {
        raw.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    };

    if entries.is_empty() {
        return Err("`--batch` contained no `old=new` entries".into());
    }

    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        let (old, new) = entry
            .split_once('=')
            .ok_or_else(|| format!("invalid `--batch` entry `{entry}` (expected `old=new`)"))?;
        let spec = TargetSpec::parse_cli(old.trim(), in_filter.map(str::to_owned))
            .map_err(|e| e.to_string())?;
        out.push((spec, new.trim().to_owned()));
    }
    Ok(out)
}

fn target_to_json(snap: &WorkspaceSnapshot, target: &ResolvedTarget) -> Value {
    match target {
        ResolvedTarget::Local { path, def_span, name, .. } => {
            let text = snap.file_text(path).unwrap_or("");
            let (line, col) = byte_to_line_col(text, def_span.start);
            json!({
                "kind": "local",
                "name": name,
                "file": files::label(path),
                "line": line,
                "col": col,
            })
        }
        ResolvedTarget::Global { path, module, qualified, kind, name_span, .. } => {
            let text = snap.file_text(path).unwrap_or("");
            let (line, col) = byte_to_line_col(text, name_span.start);
            json!({
                "kind": kind.as_str(),
                "module": module,
                "name": qualified,
                "file": files::label(path),
                "line": line,
                "col": col,
            })
        }
    }
}

fn print_rename_json(
    snap: &WorkspaceSnapshot,
    plan: &RefactorPlan,
    mode: Mode,
    diff: Option<&str>,
) {
    let mut edits_json = Vec::new();
    for (path, edits) in &plan.edits {
        let text = snap.file_text(path).unwrap_or("");
        let lbl = files::label(path);
        for e in edits {
            let (line, col) = byte_to_line_col(text, e.span.start);
            let (end_line, end_col) = byte_to_line_col(text, e.span.end);
            let old_text = text
                .get(e.span.start as usize..e.span.end as usize)
                .unwrap_or("");
            edits_json.push(json!({
                "file": lbl,
                "line": line,
                "col": col,
                "end_line": end_line,
                "end_col": end_col,
                "start_byte": e.span.start,
                "end_byte": e.span.end,
                "old_text": old_text,
                "new_text": e.new_text,
            }));
        }
    }
    let mut obj = json!({
        "applied": mode == Mode::Write,
        "mode": mode.as_str(),
        "summary": {
            "targets_renamed": plan.summary.targets_renamed,
            "files_modified": plan.summary.files_modified,
            "edits_count": plan.summary.edits_count,
            "dot_calls_rewritten": plan.summary.dot_calls_rewritten,
            "comments_updated": plan.summary.comments_updated,
        },
        "edits": edits_json,
        "warnings": plan.warnings,
    });
    if let Some(d) = diff {
        obj.as_object_mut()
            .unwrap()
            .insert("diff".into(), Value::String(d.to_owned()));
    }
    println!("{}", serde_json::to_string_pretty(&obj).unwrap());
}
