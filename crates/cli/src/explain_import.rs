//! Presentation layer and CLI driver for `heather explain-import`
//! (`issues/explain-why-an-import-is-needed.md`).
//!
//! Reads the forward view ([`ImportExplanation`]) of the same module-finalization
//! table that drives [`heather_elab::Lint::UnusedImport`].

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use heather_elab::{
    Elaborator, ImportEntryExplanation, ImportExplanation, ImportUseReason, canonical_module_name,
    display_key, module_leaf, surface_module_name,
};

use crate::loader;

/// Options for [`run_explain_import`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExplainImportOptions {
    /// Optional filter naming one direct import (written path, canonical path,
    /// alias, or unambiguous leaf).
    pub target_import: Option<String>,
    /// Emit machine-readable JSON instead of human prose.
    pub json: bool,
}

/// Select either all direct imports or the single direct import named by
/// `target`.
pub fn filter_entries<'a>(
    explanation: &'a ImportExplanation,
    target: Option<&str>,
) -> Result<Vec<&'a ImportEntryExplanation>, String> {
    let Some(target) = target else {
        return Ok(explanation.imports.iter().collect());
    };
    let canon = canonical_module_name(target);
    let exact: Vec<&ImportEntryExplanation> = explanation
        .imports
        .iter()
        .filter(|e| {
            e.module == canon
                || e.written == target
                || e.alias.as_deref() == Some(target)
        })
        .collect();
    if !exact.is_empty() {
        return Ok(exact);
    }
    let by_leaf: Vec<&ImportEntryExplanation> = explanation
        .imports
        .iter()
        .filter(|e| module_leaf(&e.module) == target)
        .collect();
    if !by_leaf.is_empty() {
        return Ok(by_leaf);
    }
    Err(format!(
        "module `{}` has no direct import `{target}`",
        surface_module_name(&explanation.module),
    ))
}

/// Render an [`ImportExplanation`] (optionally filtered to one direct import)
/// in human-readable form.
pub fn format_human(
    explanation: &ImportExplanation,
    target: Option<&str>,
) -> Result<String, String> {
    let entries = filter_entries(explanation, target)?;
    if entries.is_empty() {
        return Ok(format!(
            "{}: no direct imports\n",
            surface_module_name(&explanation.module),
        ));
    }
    let mut out = String::new();
    for (idx, entry) in entries.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_entry_human(&mut out, entry);
    }
    Ok(out)
}

fn format_entry_human(out: &mut String, entry: &ImportEntryExplanation) {
    let mut header = entry.written.clone();
    if let Some(alias) = &entry.alias {
        let _ = write!(header, " as {alias}");
    }
    if entry.tactic_only {
        header.push_str(" (for tactics)");
    } else if entry.reexport {
        header.push_str(" (re-export)");
    }
    if !entry.hidden_registries.is_empty() {
        let _ = write!(header, " (hiding {})", entry.hidden_registries.join(", "));
    }
    let status = if entry.required { "required" } else { "unused" };
    let _ = writeln!(out, "{header}: {status}");

    if !entry.required {
        let _ = writeln!(out, "  - no semantic contribution (safe to remove)");
        return;
    }

    let mut names: Vec<String> = Vec::new();
    let mut instances: Vec<String> = Vec::new();
    let mut designations: Vec<String> = Vec::new();
    let mut evidence: Vec<String> = Vec::new();
    let mut registered: Vec<String> = Vec::new();
    let mut features: Vec<String> = Vec::new();
    let mut reexports: Vec<String> = Vec::new();
    let mut transitives: Vec<String> = Vec::new();

    for r in &entry.reasons {
        match r {
            ImportUseReason::Name { name, written, origin, in_tactic } => {
                let mut label = if written == name {
                    format!("`{name}`")
                } else {
                    format!("`{written}` (`{name}`)")
                };
                if let Some(o) = origin {
                    let _ = write!(label, " via `{}`", surface_module_name(o));
                }
                if *in_tactic {
                    label.push_str(" [tactic]");
                }
                names.push(label);
            }
            ImportUseReason::Instance { global, class_key, in_tactic, .. } => {
                let mut line = if class_key.is_empty() {
                    format!("instance `{}`", display_key(global))
                } else {
                    format!("instance `{}` for `{}`", display_key(global), display_key(class_key))
                };
                if *in_tactic {
                    line.push_str(" [tactic]");
                }
                instances.push(line);
            }
            ImportUseReason::Designation { symbol, carrier, op, in_tactic, .. } => {
                let mut line = format!(
                    "designation `{symbol}` at `{}` (`{}`)",
                    display_key(carrier),
                    display_key(op),
                );
                if *in_tactic {
                    line.push_str(" [tactic]");
                }
                designations.push(line);
            }
            ImportUseReason::Evidence { global, relation, in_tactic, .. } => {
                let mut line = if relation.is_empty() {
                    format!("evidence `{}`", display_key(global))
                } else {
                    format!(
                        "evidence theorem `{}` for `{}`",
                        display_key(global),
                        display_key(relation),
                    )
                };
                if *in_tactic {
                    line.push_str(" [tactic]");
                }
                evidence.push(line);
            }
            ImportUseReason::Registered { global, ty_key, in_tactic, .. } => {
                let mut line = format!(
                    "registered `{}` for `{}`",
                    display_key(global),
                    display_key(ty_key),
                );
                if *in_tactic {
                    line.push_str(" [tactic]");
                }
                registered.push(line);
            }
            ImportUseReason::Feature { detail, in_tactic, .. } => {
                let mut line = detail.clone();
                if *in_tactic {
                    line.push_str(" [tactic]");
                }
                features.push(line);
            }
            ImportUseReason::Reexport { whole, listed } => {
                if *whole {
                    reexports.push(format!("re-exports all public names from `{}`", entry.written));
                } else {
                    reexports.push(format!("re-exports {{{}}}", listed.join(", ")));
                }
            }
            ImportUseReason::Transitive { target, via_reasons } => {
                let target_surf = surface_module_name(target);
                if via_reasons.is_empty() {
                    transitives.push(format!("transitively supplies `{target_surf}`"));
                } else {
                    transitives.push(format!(
                        "transitively supplies `{target_surf}` ({})",
                        via_reasons.join("; "),
                    ));
                }
            }
        }
    }

    for line in &reexports {
        let _ = writeln!(out, "  - {line}");
    }
    for line in &features {
        let _ = writeln!(out, "  - {line}");
    }
    if !names.is_empty() {
        let _ = writeln!(out, "  - names resolved: {}", names.join(", "));
    }
    if !entry.used_listed.is_empty() || !entry.unused_listed.is_empty() {
        if !entry.used_listed.is_empty() {
            let _ = writeln!(out, "  - selected names used: {}", entry.used_listed.join(", "));
        }
        if !entry.unused_listed.is_empty() {
            let _ = writeln!(out, "  - selected names unused: {}", entry.unused_listed.join(", "));
        }
    }
    for line in &instances {
        let _ = writeln!(out, "  - {line}");
    }
    for line in &designations {
        let _ = writeln!(out, "  - {line}");
    }
    for line in &evidence {
        let _ = writeln!(out, "  - {line}");
    }
    for line in &registered {
        let _ = writeln!(out, "  - {line}");
    }
    for line in &transitives {
        let _ = writeln!(out, "  - {line}");
    }
    if names.is_empty() && !entry.reexport {
        let _ = writeln!(out, "  - no name in this module resolves directly through {}", entry.written);
    }
}

/// Render an [`ImportExplanation`] (optionally filtered to one direct import)
/// as deterministic JSON.
pub fn format_json(
    explanation: &ImportExplanation,
    target: Option<&str>,
) -> Result<String, String> {
    let entries = filter_entries(explanation, target)?;
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"module\": {},", json_str(&surface_module_name(&explanation.module)));
    out.push_str("  \"imports\": [");
    if !entries.is_empty() {
        out.push('\n');
    }
    for (idx, entry) in entries.iter().enumerate() {
        out.push_str("    {\n");
        let _ = writeln!(out, "      \"module\": {},", json_str(&surface_module_name(&entry.module)));
        let _ = writeln!(out, "      \"written\": {},", json_str(&entry.written));
        match &entry.alias {
            Some(a) => {
                let _ = writeln!(out, "      \"alias\": {},", json_str(a));
            }
            None => out.push_str("      \"alias\": null,\n"),
        }
        let _ = writeln!(out, "      \"tactic_only\": {},", entry.tactic_only);
        let _ = writeln!(out, "      \"reexport\": {},", entry.reexport);
        let _ = writeln!(out, "      \"required\": {},", entry.required);
        let _ = writeln!(
            out,
            "      \"used_listed\": [{}],",
            entry.used_listed.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", "),
        );
        let _ = writeln!(
            out,
            "      \"unused_listed\": [{}],",
            entry.unused_listed.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", "),
        );
        let _ = writeln!(
            out,
            "      \"hidden_registries\": [{}],",
            entry.hidden_registries.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", "),
        );
        out.push_str("      \"reasons\": [");
        if !entry.reasons.is_empty() {
            out.push('\n');
        }
        for (ridx, r) in entry.reasons.iter().enumerate() {
            out.push_str("        ");
            format_reason_json(&mut out, r);
            if ridx + 1 < entry.reasons.len() {
                out.push(',');
            }
            out.push('\n');
        }
        if entry.reasons.is_empty() {
            out.push_str("]\n");
        } else {
            out.push_str("      ]\n");
        }
        out.push_str("    }");
        if idx + 1 < entries.len() {
            out.push(',');
        }
        out.push('\n');
    }
    if entries.is_empty() {
        out.push_str("]\n");
    } else {
        out.push_str("  ]\n");
    }
    out.push_str("}\n");
    Ok(out)
}

fn format_reason_json(out: &mut String, reason: &ImportUseReason) {
    match reason {
        ImportUseReason::Name { name, written, origin, in_tactic } => {
            let origin_json = match origin {
                Some(o) => json_str(&surface_module_name(o)),
                None => "null".to_string(),
            };
            let _ = write!(
                out,
                "{{\"kind\": \"name\", \"name\": {}, \"written\": {}, \"origin\": {origin_json}, \"in_tactic\": {in_tactic}}}",
                json_str(name),
                json_str(written),
            );
        }
        ImportUseReason::Instance { global, class_key, origin, in_tactic } => {
            let _ = write!(
                out,
                "{{\"kind\": \"instance\", \"global\": {}, \"class\": {}, \"origin\": {}, \"in_tactic\": {in_tactic}}}",
                json_str(&display_key(global)),
                json_str(&display_key(class_key)),
                json_str(&surface_module_name(origin)),
            );
        }
        ImportUseReason::Evidence { global, relation, origin, in_tactic } => {
            let _ = write!(
                out,
                "{{\"kind\": \"evidence\", \"global\": {}, \"relation\": {}, \"origin\": {}, \"in_tactic\": {in_tactic}}}",
                json_str(&display_key(global)),
                json_str(&display_key(relation)),
                json_str(&surface_module_name(origin)),
            );
        }
        ImportUseReason::Designation { symbol, carrier, op, origin, in_tactic } => {
            let _ = write!(
                out,
                "{{\"kind\": \"designation\", \"symbol\": {}, \"carrier\": {}, \"op\": {}, \"origin\": {}, \"in_tactic\": {in_tactic}}}",
                json_str(symbol),
                json_str(&display_key(carrier)),
                json_str(&display_key(op)),
                json_str(&surface_module_name(origin)),
            );
        }
        ImportUseReason::Registered { global, ty_key, origin, in_tactic } => {
            let _ = write!(
                out,
                "{{\"kind\": \"registered\", \"global\": {}, \"type\": {}, \"origin\": {}, \"in_tactic\": {in_tactic}}}",
                json_str(&display_key(global)),
                json_str(&display_key(ty_key)),
                json_str(&surface_module_name(origin)),
            );
        }
        ImportUseReason::Feature { origin, detail, in_tactic } => {
            let _ = write!(
                out,
                "{{\"kind\": \"feature\", \"origin\": {}, \"detail\": {}, \"in_tactic\": {in_tactic}}}",
                json_str(&surface_module_name(origin)),
                json_str(detail),
            );
        }
        ImportUseReason::Reexport { whole, listed } => {
            let items = listed.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", ");
            let _ = write!(
                out,
                "{{\"kind\": \"reexport\", \"whole\": {whole}, \"listed\": [{items}]}}",
            );
        }
        ImportUseReason::Transitive { target, via_reasons } => {
            let items = via_reasons.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", ");
            let _ = write!(
                out,
                "{{\"kind\": \"transitive\", \"target\": {}, \"via_reasons\": [{items}]}}",
                json_str(&surface_module_name(target)),
            );
        }
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Load `file` and its import closure from `search` (acyclic or cyclic),
/// elaborate into a fresh [`Elaborator`] (reusing `HEATHER_CACHE_DIR` demand
/// records when available), explain `file`'s direct imports, and format the
/// report.
pub fn run_explain_import(
    file: &Path,
    search: &[PathBuf],
    opts: &ExplainImportOptions,
) -> Result<String, String> {
    let cyclic = loader::load_cyclic_graph(&[file], search).map_err(|e| e.msg)?;
    let canon_target = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
    let target_idx = cyclic
        .graph
        .modules
        .iter()
        .position(|m| m.path.canonicalize().unwrap_or_else(|_| m.path.clone()) == canon_target)
        .ok_or_else(|| format!("no module loaded for `{}`", file.display()))?;
    let stdlib_dir = Path::new(loader::STDLIB_DIR).canonicalize().ok();
    let lint_profiles: Vec<heather_elab::LintProfile> = cyclic
        .graph
        .modules
        .iter()
        .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
        .collect();

    let mut elab = Elaborator::with_prelude()
        .map_err(|e| format!("the prelude failed to check: {e}"))?;

    // Fast path: when `HEATHER_CACHE_DIR` holds a clean upstream closure,
    // replay upstream declarations demand-first and elaborate `file` fresh so
    // `last_import_explanation` has exact usage data without cold checking.
    let target = &cyclic.graph.modules[target_idx];
    let mut explanation = None;
    if let Some(cache_dir) = std::env::var_os("HEATHER_CACHE_DIR").map(PathBuf::from)
        && let Some(plan) = crate::semantic::plan_cyclic_demand_replay(
            &cache_dir,
            heather_cache::module_image::ImageFreshness::Exact,
            &cyclic,
            &lint_profiles,
            &[target_idx],
            true,
            false,
        )
    {
        let (store, _) = heather_cache::Cache::open(cache_dir.clone());
        let store = std::sync::Arc::new(store);
        store.begin_run();
        elab.set_gate(store as std::sync::Arc<dyn heather_elab::gate::KernelGate>);
        elab.set_review_lints(true);
        match crate::semantic::run_cyclic_demand_replay(
            &mut elab,
            &cache_dir,
            heather_cache::module_image::ImageFreshness::Exact,
            &cyclic,
            &lint_profiles,
            &plan,
        ) {
            crate::semantic::DemandCheckOutcome::Ok { .. } => {
                explanation = Some(elab.last_import_explanation(&target.name, &target.src));
            }
            crate::semantic::DemandCheckOutcome::Err { fail_pos, error, .. }
                if fail_pos == target_idx =>
            {
                return Err(error.render_snippet(&target.src, &target.path.display().to_string()));
            }
            crate::semantic::DemandCheckOutcome::Err { .. } => {
                elab = Elaborator::with_prelude()
                    .map_err(|e| format!("the prelude failed to check: {e}"))?;
            }
        }
    }

    let explanation = match explanation {
        Some(exp) => exp,
        None => {
            for scc in &cyclic.sccs {
                if scc.len() == 1 && scc[0] == target_idx {
                    elab.set_lint_profile(lint_profiles[target_idx]);
                    explanation = Some(
                        elab.explain_module_imports(&target.name, &target.src)
                            .map_err(|e| {
                                e.render_snippet(&target.src, &target.path.display().to_string())
                            })?,
                    );
                    break;
                }
                let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                    .iter()
                    .map(|&i| {
                        let m = &cyclic.graph.modules[i];
                        (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                    })
                    .collect();
                if scc.contains(&target_idx) {
                    // Target lives inside a multi-module cyclic SCC: elaborate the
                    // SCC with target last so `last_import_explanation` holds target's
                    // finalized `ImportUsage`.
                    let mut ordered_specs = specs;
                    if let Some(pos) = scc.iter().position(|&i| i == target_idx)
                        && pos + 1 < ordered_specs.len()
                    {
                        let t = ordered_specs.remove(pos);
                        ordered_specs.push(t);
                    }
                    elab.elab_cyclic_modules_with_profiles(&ordered_specs).map_err(|(p, e)| {
                        let m_idx = scc.get(p).copied().unwrap_or(target_idx);
                        let m = &cyclic.graph.modules[m_idx];
                        e.render_snippet(&m.src, &m.path.display().to_string())
                    })?;
                    explanation = Some(elab.last_import_explanation(&target.name, &target.src));
                    break;
                } else if scc.len() == 1 {
                    let i = scc[0];
                    let dep = &cyclic.graph.modules[i];
                    elab.set_lint_profile(lint_profiles[i]);
                    elab.elab_module_source(&dep.name, &dep.src).map_err(|e| {
                        e.render_snippet(&dep.src, &dep.path.display().to_string())
                    })?;
                } else {
                    elab.elab_cyclic_modules_with_profiles(&specs).map_err(|(p, e)| {
                        let m = &cyclic.graph.modules[scc[p]];
                        e.render_snippet(&m.src, &m.path.display().to_string())
                    })?;
                }
            }
            explanation.ok_or_else(|| format!("no module elaborated for `{}`", file.display()))?
        }
    };
    if opts.json {
        format_json(&explanation, opts.target_import.as_deref())
    } else {
        format_human(&explanation, opts.target_import.as_deref())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_elab::Span;

    fn sample_explanation() -> ImportExplanation {
        ImportExplanation {
            module: "calc_parser".into(),
            imports: vec![
                ImportEntryExplanation {
                    module: "omega".into(),
                    written: "omega".into(),
                    alias: None,
                    tactic_only: false,
                    reexport: false,
                    required: true,
                    span: Span { start: 0, end: 13 },
                    used_listed: Vec::new(),
                    unused_listed: Vec::new(),
                    hidden_registries: Vec::new(),
                    reasons: vec![ImportUseReason::Feature {
                        origin: "omega".into(),
                        detail: "mutual `decreases` group {checked_expr, checked_factor, checked_atom}: flattened-measure obligations are stated over `omega`".into(),
                        in_tactic: false,
                    }],
                },
                ImportEntryExplanation {
                    module: "unused_mod".into(),
                    written: "unused_mod".into(),
                    alias: None,
                    tactic_only: false,
                    reexport: false,
                    required: false,
                    span: Span { start: 14, end: 32 },
                    used_listed: Vec::new(),
                    unused_listed: Vec::new(),
                    hidden_registries: Vec::new(),
                    reasons: Vec::new(),
                },
                ImportEntryExplanation {
                    module: "pkg/sub".into(),
                    written: "pkg::sub".into(),
                    alias: Some("s".into()),
                    tactic_only: false,
                    reexport: false,
                    required: true,
                    span: Span { start: 33, end: 56 },
                    used_listed: vec!["used_fn".into()],
                    unused_listed: vec!["dead_fn".into()],
                    hidden_registries: Vec::new(),
                    reasons: vec![
                        ImportUseReason::Name {
                            name: "used_fn".into(),
                            written: "s::used_fn".into(),
                            origin: None,
                            in_tactic: false,
                        },
                        ImportUseReason::Transitive {
                            target: "pkg/leaf".into(),
                            via_reasons: vec!["instance `pkg::leaf::Nat::Show` for `pkg::leaf::Show`".into()],
                        },
                    ],
                },
            ],
        }
    }

    #[test]
    fn format_human_and_json_report_hidden_registries() {
        let exp = ImportExplanation {
            module: "client".into(),
            imports: vec![ImportEntryExplanation {
                module: "m1".into(),
                written: "m1".into(),
                alias: None,
                tactic_only: false,
                reexport: false,
                required: true,
                span: Span { start: 0, end: 36 },
                used_listed: Vec::new(),
                unused_listed: Vec::new(),
                hidden_registries: vec!["instances::Show".into(), "evidence".into()],
                reasons: vec![ImportUseReason::Feature {
                    origin: "m1".into(),
                    detail: "hides ambient instances::Show, evidence".into(),
                    in_tactic: false,
                }],
            }],
        };
        let human = format_human(&exp, None).expect("human");
        assert!(
            human.contains("m1 (hiding instances::Show, evidence): required"),
            "{human}"
        );
        assert!(
            human.contains("hides ambient instances::Show, evidence"),
            "{human}"
        );
        let json = format_json(&exp, None).expect("json");
        assert!(
            json.contains("\"hidden_registries\": [\"instances::Show\", \"evidence\"]"),
            "{json}"
        );
    }

    #[test]
    fn format_human_reports_required_feature_and_unused_imports() {
        let exp = sample_explanation();
        let omega_only = format_human(&exp, Some("omega")).expect("omega filter");
        assert!(omega_only.contains("omega: required"), "{omega_only}");
        assert!(omega_only.contains("flattened-measure obligations"), "{omega_only}");
        assert!(omega_only.contains("no name in this module resolves directly through omega"), "{omega_only}");
        assert!(!omega_only.contains("unused_mod"), "{omega_only}");

        let all = format_human(&exp, None).expect("all imports");
        assert!(all.contains("unused_mod: unused"), "{all}");
        assert!(all.contains("safe to remove"), "{all}");
        assert!(all.contains("pkg::sub as s: required"), "{all}");
        assert!(all.contains("selected names used: used_fn"), "{all}");
        assert!(all.contains("selected names unused: dead_fn"), "{all}");
        assert!(all.contains("transitively supplies `pkg::leaf`"), "{all}");
    }

    #[test]
    fn format_json_produces_valid_structured_output() {
        let exp = sample_explanation();
        let json = format_json(&exp, None).expect("json");
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        assert_eq!(parsed["module"], "calc_parser");
        let imports = parsed["imports"].as_array().expect("imports array");
        assert_eq!(imports.len(), 3);
        assert_eq!(imports[0]["module"], "omega");
        assert_eq!(imports[0]["required"], true);
        assert_eq!(imports[0]["reasons"][0]["kind"], "feature");
        assert_eq!(imports[1]["module"], "unused_mod");
        assert_eq!(imports[1]["required"], false);
        assert_eq!(imports[2]["alias"], "s");
        assert_eq!(imports[2]["used_listed"][0], "used_fn");
        assert_eq!(imports[2]["unused_listed"][0], "dead_fn");
    }

    #[test]
    fn filter_matches_alias_canonical_path_and_refuses_unknown() {
        let exp = sample_explanation();
        assert_eq!(filter_entries(&exp, Some("s")).unwrap().len(), 1);
        assert_eq!(filter_entries(&exp, Some("pkg::sub")).unwrap().len(), 1);
        assert_eq!(filter_entries(&exp, Some("pkg/sub")).unwrap().len(), 1);
        assert_eq!(filter_entries(&exp, Some("sub")).unwrap().len(), 1);
        let err = filter_entries(&exp, Some("nonexistent")).unwrap_err();
        assert!(err.contains("no direct import `nonexistent`"), "{err}");
    }

    #[test]
    fn run_explain_import_works_end_to_end_on_temp_modules() {
        let dir = std::env::temp_dir().join(format!(
            "heather_explain_import_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("used_m.hthr"), "fn forty_two() -> Nat { 42 }\n").unwrap();
        std::fs::write(dir.join("dead_m.hthr"), "fn nope() -> Nat { 0 }\n").unwrap();
        let root = dir.join("client.hthr");
        std::fs::write(
            &root,
            "import used_m;\nimport dead_m;\nfn main_val() -> Nat { forty_two() }\n",
        )
        .unwrap();

        let text = run_explain_import(
            &root,
            std::slice::from_ref(&dir),
            &ExplainImportOptions { target_import: None, json: false },
        )
        .expect("explain-import text");
        assert!(text.contains("used_m: required"), "{text}");
        assert!(text.contains("dead_m: unused"), "{text}");

        let json = run_explain_import(
            &root,
            std::slice::from_ref(&dir),
            &ExplainImportOptions { target_import: Some("used_m".into()), json: true },
        )
        .expect("explain-import json");
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        assert_eq!(parsed["imports"].as_array().unwrap().len(), 1);
        assert_eq!(parsed["imports"][0]["required"], true);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
