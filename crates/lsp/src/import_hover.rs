//! Import hover (`textDocument/hover` on `import …;` / `export …;` statements)
//! backed by `heather_elab::ImportExplanation` (Wave A3).

use std::fmt::Write as _;

use heather_elab::{
    ImportEntryExplanation, ImportUseReason, display_key, surface_module_name,
};
use serde_json::{Value, json};

use crate::{Checked, range_of};

/// Render hover Markdown when `at` falls inside a direct import statement of
/// `checked`. Returns `None` outside import statements or when no clean import
/// explanation is available, letting the caller fall back to `InfoItem` hover.
pub(crate) fn hover_import(checked: &Checked, at: usize) -> Option<Value> {
    let explanation = checked.import_explanation.as_ref()?;
    let entry = explanation
        .imports
        .iter()
        .find(|entry| entry.span.start <= at && at <= entry.span.end)?;
    let markdown = render_entry_markdown(entry);
    Some(json!({
        "contents": { "kind": "markdown", "value": markdown },
        "range": range_of(&checked.text, entry.span)
    }))
}

/// Format one [`ImportEntryExplanation`] as a concise Markdown hover block,
/// mirroring `crates/cli/src/explain_import.rs`'s human format.
pub(crate) fn render_entry_markdown(entry: &ImportEntryExplanation) -> String {
    let mut header = if entry.reexport {
        format!("`export import {}`", entry.written)
    } else {
        format!("`import {}`", entry.written)
    };
    if let Some(alias) = &entry.alias {
        let _ = write!(header, " as `{alias}`");
    }
    if entry.tactic_only {
        header.push_str(" *(for tactics)*");
    }
    if !entry.hidden_registries.is_empty() {
        let hidden = entry
            .hidden_registries
            .iter()
            .map(|h| format!("`hiding {h}`"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = write!(header, " ({hidden})");
    }
    let status = if entry.required { "**required**" } else { "**unused**" };

    let mut out = format!("{header} — {status}");

    if !entry.required {
        out.push_str("\n\n- No semantic contribution — safe to remove *(quick-fix available)*.");
        return out;
    }

    let mut names: Vec<String> = Vec::new();
    let mut instances: Vec<String> = Vec::new();
    let mut designations: Vec<String> = Vec::new();
    let mut evidence: Vec<String> = Vec::new();
    let mut registered: Vec<String> = Vec::new();
    let mut features: Vec<String> = Vec::new();
    let mut reexports: Vec<String> = Vec::new();
    let mut transitives: Vec<String> = Vec::new();

    for reason in &entry.reasons {
        match reason {
            ImportUseReason::Name { name, written, origin, in_tactic } => {
                let mut label = if written == name {
                    format!("`{name}`")
                } else {
                    format!("`{written}` (`{name}`)")
                };
                if let Some(orig) = origin {
                    let _ = write!(label, " via `{}`", surface_module_name(orig));
                }
                if *in_tactic {
                    label.push_str(" `[tactic]`");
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
                    line.push_str(" `[tactic]`");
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
                    line.push_str(" `[tactic]`");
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
                    line.push_str(" `[tactic]`");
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
                    line.push_str(" `[tactic]`");
                }
                registered.push(line);
            }
            ImportUseReason::Feature { detail, in_tactic, .. } => {
                let mut line = detail.clone();
                if *in_tactic {
                    line.push_str(" `[tactic]`");
                }
                features.push(line);
            }
            ImportUseReason::Reexport { whole, listed } => {
                if *whole {
                    reexports.push(format!("re-exports all public names from `{}`", entry.written));
                } else {
                    reexports.push(format!("re-exports `{{{}}}`", listed.join(", ")));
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

    let mut bullets: Vec<String> = Vec::new();
    let feature_mentions_hidden = features.iter().any(|f| f.starts_with("hides ambient "));
    if !entry.hidden_registries.is_empty() && !feature_mentions_hidden {
        bullets.push(format!(
            "hidden ambient registries: {}",
            entry.hidden_registries.iter().map(|h| format!("`{h}`")).collect::<Vec<_>>().join(", "),
        ));
    }
    bullets.extend(reexports);
    bullets.extend(features);
    if !names.is_empty() {
        bullets.push(format!("names resolved: {}", names.join(", ")));
    }
    if !entry.used_listed.is_empty() {
        bullets.push(format!(
            "selected names used: {}",
            entry.used_listed.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
        ));
    }
    if !entry.unused_listed.is_empty() {
        bullets.push(format!(
            "selected names unused: {} *(quick-fix available)*",
            entry.unused_listed.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
        ));
    }
    bullets.extend(instances);
    bullets.extend(designations);
    bullets.extend(evidence);
    bullets.extend(registered);
    bullets.extend(transitives);

    if !bullets.is_empty() {
        out.push('\n');
        for bullet in bullets {
            let _ = write!(out, "\n- {bullet}");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use heather_elab::{ImportExplanation, Span};

    use super::*;
    use crate::completions::MemberCatalog;

    fn sample_entry(required: bool) -> ImportEntryExplanation {
        ImportEntryExplanation {
            module: "helper".into(),
            written: "helper".into(),
            alias: None,
            tactic_only: false,
            reexport: false,
            required,
            span: Span { start: 0, end: 14 },
            used_listed: Vec::new(),
            unused_listed: Vec::new(),
            hidden_registries: Vec::new(),
            reasons: Vec::new(),
        }
    }

    #[test]
    fn renders_unused_import_with_quickfix_hint() {
        let entry = sample_entry(false);
        let md = render_entry_markdown(&entry);
        assert!(md.contains("**unused**"), "{md}");
        assert!(md.contains("quick-fix"), "{md}");
    }

    #[test]
    fn renders_required_import_with_names_instances_designations_and_hidden() {
        let mut entry = sample_entry(true);
        entry.hidden_registries = vec!["instances::Monoid".into(), "designations".into()];
        entry.reasons = vec![
            ImportUseReason::Name {
                name: "Foo".into(),
                written: "Foo".into(),
                origin: None,
                in_tactic: false,
            },
            ImportUseReason::Instance {
                global: "helper::inst_eq".into(),
                class_key: "eq::Eq".into(),
                origin: "helper".into(),
                in_tactic: false,
            },
            ImportUseReason::Designation {
                symbol: "+".into(),
                carrier: "helper::Foo".into(),
                op: "helper::Foo::add".into(),
                origin: "helper".into(),
                in_tactic: false,
            },
        ];
        let md = render_entry_markdown(&entry);
        assert!(md.contains("**required**"), "{md}");
        assert!(md.contains("`hiding instances::Monoid`"), "{md}");
        assert!(md.contains("`hiding designations`"), "{md}");
        assert!(md.contains("names resolved: `Foo`"), "{md}");
        assert!(md.contains("instance `helper::inst_eq` for `eq::Eq`"), "{md}");
        assert!(md.contains("designation `+` at `helper::Foo` (`helper::Foo::add`)"), "{md}");
    }

    #[test]
    fn hover_matches_span_and_returns_none_outside() {
        let text = "import helper;\nfn f() -> Nat { 0 }\n";
        let checked = Checked {
            text: text.into(),
            info: Vec::new(),
            warnings: Vec::new(),
            import_explanation: Some(ImportExplanation {
                module: "main".into(),
                imports: vec![sample_entry(false)],
            }),
            members: MemberCatalog::default(),
        };
        let hit = hover_import(&checked, 7).expect("hover on import");
        assert!(hit["contents"]["value"].as_str().unwrap().contains("**unused**"));
        assert!(hover_import(&checked, 20).is_none());
    }
}
