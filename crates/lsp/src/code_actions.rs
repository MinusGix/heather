//! Quick-fix code actions (`textDocument/codeAction`) built on structured
//! compiler lint fixes (`heather_elab::Warning` / `LintFix`), notably
//! `Lint::UnusedImport` (Wave A3).

use heather_elab::{Lint, LintFix, Span, Warning};
use serde_json::{Value, json};

use crate::{Checked, byte_at, range_of, warning_diagnostic};

/// Build LSP `CodeAction` objects for `textDocument/codeAction`.
///
/// Emits:
/// - one `"quickfix"` action per warning with a valid [`LintFix`] overlapping
///   the requested range (marked `isPreferred: true` for `Lint::UnusedImport`),
/// - a `"Remove all unused imports"` action when at least two non-overlapping
///   `Lint::UnusedImport` fixes exist in the document and the request either
///   overlaps an unused import or explicitly asks for source/fixAll actions.
pub(crate) fn code_actions(
    uri: &str,
    checked: &Checked,
    params: &Value,
) -> Vec<Value> {
    let Some((req_start, req_end)) = requested_byte_range(&checked.text, params) else {
        return Vec::new();
    };
    let only: Option<Vec<&str>> = params
        .pointer("/context/only")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_str).collect());
    let only = only.as_deref();

    let mut actions = Vec::new();
    let allow_quickfix = kind_allowed(only, "quickfix");
    let allow_source_fix_all = kind_allowed(only, "source.fixAll");

    let mut any_unused_in_range = false;
    for warning in &checked.warnings {
        let Some(fix) = &warning.fix else { continue };
        if !valid_fix_span(&checked.text, fix.span) {
            continue;
        }
        if !warning_overlaps(warning, fix, req_start, req_end) {
            continue;
        }
        if warning.lint == Lint::UnusedImport {
            any_unused_in_range = true;
        }
        if !allow_quickfix {
            continue;
        }
        let title = if warning.lint == Lint::UnusedImport {
            format!("Remove {}", warning.msg)
        } else {
            format!("Fix: {}", warning.msg)
        };
        let mut action = json!({
            "title": title,
            "kind": "quickfix",
            "diagnostics": [warning_diagnostic(warning, &checked.text)],
            "edit": {
                "changes": {
                    uri: [{
                        "range": range_of(&checked.text, fix.span),
                        "newText": fix.replacement
                    }]
                }
            }
        });
        if warning.lint == Lint::UnusedImport {
            action["isPreferred"] = json!(true);
        }
        actions.push(action);
    }

    // Aggregate "Remove all unused imports" action when multiple unused-import
    // fixes exist in the document.
    let explicit_source_request = only.is_some_and(|kinds| {
        kinds.iter().any(|k| *k == "source" || k.starts_with("source."))
    });
    if (any_unused_in_range || explicit_source_request) && (allow_quickfix || allow_source_fix_all) {
        let unused_pairs: Vec<(&Warning, &LintFix)> = checked
            .warnings
            .iter()
            .filter(|w| w.lint == Lint::UnusedImport)
            .filter_map(|w| {
                let fix = w.fix.as_ref()?;
                valid_fix_span(&checked.text, fix.span).then_some((w, fix))
            })
            .collect();
        let selected = select_non_overlapping(&unused_pairs);
        if selected.len() >= 2 {
            let kind = if allow_quickfix { "quickfix" } else { "source.fixAll" };
            let edits: Vec<Value> = selected
                .iter()
                .map(|(_, fix)| {
                    json!({
                        "range": range_of(&checked.text, fix.span),
                        "newText": fix.replacement
                    })
                })
                .collect();
            let diagnostics: Vec<Value> = selected
                .iter()
                .map(|(warning, _)| warning_diagnostic(warning, &checked.text))
                .collect();
            actions.push(json!({
                "title": "Remove all unused imports",
                "kind": kind,
                "isPreferred": false,
                "diagnostics": diagnostics,
                "edit": {
                    "changes": {
                        uri: edits
                    }
                }
            }));
        }
    }

    actions
}

fn requested_byte_range(source: &str, params: &Value) -> Option<(usize, usize)> {
    let start_line = params.pointer("/range/start/line").and_then(Value::as_u64)?;
    let start_char = params.pointer("/range/start/character").and_then(Value::as_u64)?;
    let end_line = params.pointer("/range/end/line").and_then(Value::as_u64)?;
    let end_char = params.pointer("/range/end/character").and_then(Value::as_u64)?;
    let start = byte_at(source, start_line as usize, start_char as usize);
    let end = byte_at(source, end_line as usize, end_char as usize);
    Some((start.min(end), start.max(end)))
}

fn kind_allowed(only: Option<&[&str]>, kind: &str) -> bool {
    let Some(only) = only else { return true };
    if only.is_empty() {
        return true;
    }
    only.iter().any(|requested| {
        requested.is_empty()
            || *requested == kind
            || kind
                .strip_prefix(requested)
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

fn valid_fix_span(source: &str, span: Span) -> bool {
    span.start <= span.end
        && span.end <= source.len()
        && source.is_char_boundary(span.start)
        && source.is_char_boundary(span.end)
}

/// Whether `warning` (or its `fix`) overlaps the requested byte range
/// `[req_start, req_end]`.
///
/// `warning.span` uses closed endpoints so a cursor at either edge matches,
/// while `fix.span` uses a half-open end (`req_start < fix.span.end`) so a
/// whole-line import deletion ending with `\n` never spills onto column 0 of
/// the following line.
fn warning_overlaps(warning: &Warning, fix: &LintFix, req_start: usize, req_end: usize) -> bool {
    let diag_hit = warning.span.start <= req_end && req_start <= warning.span.end;
    let fix_hit = fix.span.start < fix.span.end
        && fix.span.start <= req_end
        && req_start < fix.span.end;
    diag_hit || fix_hit
}

/// Deduplicate identical fixes, sort by ascending start (longest span first
/// among equal starts), and keep a strictly non-overlapping sequence.
fn select_non_overlapping<'a>(
    pairs: &[(&'a Warning, &'a LintFix)],
) -> Vec<(&'a Warning, &'a LintFix)> {
    let mut edits: Vec<(&'a Warning, &'a LintFix)> = Vec::with_capacity(pairs.len());
    for &(warning, fix) in pairs {
        if !edits
            .iter()
            .any(|(_, existing)| existing.span == fix.span && existing.replacement == fix.replacement)
        {
            edits.push((warning, fix));
        }
    }
    edits.sort_by(|(_, a), (_, b)| {
        a.span
            .start
            .cmp(&b.span.start)
            .then_with(|| b.span.end.cmp(&a.span.end))
    });
    let mut selected: Vec<(&'a Warning, &'a LintFix)> = Vec::with_capacity(edits.len());
    for (warning, fix) in edits {
        if let Some((_, prev)) = selected.last()
            && fix.span.start < prev.span.end
        {
            continue;
        }
        selected.push((warning, fix));
    }
    selected
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::completions::MemberCatalog;

    fn checked_with(text: &str, warnings: Vec<Warning>) -> Checked {
        Checked {
            text: text.to_string(),
            info: Vec::new(),
            warnings,
            import_explanation: None,
            members: MemberCatalog::default(),
        }
    }

    fn apply_edits(source: &str, edits: &[Value]) -> String {
        let mut ranges: Vec<(usize, usize, &str)> = edits
            .iter()
            .map(|edit| {
                let s_line = edit["range"]["start"]["line"].as_u64().unwrap() as usize;
                let s_char = edit["range"]["start"]["character"].as_u64().unwrap() as usize;
                let e_line = edit["range"]["end"]["line"].as_u64().unwrap() as usize;
                let e_char = edit["range"]["end"]["character"].as_u64().unwrap() as usize;
                let start = byte_at(source, s_line, s_char);
                let end = byte_at(source, e_line, e_char);
                let text = edit["newText"].as_str().unwrap();
                (start, end, text)
            })
            .collect();
        // Verify strictly non-overlapping and sorted ascending.
        for win in ranges.windows(2) {
            assert!(win[0].1 <= win[1].0, "overlapping edits: {:?} vs {:?}", win[0], win[1]);
        }
        ranges.reverse();
        let mut out = source.to_string();
        for (start, end, text) in ranges {
            out.replace_range(start..end, text);
        }
        out
    }

    #[test]
    fn whole_line_deletion_does_not_spill_onto_next_line() {
        let text = "import a;\nimport b;\nfn f() -> Nat { 0 }\n";
        let checked = checked_with(
            text,
            vec![
                Warning {
                    lint: Lint::UnusedImport,
                    msg: "unused import `a`".into(),
                    span: Span { start: 0, end: 9 },
                    fix: Some(LintFix { span: Span { start: 0, end: 10 }, replacement: String::new() }),
                },
                Warning {
                    lint: Lint::UnusedImport,
                    msg: "unused import `b`".into(),
                    span: Span { start: 10, end: 19 },
                    fix: Some(LintFix { span: Span { start: 10, end: 20 }, replacement: String::new() }),
                },
            ],
        );
        // Cursor at line 1 col 0 should only match `import b;` plus "Remove all unused imports".
        let params = json!({
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": 0 }
            },
            "context": { "diagnostics": [] }
        });
        let actions = code_actions("file:///test.hthr", &checked, &params);
        assert_eq!(actions.len(), 2, "{actions:?}");
        assert_eq!(actions[0]["title"], "Remove unused import `b`");
        assert_eq!(actions[0]["isPreferred"], true);
        assert_eq!(actions[1]["title"], "Remove all unused imports");

        let single = actions[0]["edit"]["changes"]["file:///test.hthr"].as_array().unwrap();
        assert_eq!(apply_edits(text, single), "import a;\nfn f() -> Nat { 0 }\n");

        let all = actions[1]["edit"]["changes"]["file:///test.hthr"].as_array().unwrap();
        assert_eq!(apply_edits(text, all), "fn f() -> Nat { 0 }\n");
    }

    #[test]
    fn selected_member_fixes_are_utf16_accurate_and_non_overlapping() {
        let text = "// 🙂\nimport m::{used, dead1, dead2};\n";
        // Byte offsets on line 1 (after "// 🙂\n" which is 8 bytes):
        let u1_start = text.find("dead1").unwrap();
        let u1_end = u1_start + "dead1".len();
        let used_end = text.find("used").unwrap() + "used".len();
        let u2_start = text.find("dead2").unwrap();
        let u2_end = u2_start + "dead2".len();
        let checked = checked_with(
            text,
            vec![
                Warning {
                    lint: Lint::UnusedImport,
                    msg: "unused imported name `dead1` from `m`".into(),
                    span: Span { start: u1_start, end: u1_end },
                    fix: Some(LintFix { span: Span { start: used_end, end: u1_end }, replacement: String::new() }),
                },
                Warning {
                    lint: Lint::UnusedImport,
                    msg: "unused imported name `dead2` from `m`".into(),
                    span: Span { start: u2_start, end: u2_end },
                    fix: Some(LintFix { span: Span { start: u1_end, end: u2_end }, replacement: String::new() }),
                },
            ],
        );
        let params = json!({
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": 31 }
            },
            "context": { "diagnostics": [] }
        });
        let actions = code_actions("file:///u.hthr", &checked, &params);
        assert_eq!(actions.len(), 3, "{actions:?}");
        let remove_all = actions
            .iter()
            .find(|a| a["title"] == "Remove all unused imports")
            .expect("remove all action");
        let edits = remove_all["edit"]["changes"]["file:///u.hthr"].as_array().unwrap();
        assert_eq!(apply_edits(text, edits), "// 🙂\nimport m::{used};\n");
    }

    #[test]
    fn respects_context_only_filter() {
        let text = "import a;\n";
        let checked = checked_with(
            text,
            vec![Warning {
                lint: Lint::UnusedImport,
                msg: "unused import `a`".into(),
                span: Span { start: 0, end: 9 },
                fix: Some(LintFix { span: Span { start: 0, end: 10 }, replacement: String::new() }),
            }],
        );
        let params = json!({
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 9 } },
            "context": { "diagnostics": [], "only": ["refactor"] }
        });
        assert!(code_actions("file:///a.hthr", &checked, &params).is_empty());
    }
}
