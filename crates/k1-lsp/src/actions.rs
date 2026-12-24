//! Formatting (`textDocument/formatting`, identical to `heather fmt`) and
//! quick fixes (`textDocument/codeAction`, removing one or all unused imports).
use crate::protocol::position;
use heather_syntax_v2::{Span, format_source};
use serde_json::{Value, json};

/// Format a Heather file using `heather_syntax_v2::format_source` — the exact
/// same formatter invoked by `heather fmt`.
pub fn format_document(source: &str) -> Vec<Value> {
    let Ok(formatted) = format_source(source) else {
        return Vec::new();
    };
    if formatted == source {
        return Vec::new();
    }
    vec![json!({
        "range": {
            "start": { "line": 0, "character": 0 },
            "end": position(source, source.len()),
        },
        "newText": formatted,
    })]
}

/// Produce `quickfix` code actions for unused imports overlapping `req_start..=req_end`.
pub fn code_actions(
    uri: &str,
    source: &str,
    req_start: u32,
    req_end: u32,
    unused_imports: &[(String, Span)],
) -> Vec<Value> {
    if unused_imports.is_empty() {
        return Vec::new();
    }
    let mut actions = Vec::new();
    let mut touched_any = false;
    for (name, span) in unused_imports {
        let overlaps = span.start <= req_end && req_start <= span.end;
        if !overlaps {
            continue;
        }
        touched_any = true;
        let del = line_delete_range(source, *span);
        actions.push(json!({
            "title": format!("Remove unused import `{name}`"),
            "kind": "quickfix",
            "isPreferred": true,
            "edit": {
                "changes": {
                    uri: [{
                        "range": del,
                        "newText": "",
                    }]
                }
            }
        }));
    }
    if touched_any && unused_imports.len() >= 2 {
        let edits: Vec<Value> = unused_imports
            .iter()
            .map(|(_, span)| {
                json!({
                    "range": line_delete_range(source, *span),
                    "newText": "",
                })
            })
            .collect();
        actions.push(json!({
            "title": "Remove all unused imports",
            "kind": "quickfix",
            "edit": {
                "changes": {
                    uri: edits,
                }
            }
        }));
    }
    actions
}

/// Range covering the whole line of `span` including its trailing newline.
fn line_delete_range(source: &str, span: Span) -> Value {
    let s = (span.start as usize).min(source.len());
    let e = (span.end as usize).min(source.len());
    let line_start = source[..s].rfind('\n').map_or(0, |i| i + 1);
    let mut line_end = source[e..].find('\n').map_or(source.len(), |i| e + i + 1);
    if line_end > source.len() {
        line_end = source.len();
    }
    json!({
        "start": position(source, line_start),
        "end": position(source, line_end),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_document_matches_format_source() {
        let ugly = "fn   add( a : Nat,b:Nat ) -> Nat {  a  }\n";
        let edits = format_document(ugly);
        assert_eq!(edits.len(), 1);
        assert_eq!(edits[0]["newText"].as_str().unwrap(), format_source(ugly).unwrap());
    }

    #[test]
    fn format_document_returns_empty_when_already_formatted() {
        let clean = format_source("fn id(x: Nat) -> Nat { x }\n").unwrap();
        assert!(format_document(&clean).is_empty());
    }
}
