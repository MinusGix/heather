//! Hover (`textDocument/hover`), goal queries (`heather/goal`), and doc comment extraction.
use crate::nav::{Target, View, resolve_target, tests_of};
use crate::protocol::range;
use heather_elab_v2_arena::{InfoItem, goal_at, type_at};
use heather_syntax_v2::Span;
use serde_json::{Value, json};

/// Format hypotheses and the goal turnstile (`x : Nat\n⊢ x == x`).
pub fn render_goal(context: &[(String, String)], goal: &str) -> String {
    let mut out = String::new();
    for (name, ty) in context {
        out.push_str(name);
        out.push_str(" : ");
        out.push_str(ty);
        out.push('\n');
    }
    out.push_str("⊢ ");
    out.push_str(goal);
    out
}

/// Answer a `heather/goal` custom request (`{ goal, context, range, rendered }`, or `null`).
pub fn goal_response(source: &str, items: &[InfoItem], pos: u32) -> Value {
    let Some(g) = goal_at(items, pos) else {
        return Value::Null;
    };
    let rendered = render_goal(g.context, g.goal);
    let context: Vec<Value> = g
        .context
        .iter()
        .map(|(n, t)| json!([n, t]))
        .collect();
    json!({
        "goal": g.goal,
        "context": context,
        "range": range(source, g.span),
        "rendered": rendered,
    })
}

/// Answer a `textDocument/hover` request with Markdown showing:
/// - import path info when hovering an `import`,
/// - inferred/expected type at cursor,
/// - leading `//` documentation comment for the hovered declaration/symbol,
/// - tests in the same file as that declaration that mention it,
/// - current proof goal and context when inside a checked proof expression.
pub fn hover_response(view: View<'_>, pos: u32) -> Value {
    let View { source, items, session, .. } = view;
    // 1. Hovering an `import` line shows the resolved module and file path.
    for (mod_name, span, path) in &session.direct_import_targets() {
        if span.start <= pos && pos <= span.end {
            let md = format!("```heather\nimport {mod_name};\n```\nResolved to `{}`", path.display());
            return json!({
                "contents": { "kind": "markdown", "value": md },
                "range": range(source, *span),
            });
        }
    }

    let ty = type_at(items, pos);
    let goal = goal_at(items, pos);
    let (doc, tests) = match resolve_target(view, pos) {
        Some(Target::Global { source, start, short, .. }) => (leading_comment(&source, start as usize), tests_of(&source, &short)),
        _ => (None, vec![]),
    };

    if ty.is_none() && goal.is_none() && doc.is_none() && tests.is_empty() {
        return Value::Null;
    }

    let mut sections: Vec<String> = Vec::new();
    if let Some(t) = &ty {
        let mut block = String::new();
        match (t.inferred, t.expected) {
            (Some(inf), Some(exp)) if inf != exp => {
                block.push_str("```heather\n");
                block.push_str(inf);
                block.push_str("\n```\nExpected: `");
                block.push_str(exp);
                block.push('`');
            }
            (Some(s), _) | (None, Some(s)) => {
                block.push_str("```heather\n");
                block.push_str(s);
                block.push_str("\n```");
            }
            (None, None) => {}
        }
        if !block.is_empty() {
            sections.push(block);
        }
    }

    if let Some(doc_text) = doc {
        sections.push(doc_text);
    }
    // They are examples of what it gives.
    if !tests.is_empty() { sections.push(format!("```heather\n{}\n```", tests.join("\n"))); }

    if let Some(g) = &goal {
        let rendered = render_goal(g.context, g.goal);
        sections.push(format!("**Goal**\n```heather\n{rendered}\n```"));
    }

    let span = ty
        .as_ref()
        .map(|t| t.span)
        .or_else(|| goal.as_ref().map(|g| g.span))
        .unwrap_or(Span { start: pos, end: pos });

    json!({
        "contents": {
            "kind": "markdown",
            "value": sections.join("\n\n"),
        },
        "range": range(source, span),
    })
}

/// Extract the identifier or `A::B::name` path touching byte offset `pos`.
pub fn path_at(source: &str, pos: u32) -> Option<String> {
    let bytes = source.as_bytes();
    let idx = (pos as usize).min(bytes.len());
    let is_ident = crate::complete::is_ident_char;
    let mut start = idx;
    while start > 0 {
        let prev = source[..start].chars().next_back()?;
        if is_ident(prev) {
            start -= prev.len_utf8();
        } else if prev == ':' && start >= 2 && &source[start - 2..start] == "::" {
            start -= 2;
        } else {
            break;
        }
    }
    let mut end = idx;
    while end < source.len() {
        let next = source[end..].chars().next()?;
        if is_ident(next) {
            end += next.len_utf8();
        } else if next == ':' && source[end..].starts_with("::") {
            end += 2;
        } else {
            break;
        }
    }
    let slice = source[start..end].trim_matches(':');
    (!slice.is_empty()).then(|| slice.to_owned())
}

/// Extract contiguous `//` comment lines immediately preceding byte offset `decl_start`.
pub fn leading_comment(source: &str, decl_start: usize) -> Option<String> {
    let start = decl_start.min(source.len());
    let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let before = &source[..line_start];
    let mut collected: Vec<&str> = Vec::new();
    for line in before.lines().rev() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("//") {
            let text = rest.strip_prefix(' ').unwrap_or(rest);
            collected.push(text);
        } else {
            break;
        }
    }
    if collected.is_empty() {
        return None;
    }
    collected.reverse();
    let out = collected.join("\n").trim().to_owned();
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_leading_doc_comments() {
        let src = "// Adds two numbers.\n// Always terminates.\nfn add(a, b: Nat) -> Nat { a }\n";
        assert_eq!(
            leading_comment(src, src.find("fn add").unwrap()).as_deref(),
            Some("Adds two numbers.\nAlways terminates.")
        );
    }

    #[test]
    fn ignores_detached_comments_separated_by_blank_line() {
        let src = "// File header.\n\nfn add(a, b: Nat) -> Nat { a }\n";
        assert_eq!(leading_comment(src, src.find("fn add").unwrap()), None);
    }

    #[test]
    fn renders_goal_with_turnstile() {
        let ctx = vec![("x".into(), "Nat".into()), ("h".into(), "x == 0".into())];
        assert_eq!(render_goal(&ctx, "Succ(x) == 1"), "x : Nat\nh : x == 0\n⊢ Succ(x) == 1");
    }
}
