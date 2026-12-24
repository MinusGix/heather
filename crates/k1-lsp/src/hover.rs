//! Hover (`textDocument/hover`), goal queries (`heather/goal`), and doc comment extraction.
use crate::protocol::range;
use heather_elab_v2_arena::{InfoItem, goal_at, type_at};
use heather_k1_modules::files;
use heather_syntax_v2::{Ast, Item, Span, parse_file};
use serde_json::{Value, json};
use std::path::PathBuf;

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
/// - current proof goal and context when inside a checked proof expression.
pub fn hover_response(
    source: &str,
    items: &[InfoItem],
    upstream: &[files::Source],
    imports: &[(String, Span, PathBuf)],
    pos: u32,
) -> Value {
    // 1. Hovering an `import` line shows the resolved module and file path.
    for (mod_name, span, path) in imports {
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
    let hovered_name = path_at(source, pos);
    let doc = hovered_name
        .as_deref()
        .and_then(|name| find_doc_comment(name, source, upstream));

    if ty.is_none() && goal.is_none() && doc.is_none() {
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
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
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

/// Find the leading `//` documentation comment immediately above the declaration
/// named `target` in the current buffer or any imported upstream file.
pub fn find_doc_comment(target: &str, current: &str, upstream: &[files::Source]) -> Option<String> {
    if let Some(doc) = doc_comment_in_source(current, target) {
        return Some(doc);
    }
    for src in upstream {
        if let Some(doc) = doc_comment_in_source(&src.text, target) {
            return Some(doc);
        }
    }
    None
}

fn doc_comment_in_source(source: &str, target: &str) -> Option<String> {
    let ast = parse_file(source);
    let short = target.rsplit("::").next().unwrap_or(target);
    let decl_span = find_decl_span(&ast, &ast.roots, "", target, short)?;
    leading_comment(source, decl_span.start as usize)
}

fn find_decl_span(
    ast: &Ast<'_>,
    roots: &[heather_syntax_v2::DeclId],
    scope: &str,
    full_target: &str,
    short_target: &str,
) -> Option<Span> {
    for &id in roots {
        let decl = &ast[id];
        match &decl.kind.item {
            Item::Namespace(ns, children) => {
                let next_scope = format!("{scope}{}::", ast[ns.kind]);
                if let Some(sp) = find_decl_span(ast, children, &next_scope, full_target, short_target) {
                    return Some(sp);
                }
            }
            Item::Mutual(ids) => {
                if let Some(sp) = find_decl_span(ast, ids, scope, full_target, short_target) {
                    return Some(sp);
                }
            }
            Item::Fn(h, ..)
            | Item::Theorem(h, ..)
            | Item::Axiom(h, ..)
            | Item::Inductive(h, ..)
            | Item::Struct(h, ..)
            | Item::Coinductive(h, ..) => {
                let name = ast[h.name.kind];
                let qualified = format!("{scope}{name}");
                if qualified == full_target || name == short_target {
                    return Some(decl.span);
                }
            }
            _ => {}
        }
    }
    None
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
            doc_comment_in_source(src, "add").as_deref(),
            Some("Adds two numbers.\nAlways terminates.")
        );
    }

    #[test]
    fn ignores_detached_comments_separated_by_blank_line() {
        let src = "// File header.\n\nfn add(a, b: Nat) -> Nat { a }\n";
        assert_eq!(doc_comment_in_source(src, "add"), None);
    }

    #[test]
    fn renders_goal_with_turnstile() {
        let ctx = vec![("x".into(), "Nat".into()), ("h".into(), "x == 0".into())];
        assert_eq!(render_goal(&ctx, "Succ(x) == 1"), "x : Nat\nh : x == 0\n⊢ Succ(x) == 1");
    }
}
