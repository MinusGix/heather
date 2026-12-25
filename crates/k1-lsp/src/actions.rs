//! Formatting (`textDocument/formatting`, identical to `heather fmt`) and
//! quick fixes (`textDocument/codeAction`: removing one or all unused imports,
//! and adding a bound that a message asks for).
use crate::protocol::position;
use heather_syntax_v2::{Expr, Item, Span, Surface, format_source, parse_file};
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
/// Where a message says "Add `Decidable(<)` to `A`", the action that does it. `at` is the place of the error.
pub fn add_bound(uri: &str, source: &str, message: &str, at: u32) -> Option<Value> {
    let (_, rest) = message.split_once("Add `")?;
    let (bound, rest) = rest.split_once("` to `")?;
    let (of, _) = rest.split_once('`')?;
    let ast = parse_file(source);
    // The innermost declaration or namespace around the error that has a parameter of this name.
    let declared = ast.decls.iter().filter_map(|d| match &d.kind.item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) | Item::Inductive(h, ..) | Item::Struct(h, ..) | Item::Coinductive(h, ..) => Some((d.span, &h.params)),
        _ => None,
    });
    let around = ast.syntax.iter().filter_map(|note| match note { Surface::Section(id, params) => Some((ast[*id].span, params)), _ => None });
    let named = |params: &'_ Vec<heather_syntax_v2::Node<heather_syntax_v2::Param>>| params.iter().filter(|p| ast[p.kind.name.kind] == of).count();
    let (_, param) = declared.chain(around).filter(|(span, _)| span.start <= at && at <= span.end)
        .filter_map(|(span, params)| Some((span.end - span.start, params.iter().find(|p| ast[p.kind.name.kind] == of)?))).min_by_key(|x| x.0)?;
    let name = param.kind.name.span.end as usize;
    // `x: impl Order` has the type at the parameter, where the class is written too. With two of
    // them, the message doesn't say which one it is about.
    let opaque = of.starts_with("impl ");
    if opaque && ast.decls.iter().any(|d| d.span.start <= at && at <= d.span.end && matches!(&d.kind.item, Item::Fn(h, ..) | Item::Theorem(h, ..) if named(&h.params) > 1)) { return None }
    let written = opaque || source[name..].trim_start().starts_with(':');
    let (at, text) = match &ast[param.kind.ty].kind {
        _ if !written => (name, format!(": {bound}")),
        Expr::Sort(_) => return None,
        _ => (ast[param.kind.ty].span.end as usize, format!(" + {bound}")),
    };
    let at = position(source, at);
    Some(json!({
        "title": format!("Add `{bound}` to `{of}`"),
        "kind": "quickfix",
        "isPreferred": true,
        "edit": { "changes": { uri: [{ "range": { "start": at, "end": at }, "newText": text }] } }
    }))
}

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
    fn a_missing_bound_is_added() {
        let message = "this tests `x < y`, and nothing says that one can. Add `Decidable(<)` to `A`, or write `A: Compare`";
        let fixed = |source: &str| {
            let action = add_bound("u", source, message, source.find("x < y")? as u32)?;
            let edit = &action["edit"]["changes"]["u"][0];
            let at = edit["range"]["start"]["character"].as_u64()? as usize;
            assert_eq!(edit["range"]["start"], edit["range"]["end"]);
            Some(format!("{}{}{}", &source[..at], edit["newText"].as_str()?, &source[at..]))
        };
        let message = message.replace("to `A`", "to `impl Order`");
        let one = "fn f(x, y: impl Order) -> Bool { x < y }";
        let action = add_bound("u", one, &message, one.find("x < y").unwrap() as u32).unwrap();
        assert_eq!(action["edit"]["changes"]["u"][0]["newText"], " + Decidable(<)");
        assert_eq!(action["edit"]["changes"]["u"][0]["range"]["start"]["character"], 21);
        let two = "fn f(x, y: impl Order, z: impl Order) -> Bool { x < y }";
        assert!(add_bound("u", two, &message, two.find("x < y").unwrap() as u32).is_none());
        assert_eq!(fixed("fn f<A: Order>(x, y: A) -> A { if x < y { y } else { x } }").unwrap(),
            "fn f<A: Order + Decidable(<)>(x, y: A) -> A { if x < y { y } else { x } }");
        assert_eq!(fixed("fn f<A>(x, y: A) -> A { if x < y { y } else { x } }").unwrap(),
            "fn f<A: Decidable(<)>(x, y: A) -> A { if x < y { y } else { x } }");
        assert_eq!(fixed("namespace N<A: Order> { fn f(x, y: A) -> A { if x < y { y } else { x } } }").unwrap(),
            "namespace N<A: Order + Decidable(<)> { fn f(x, y: A) -> A { if x < y { y } else { x } } }");
        assert_eq!(fixed("fn f<B>(x, y: B) -> B { if x < y { y } else { x } }"), None);
    }

    #[test]
    fn format_document_returns_empty_when_already_formatted() {
        let clean = format_source("fn id(x: Nat) -> Nat { x }\n").unwrap();
        assert!(format_document(&clean).is_empty());
    }
}
