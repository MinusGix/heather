use super::*;

pub(super) fn namespace_header_edits(
    ast: &Ast<'_>,
    ns_span: Span,
    new_qualified: &str,
    ns_prefix: &str,
) -> Option<Vec<TextEdit>> {
    let rel = if !ns_prefix.is_empty() {
        new_qualified.strip_prefix(ns_prefix).unwrap_or(new_qualified)
    } else {
        new_qualified
    };
    if !rel.contains("::") {
        return Some(vec![TextEdit {
            span: ns_span,
            new_text: rel.to_owned(),
        }]);
    }
    // `namespace Foo { ... }` moved to `Ns::Bar` -> `namespace Ns { namespace Bar { ... } }`
    let decl_span = find_namespace_decl_span(ast, &ast.roots, ns_span)?;
    let parts: Vec<&str> = rel.split("::").collect();
    let opening = parts
        .iter()
        .enumerate()
        .map(|(i, p)| if i == 0 { (*p).to_owned() } else { format!(" {{ namespace {p}") })
        .collect::<String>();
    let closing = " }".repeat(parts.len() - 1);
    Some(vec![
        TextEdit {
            span: ns_span,
            new_text: opening,
        },
        TextEdit {
            span: Span {
                start: decl_span.end,
                end: decl_span.end,
            },
            new_text: closing,
        },
    ])
}

pub(super) fn find_namespace_decl_span(ast: &Ast<'_>, roots: &[DeclId], ns_span: Span) -> Option<Span> {
    for &id in roots {
        let decl = &ast[id];
        if let Item::Namespace(ns, children) = &decl.kind.item {
            if ns.span == ns_span {
                return Some(decl.span);
            }
            if let Some(found) = find_namespace_decl_span(ast, children, ns_span) {
                return Some(found);
            }
        }
    }
    None
}

pub(super) fn is_punned_pattern(ast: &Ast<'_>, span: Span) -> bool {
    ast.patterns.iter().any(|p| {
        if let Pattern::Field(field_name, inner) = p.kind {
            field_name.span == span && ast[inner].span == span
        } else {
            false
        }
    })
}

pub(super) fn is_punned_literal(ast: &Ast<'_>, span: Span) -> bool {
    ast.exprs.iter().any(|e| {
        if let Expr::Call(_, args) = &e.kind {
            args.iter().any(|a| {
                a.kind.name.is_some_and(|field_name| {
                    field_name.span == span && ast[a.kind.value].span == span
                })
            })
        } else {
            false
        }
    })
}

pub(super) fn unwrap_ref_mut(ast: &Ast<'_>, id: ExprId) -> (ExprId, bool) {
    if let Expr::Call(f, args) = &ast[id].kind
        && let [only] = args.as_slice()
        && let Expr::Path(p) = &ast[*f].kind
        && let [n] = p.as_slice()
        && ast[n.kind] == "RefMut"
    {
        return (only.kind.value, true);
    }
    (id, false)
}

pub(super) fn needs_receiver_parens(ast: &Ast<'_>, id: ExprId) -> bool {
    let span = ast[id].span;
    match &ast[id].kind {
        Expr::Path(_)
        | Expr::Project(..)
        | Expr::Group(_)
        | Expr::Str(_)
        | Expr::Nat(_)
        | Expr::Tuple(_) => false,
        // Prefix calls like `mk(1)` do not need parens; infix desugared calls like `a ++ b` do.
        Expr::Call(f, _) | Expr::Generic(f, _, _) => ast[*f].span.start != span.start,
        _ => true,
    }
}

/// Build the two non-overlapping edits that transform `callee(arg0, rest...)`
/// into `arg0.method(rest...)` (or `(arg0).method(rest...)`).
/// Leaving `arg0` and `rest...` untouched allows arbitrarily nested calls!
#[allow(clippy::too_many_arguments)]
pub(super) fn build_dot_call_edits(
    text: &str,
    ast: &Ast<'_>,
    callee_span: Span,
    recv_id: ExprId,
    args: &[heather_syntax_v2::Node<heather_syntax_v2::Arg>],
    method_name: &str,
    generic_suffix: &str,
    is_theorem: bool,
) -> Option<(TextEdit, TextEdit)> {
    let start = callee_span.start as usize;
    let recv_span = ast[recv_id].span;
    let recv_start = recv_span.start as usize;
    let recv_end = recv_span.end as usize;
    if recv_start < callee_span.end as usize || recv_end > text.len() {
        return None;
    }
    let open = text
        .get(callee_span.end as usize..recv_start)?
        .trim_start()
        .strip_prefix('(')?
        .trim();
    if !matches!(open, "" | "&mut") {
        return None;
    }
    let parens = needs_receiver_parens(ast, recv_id);
    let (left, right) = if parens { ("(", ")") } else { ("", "") };

    if args.len() == 1 {
        let after = text.get(recv_end..)?;
        let rest = after.trim_start();
        let rest = rest.strip_prefix(',').unwrap_or(rest).trim_start();
        if !rest.starts_with(')') {
            return None;
        }
        let close_pos = text.len() - rest.len();
        if is_theorem {
            // Theorem with 0 remaining args takes no `()`: `thm(s)` -> `s.thm`
            return Some((
                TextEdit {
                    span: Span {
                        start: start as u32,
                        end: recv_start as u32,
                    },
                    new_text: left.to_owned(),
                },
                TextEdit {
                    span: Span {
                        start: recv_end as u32,
                        end: (close_pos + 1) as u32,
                    },
                    new_text: format!("{right}.{method_name}{generic_suffix}"),
                },
            ));
        }
        return Some((
            TextEdit {
                span: Span {
                    start: start as u32,
                    end: recv_start as u32,
                },
                new_text: left.to_owned(),
            },
            TextEdit {
                span: Span {
                    start: recv_end as u32,
                    end: close_pos as u32,
                },
                new_text: format!("{right}.{method_name}{generic_suffix}("),
            },
        ));
    }

    let next_start = args[1].span.start as usize;
    let between = text.get(recv_end..next_start)?;
    let space = between.trim_start().strip_prefix(',')?;
    if !space.trim().is_empty() {
        return None;
    }
    let kept_space = if space.contains('\n') { space } else { "" };
    Some((
        TextEdit {
            span: Span {
                start: start as u32,
                end: recv_start as u32,
            },
            new_text: left.to_owned(),
        },
        TextEdit {
            span: Span {
                start: recv_end as u32,
                end: next_start as u32,
            },
            new_text: format!("{right}.{method_name}{generic_suffix}({kept_space}"),
        },
    ))
}

/// Inverse of `build_dot_call_edits`: when a method moves OUT of its receiver type,
/// rewrite `recv.old(a, b)` -> `callee(recv, a, b)` or `recv.old()` -> `callee(recv)`.
pub(super) fn rewrite_dot_to_free_call(
    text: &str,
    ast: &Ast<'_>,
    member_span: Span,
    new_callee: &str,
) -> Option<(TextEdit, TextEdit)> {
    // Find `Expr::Project(recv, name)` where `name.span == member_span`.
    let (proj_idx, recv_id) = ast.exprs.iter().enumerate().find_map(|(i, e)| {
        if let Expr::Project(recv, name) = e.kind
            && name.span == member_span
        {
            Some((ExprId(i as u32), recv))
        } else {
            None
        }
    })?;
    let recv_span = ast[recv_id].span;
    // Check if there is an enclosing `Expr::Call(proj_idx, args)`.
    let call_args = ast.exprs.iter().find_map(|e| {
        if let Expr::Call(f, args) = &e.kind
            && *f == proj_idx
        {
            Some(args.as_slice())
        } else {
            None
        }
    });
    match call_args {
        Some(args) if !args.is_empty() => {
            let first_arg = args[0].span.start;
            Some((
                TextEdit {
                    span: Span {
                        start: recv_span.start,
                        end: recv_span.start,
                    },
                    new_text: format!("{new_callee}("),
                },
                TextEdit {
                    span: Span {
                        start: recv_span.end,
                        end: first_arg,
                    },
                    new_text: ", ".to_owned(),
                },
            ))
        }
        Some(_) => {
            // `recv.old()` -> `new_callee(recv)` (keep the closing `)`)
            let after = text.get(member_span.end as usize..)?;
            let open_rel = after.find('(')?;
            let open_end = member_span.end + (open_rel + 1) as u32;
            Some((
                TextEdit {
                    span: Span {
                        start: recv_span.start,
                        end: recv_span.start,
                    },
                    new_text: format!("{new_callee}("),
                },
                TextEdit {
                    span: Span {
                        start: recv_span.end,
                        end: open_end,
                    },
                    new_text: String::new(),
                },
            ))
        }
        None => {
            // `recv.old` (no parens) -> `new_callee(recv)`
            Some((
                TextEdit {
                    span: Span {
                        start: recv_span.start,
                        end: recv_span.start,
                    },
                    new_text: format!("{new_callee}("),
                },
                TextEdit {
                    span: Span {
                        start: recv_span.end,
                        end: member_span.end,
                    },
                    new_text: ")".to_owned(),
                },
            ))
        }
    }
}
