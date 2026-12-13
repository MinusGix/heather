//! Tactic quotations lower to ordinary Heather programs. Resolve names in
//! the author's module just as `name_of` does. Only the tactic host knows
//! the handles of a particular goal, so matching and emission live in
//! lib/std/tactic/quotation.hthr. Modal `code { … }` is independent of this.
use heather_syntax::{Expr, ExprKind, Span};

use super::Registered;
use crate::application::Callables;
use crate::measure::{app, var};
use crate::{Cx, R, err};

#[derive(Clone, Copy)]
enum Mode<'a> {
    Pattern,
    Term(Option<&'a Expr>),
}

fn string(value: String, span: Span) -> Expr {
    Expr { kind: ExprKind::Str(value), span }
}

fn helper(name: &str, args: Vec<Expr>, span: Span) -> Expr {
    app(var(&format!("quotation::{name}"), span), args, span)
}

impl Registered<'_> {
    pub(super) fn tactic_quote(&self, cx: &Cx, form: &str, args: &[Expr], positional: bool, span: Span) -> R<Expr> {
        match (form, args, positional) {
            ("quote_pat", [body], true) => self.quote_node(cx, Mode::Pattern, body),
            ("quote_term", [body], true) => self.quote_node(cx, Mode::Term(None), body),
            ("quote_term", [env, body], true) if matches!(env.kind, ExprKind::Var(_)) => {
                self.quote_node(cx, Mode::Term(Some(env)), body)
            }
            ("quote_term", ..) => err("`quote_term` takes an optional capture environment name and one expression", span),
            _ => err("`quote_pat` takes one expression", span),
        }
    }

    fn quote_node(&self, cx: &Cx, mode: Mode<'_>, e: &Expr) -> R<Expr> {
        let span = e.span;
        let pattern = matches!(mode, Mode::Pattern);
        let recurse = |x: &Expr| self.quote_node(cx, mode, x);
        let lower = |p, t, args| helper(if pattern { p } else { t }, args, span);
        let (head, args, explicit) = match &e.kind {
            ExprKind::Eq(a, b) => return Ok(lower("q_eq", "term_eq", vec![recurse(a)?, recurse(b)?])),
            ExprKind::Num(_) => return Ok(lower("q_nat", "term_nat", vec![e.clone()])),
            ExprKind::Splice(x) => return Ok(match mode {
                Mode::Pattern => helper("q_bind", vec![capture(x)?], span),
                Mode::Term(Some(env)) if matches!(x.kind, ExprKind::Var(_)) => {
                    helper("term_capture", vec![env.clone(), capture(x)?], span)
                }
                Mode::Term(_) => helper("term_splice", vec![(**x).clone()], span),
            }),
            ExprKind::Var(n) if n == "_" => return Ok(lower("q_any", "term_blank", vec![])),
            ExprKind::Var(_) => (e, &[][..], false),
            ExprKind::App { head, args, named, explicit, goal_oriented: false } if named.is_empty() => {
                (head.as_ref(), args.as_slice(), *explicit)
            }
            _ => return err("a tactic quotation expects a name, positional call, equality, numeral, `_` or `$name`", span),
        };
        let list = |items| Expr { kind: ExprKind::CollectionLit(items), span };
        if let ExprKind::Splice(x) = &head.kind {
            let items = args.iter().map(recurse).collect::<R<Vec<_>>>()?;
            return if pattern {
                Ok(helper("q_head", vec![capture(x)?, list(items)], span))
            } else {
                Ok(helper("term_call", vec![recurse(head)?, list(items)], span))
            };
        }
        let ExprKind::Var(written) = &head.kind else {
            return err("a quoted call needs a global name or a `$head`", head.span);
        };
        let Some(key) = self.checked_name(cx, written) else {
            if pattern && !explicit && !self.shadowed(cx, written)
                && let Some((ind, index)) = self.lookup_ctor(written)
            {
                let owner = crate::names::qkey(&ind.scope.module, &ind.name);
                let n = heather_numeral::Numeral::from_u64(index as u64);
                let i = Expr { kind: ExprKind::Num(n), span: head.span };
                let fields = args.iter().map(recurse).collect::<R<Vec<_>>>()?;
                return Ok(helper("q_ctor", vec![string(owner, head.span), i, list(fields)], span));
            }
            return err(format!("tactic quotation: `{written}` names no global here, use `$name` for a capture or splice"), head.span);
        };
        let mut items = Vec::new();
        // View already hides implicit arguments. Emission builds an actual
        // application spine, so insert holes as far as the last written
        // argument. A bare global keeps its entire type, for use with apply.
        let mask = if !pattern && !explicit && !args.is_empty() {
            Callables(self).implicit_mask(written)
        } else {
            Vec::new()
        };
        for arg in args {
            while mask.get(items.len()) == Some(&true) {
                items.push(helper("term_blank", vec![], arg.span));
            }
            items.push(recurse(arg)?);
        }
        let name = if !pattern { "term_global" } else if explicit { "q_explicit" } else { "q_global" };
        Ok(helper(name, vec![string(key, head.span), list(items)], span))
    }
}

fn capture(x: &Expr) -> R<Expr> {
    match &x.kind {
        ExprKind::Var(n) if n != "_" && !n.contains("::") => Ok(string(n.clone(), x.span)),
        _ => err("a capture is `$name`, use `_` to ignore an argument", x.span),
    }
}
