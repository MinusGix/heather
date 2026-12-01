//! A call that lends places `&mut` (docs/language/sequencing-surface-design.md
//! §24, docs/language/ownership-design.md §10.3).
//!
//! The parser expands `let r = f(&mut a, x, &mut b.g);` into the call,
//! marked `\0pathcall` with each lent place marked `\0mutarg`, and the
//! assignments that rebind the places from the callee's `Mutated` nest. What
//! is left here is to elaborate the call with the markers dropped, after
//! holding each marked argument to the callee's parameter at that place: a
//! live-path (`&mut`) parameter exactly where an argument is lent. The test
//! reads the modes the declaration recorded ([`crate::application::ParamMeta`]),
//! and the call's type is held to one `Mutated` per lent place, which is the
//! whole check where the callee has no recorded table (its own recursion, a
//! local function).
//!
//! Bookkeeping, not a discipline: nothing here asks who else reaches a place
//! (vision principle 7; the judgment over reflected code is a library's).

use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::term::{Term, Type};
use heather_syntax::{Expr, ExprKind, ParamMode, Span};

use crate::application::{Callables, ParamMeta};
use crate::dispatch::Members;
use crate::statements::StatementElab;
use crate::{err, Cx, Elaborator, R};

pub(crate) struct PathCalls<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for PathCalls<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

/// A callee's parameter as the mode check reads it.
struct Slot {
    name: String,
    implicit: bool,
    is_type: bool,
    is_self: bool,
    mode: ParamMode,
}

/// A callee's last segment, as a message names it.
fn shown_of(callee: &str) -> &str {
    callee.rsplit("::").next().unwrap_or(callee)
}

/// The input of `marker(e)`.
fn unmark<'e>(e: &'e Expr, marker: &str) -> Option<&'e Expr> {
    match &e.kind {
        ExprKind::App { head, args, .. } if args.len() == 1 && matches!(&head.kind, ExprKind::Var(n) if n == marker) => {
            Some(&args[0])
        }
        _ => None,
    }
}

impl PathCalls<'_> {
    /// `\0pathcall(call)` read as the call, or a `\0mutarg` the parser left
    /// where no statement takes it, refused. `None` for anything else.
    pub(crate) fn read(&self, cx: &Cx, e: &Expr) -> Option<R<(Term, Type, Level)>> {
        if unmark(e, heather_syntax::MUTARG).is_some() {
            return Some(err(
                "a `&mut` argument is lent by a call that surely runs before the statement around it, \
                 where the place can be rebound after it: an argument, an operand, a receiver, the value \
                 of a `let`, `return` or `:=`, or an arm of a branch that ends a block. Not under a `λ`, \
                 in a branch's arm or a block in value position, or on the right of `&&` or `||`: bind \
                 the call first, `let r = f(&mut a);` (docs/language/sequencing-surface-design.md §24)",
                e.span,
            ));
        }
        if unmark(e, heather_syntax::MOVEARG).is_some() {
            return Some(err(
                "`move` marks a call argument (`f(move x)`), not a standalone expression",
                e.span,
            ));
        }
        let call = unmark(e, heather_syntax::PATHCALL)?;
        Some(self.path_call(cx, call, false, e.span))
    }

    /// Does `call` mark any argument with `move` at its top?
    pub(crate) fn has_move_arg(call: &Expr) -> bool {
        let args = match &call.kind {
            ExprKind::App { args, .. } => args,
            ExprKind::Dot { args: Some(args), .. } => args,
            _ => return false,
        };
        args.iter().any(|a| unmark(a, heather_syntax::MOVEARG).is_some())
    }

    /// A call without `&mut` arguments that marks one or more arguments with
    /// `move`: validate `move`/`copy` against `ParamMode::Move`, strip the
    /// markers, and elaborate the call normally.
    pub(crate) fn move_call(&self, cx: &Cx, call: &Expr, span: Span) -> R<(Term, Type, Level)> {
        let (args, named, explicit) = match &call.kind {
            ExprKind::App { args, named, explicit, .. } => (args, named, *explicit),
            ExprKind::Dot { args: Some(args), named, .. } => (args, named, false),
            _ => return err("`move` marks a call argument", span),
        };
        let lent = vec![false; args.len()];
        let moved: Vec<bool> = args.iter().map(|a| unmark(a, heather_syntax::MOVEARG).is_some()).collect();
        let copied: Vec<bool> = args.iter().map(|a| unmark(a, heather_syntax::COPY).is_some()).collect();
        let stripped_args: Vec<Expr> = args
            .iter()
            .map(|a| {
                unmark(a, heather_syntax::MOVEARG)
                    .or_else(|| unmark(a, heather_syntax::COPY))
                    .cloned()
                    .unwrap_or_else(|| a.clone())
            })
            .collect();
        let mut stripped = call.clone();
        match &mut stripped.kind {
            ExprKind::App { args, .. } => *args = stripped_args,
            ExprKind::Dot { args: Some(args), .. } => *args = stripped_args,
            _ => unreachable!(),
        }
        if !explicit {
            let named: Vec<&str> = named.iter().map(|n| n.name.as_str()).collect();
            self.check_modes(cx, call, &lent, &moved, &copied, &named, false, span)?;
        }
        self.0.elab_infer(cx, &stripped)
    }

    /// Does `call` lend a place at its top, `f(…, \0mutarg(a), …)`?
    pub(crate) fn lends(call: &Expr) -> bool {
        let args = match &call.kind {
            ExprKind::App { args, .. } => args,
            ExprKind::Dot { args: Some(args), .. } => args,
            _ => return false,
        };
        args.iter().any(|a| unmark(a, heather_syntax::MUTARG).is_some())
    }

    /// A call that lends places, elaborated with the markers dropped once
    /// each lent argument is held to the callee's modes. `candidate` is a
    /// method call on a mutable place, which the statement that binds it
    /// rebinds when the callee's receiver is a live path
    /// (`statements::elaborate_mut_call`): its receiver may then be `&mut`,
    /// and the call's type has one more `Mutated`, the receiver's,
    /// outermost.
    pub(crate) fn path_call(&self, cx: &Cx, call: &Expr, candidate: bool, span: Span) -> R<(Term, Type, Level)> {
        let (args, named, explicit) = match &call.kind {
            ExprKind::App { args, named, explicit, .. } => (args, named, *explicit),
            ExprKind::Dot { args: Some(args), named, .. } => (args, named, false),
            _ => return err("a `&mut` argument is lent to a call", span),
        };
        let lent: Vec<bool> = args.iter().map(|a| unmark(a, heather_syntax::MUTARG).is_some()).collect();
        let moved: Vec<bool> = args.iter().map(|a| unmark(a, heather_syntax::MOVEARG).is_some()).collect();
        let copied: Vec<bool> = args.iter().map(|a| unmark(a, heather_syntax::COPY).is_some()).collect();
        let stripped_args: Vec<Expr> = args
            .iter()
            .map(|a| {
                unmark(a, heather_syntax::MUTARG)
                    .or_else(|| unmark(a, heather_syntax::MOVEARG))
                    .or_else(|| unmark(a, heather_syntax::COPY))
                    .cloned()
                    .unwrap_or_else(|| a.clone())
            })
            .collect();
        let mut stripped = call.clone();
        match &mut stripped.kind {
            ExprKind::App { args, .. } => *args = stripped_args,
            ExprKind::Dot { args: Some(args), .. } => *args = stripped_args,
            _ => unreachable!(),
        }
        if !explicit {
            let named: Vec<&str> = named.iter().map(|n| n.name.as_str()).collect();
            self.check_modes(cx, call, &lent, &moved, &copied, &named, candidate, span)?;
        }
        let (term, ty, level) = self.0.infer_mut_call(cx, &stripped)?;
        // The places come back beside the answer, the receiver's first when
        // it does: one place in the `Mutated` pair, several in one flat
        // return tuple, the answer last (issues/named-dependent-return-tuples.md).
        let threaded = candidate && Members(self).threads_receiver(cx, &stripped) == Some(true);
        let count = lent.iter().filter(|l| **l).count() + usize::from(threaded);
        let record = self.0.record_for_destructuring(cx, &ty, span);
        let fits = record.as_ref().is_some_and(|r| {
            let mutated = r.name == heather_syntax::MUTATED_RECORD;
            if count == 1 { mutated } else { !mutated && r.ctors[0].fields.len() == count + 1 }
        });
        if !fits {
            return err(
                format!(
                    "this call lends {count} place{} `&mut`, so its value is {}, and it is not: the callee's \
                     parameters there are not `&mut`",
                    if count == 1 { "" } else { "s" },
                    if count == 1 {
                        "the `Mutated` record of the place and the answer".to_string()
                    } else {
                        format!("a return tuple of the {count} places and the answer")
                    },
                ),
                span,
            );
        }
        Ok((term, ty, level))
    }

    /// The callee's recorded modes against the lent arguments: a `&mut`
    /// parameter where, and only where, an argument is lent. Its own
    /// recursion reads the modes its declaration wrote (`SelfRef::modes`); a
    /// callee with neither (a local function) is left to the type check.
    fn check_modes(
        &self,
        cx: &Cx,
        call: &Expr,
        lent: &[bool],
        moved: &[bool],
        copied: &[bool],
        named: &[&str],
        candidate: bool,
        span: Span,
    ) -> R<()> {
        let (callee, method) = match &call.kind {
            ExprKind::App { head, .. } => match &head.kind {
                ExprKind::Var(f) if !cx.names.iter_inner().any(|n| n == f) => (f.clone(), false),
                _ => return Ok(()),
            },
            ExprKind::Dot { recv, name, .. } => (Members(self).member_head(cx, recv, name, false, call.span)?, true),
            _ => return Ok(()),
        };
        // The callee's parameters: its table, or the enclosing
        // declaration's own while its body elaborates (its recursion).
        let own = cx.selfref.as_ref().filter(|s| s.matches(&callee) || s.matches(shown_of(&callee)));
        let table: Vec<Slot> = match own {
            Some(s) => s
                .params
                .iter()
                .zip(&s.modes)
                .enumerate()
                .map(|(i, ((name, implicit), (is_self, mode)))| Slot {
                    name: name.clone(),
                    implicit: *implicit,
                    is_type: i < s.n_tyvars,
                    is_self: *is_self,
                    mode: *mode,
                })
                .collect(),
            None => Callables(self)
                .params_of(&callee)
                .iter()
                .map(|p: &ParamMeta| Slot {
                    name: p.name.clone(),
                    implicit: p.implicit,
                    is_type: p.is_type,
                    is_self: p.is_self,
                    mode: p.mode,
                })
                .collect(),
        };
        if table.is_empty() {
            return Ok(());
        }
        let shown = shown_of(&callee);
        let explicit: Vec<&Slot> = table.iter().filter(|p| !p.implicit && !named.contains(&p.name.as_str())).collect();
        let explicit: Vec<&Slot> = if method {
            let subject = table.iter().filter(|p| !p.implicit && !p.is_type).position(|p| p.is_self).unwrap_or(0);
            if !candidate && explicit.get(subject).is_some_and(|p| p.mode == ParamMode::Write) {
                return err(
                    format!(
                        "`{shown}`'s receiver is a `&mut` parameter, so it comes back to its place, and this \
                         receiver is not one that can be rebound: call `{shown}` on a `let mut` local, a `mut` \
                         or `&mut` parameter or a field path of one, or lend every place in the plain call, \
                         `{callee}(&mut …, …)`"
                    ),
                    span,
                );
            }
            explicit.iter().enumerate().filter(|(i, _)| *i != subject).map(|(_, p)| *p).collect()
        } else {
            explicit
        };
        for (i, p) in explicit.iter().enumerate() {
            let is_lent = lent.get(i).copied();
            let is_moved = moved.get(i).copied();
            let is_copied = copied.get(i).copied().unwrap_or(false);
            match (p.mode == ParamMode::Write, is_lent) {
                (true, Some(false)) => {
                    return err(
                        format!(
                            "`{shown}` takes `{}` as `&mut`, so its argument is a place it lends back: \
                             write `&mut` before it, or call `{shown}` with no `&mut` at all for its \
                             `Mutated` record",
                            p.name
                        ),
                        span,
                    );
                }
                (false, Some(true)) => {
                    return err(
                        format!(
                            "`{shown}`'s parameter `{}` is not `&mut`, so nothing comes back to the place \
                             lent it: pass the value, without `&mut`",
                            p.name
                        ),
                        span,
                    );
                }
                _ => {}
            }
            match (p.mode == ParamMode::Move, is_moved) {
                (true, Some(false)) if !is_copied => {
                    return err(
                        format!(
                            "`{shown}` takes `{}` as `move`: write `move …` to transfer ownership, or \
                             `copy …` to copy it",
                            p.name
                        ),
                        span,
                    );
                }
                (false, Some(true)) => {
                    return err(
                        format!(
                            "`{shown}`'s parameter `{}` is not `move`: pass the value without `move`",
                            p.name
                        ),
                        span,
                    );
                }
                _ => {}
            }
        }
        Ok(())
    }
}
