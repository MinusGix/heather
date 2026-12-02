//! Ordinary block statements and block-expression sequencing.
//!
//! A surface `let` is an elaborator alias, not a kernel binder.  This module
//! owns the consequences of that decision: statements extend a cloned [`Cx`],
//! record destructuring installs projections in declaration order, and a block
//! contributes only the term synthesized or checked for its result.
//!
//! A `have` is the one statement that *is* a kernel binder
//! (docs/language/have-design.md): the rest of its block elaborates under `x : T` and
//! the block becomes the redex `(λ x: T. rest)(v)`, so the kernel checks `v`
//! once however often `x` is used.
//!
//! **Every written value reaches the kernel.** An alias's value is in the
//! kernel's input only where a use spliced it, and the elaborator does not
//! decide well-typedness itself: it leaves conversions — a `refl`'s two
//! sides, a constructor's field types — to the gate. So a `let` no use
//! spliced (`let p = P(2, refl); 0`) would be accepted however wrong its
//! value. A block therefore ends by wrapping such a value around its result
//! as a redex that discards it, `(λ _: T. λ b: B. b)(v)(rest)`
//! ([`LetValue::discard_around`]); a value some use spliced is already
//! checked there.

use heather_kernel::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};

use heather_kernel::level::Level;
use heather_kernel::term::{LocalSubst, LocalVar, Term, Type};
use heather_syntax::{Block, Expr, ExprKind, LamBinder, Pat, Span, Stmt, Ty};

use crate::inductive::Inductive;
use crate::{Alias, Cx, DictBinder, R, Skel, err, skel_of_lam_binders, skel_of_ty};

/// Recursive expression and registry services required by ordinary statements.
pub(crate) trait StatementElab {
    fn lower_let_annotation(&self, cx: &Cx, annotation: &Ty) -> R<(Type, Level)>;

    fn check_let_value(
        &self,
        cx: &Cx,
        expression: &Expr,
        expected: &Type,
        level: &Level,
        skeleton: Option<&Skel>,
    ) -> R<Term>;

    fn infer_statement_expression(&self, cx: &Cx, expression: &Expr) -> R<(Term, Type, Level)>;

    /// A marked method call `x.m(a)` ([`heather_syntax::MUTCALL`]), inferred
    /// where its dot call may resolve to a `mut self` method: everywhere
    /// else the elaborator refuses one, since nothing threads its receiver.
    fn infer_mut_call(&self, cx: &Cx, call: &Expr) -> R<(Term, Type, Level)> {
        self.infer_statement_expression(cx, call)
    }

    /// Whether the method call `call` threads its receiver, read from the
    /// callee's recorded modes (`Members::threads_receiver`); `None` where
    /// no mode is recorded, and the call's type decides.
    fn threads_receiver(&self, _cx: &Cx, _call: &Expr) -> Option<bool> {
        None
    }

    /// A local or alias in scope, by name, read without recording a splice
    /// (`Elaborator::resolve_reading`): the right side of a renaming `let`.
    fn read_local(&self, cx: &Cx, name: &str, span: Span) -> R<(Term, Type, Level)>;

    /// `ty` as an emitted annotation slot in `cx` (`Elaborator::annotation_type`,
    /// the one emission chokepoint): the domain of a discarding redex.
    fn annotation(&self, cx: &Cx, ty: &Type) -> Type;

    fn infer_let_lambda(
        &self,
        cx: &Cx,
        binders: &[LamBinder],
        body: &Expr,
    ) -> R<(Term, Type, Level)>;

    fn dictionary_alias(&self, name: &str, annotation: &Ty) -> Option<DictBinder>;

    fn record_for_destructuring(
        &self,
        cx: &Cx,
        record_type: &Type,
        span: Span,
    ) -> Option<Rc<Inductive>>;

    fn project_destructured_field(
        &self,
        cx: &Cx,
        record: &Inductive,
        record_type: &Type,
        value: Rc<Term>,
        index: usize,
        span: Span,
    ) -> R<(Term, Type, Level)>;
}

/// Checking-mode recursion for a block result.
pub(crate) trait BlockCheckingElab: StatementElab {
    #[allow(clippy::too_many_arguments)]
    fn check_block_result(
        &self,
        cx: &Cx,
        result: &Expr,
        expected: &Type,
        level: &Level,
        hint: Option<(&str, &str)>,
        skeleton: Option<&Skel>,
        capture_slots: bool,
    ) -> R<Term>;
}

/// Extend a clone of `cx` with the aliases introduced by `statements`, up to
/// the first `have`. Returns the extended context, the values those aliases
/// were bound to, and the statements from that `have` on, which are empty
/// when there is none: a `have` scopes over the rest of its block, so only a
/// caller that holds the block's result can elaborate it ([`check_block`],
/// [`infer_block`]). That caller also owns the values: once the result is
/// built, it discards the ones no use spliced around it
/// ([`LetValue::discard_around`]).
pub(crate) fn elaborate<'s>(
    elab: &impl StatementElab,
    cx: &Cx,
    statements: &'s [Stmt],
) -> R<(Cx, Vec<LetValue>, &'s [Stmt])> {
    let mut cx = cx.clone();
    let mut values = Vec::new();
    for (index, statement) in statements.iter().enumerate() {
        match statement {
            Stmt::Let { opaque: true, .. } => return Ok((cx, values, &statements[index..])),
            Stmt::Let { name, ty: None, expr, span, .. } if let Some((call, claimed)) = method_on_mutable(expr) => {
                values.extend(elaborate_mut_call(elab, &mut cx, name, call, claimed, *span)?);
            }
            // An annotated candidate the declaring block did not claim (it
            // splits a claimed one through a private name): an ordinary
            // `let`, where a `mut self` call is refused at the dot call.
            Stmt::Let { name, ty: Some(ty), expr, .. } if let Some((call, _)) = method_on_mutable(expr) => {
                values.extend(elaborate_let(elab, &mut cx, name, Some(ty), call)?);
            }
            Stmt::Let { name, ty, expr, .. } => {
                values.extend(elaborate_let(elab, &mut cx, name, ty.as_ref(), expr)?);
            }
            Stmt::LetRecord { fields, expr, span } => {
                values.push(elaborate_record_let(elab, &mut cx, fields, expr, *span)?);
            }
            Stmt::LetCode { span, .. } => {
                return err(
                    "`let code` is meta-layer syntax: it binds code inside a \
                     `meta fn` body (docs/metaprogramming/in-language-map-design.md §3)",
                    *span,
                );
            }
        }
    }
    Ok((cx, values, &[]))
}

/// A method call on a mutable local (docs/language/sequencing-surface-design.md §8.2,
/// [`heather_syntax::MUTCALL`]): the call, and whether the local's own block
/// claimed it.
fn method_on_mutable(e: &Expr) -> Option<(&Expr, bool)> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    let ExprKind::Var(n) = &head.kind else { return None };
    let claimed = if n == heather_syntax::MUTATED { true } else if n == heather_syntax::MUTCALL { false } else { return None };
    match args.as_slice() {
        [call] => Some((call, claimed)),
        _ => None,
    }
}

/// `let p = x.m(a);` or the statement `x.m(a);` (at a `#seq` name) on a
/// mutable `x`. A method returning `Mutated` (a `mut self` method) binds `p`
/// to the value and `x` to the receiver after the call, both projections of
/// the one call, so a use of either keeps it; any other method is an
/// ordinary `let`.
fn elaborate_mut_call(
    elab: &impl StatementElab,
    cx: &mut Cx,
    name: &str,
    call: &Expr,
    claimed: bool,
    span: Span,
) -> R<Option<LetValue>> {
    let ExprKind::Dot { recv, name: method, .. } = &call.kind else {
        unreachable!("the parser marks method calls only")
    };
    // The receiver is a local or a field path of one (§20): the local is
    // what is rebound either way.
    let direct = matches!(&recv.kind, ExprKind::Var(_));
    let receiver = &place_text(recv);
    let statement = name.starts_with("#seq");
    let (term, ty, level) = elab.infer_mut_call(cx, call)?;
    let record = threaded_record(elab, cx, call, &ty, span)?;
    let Some((record, flat)) = record else {
        if statement {
            return err(
                format!(
                    "`{receiver}.{method}(…)` does not update `{receiver}` (`{method}` is not a `mut self` \
                     method), so this statement discards its value: bind it with `let`"
                ),
                span,
            );
        }
        let value = LetValue::new(Rc::new(term), ty, level);
        cx.aliases.push(Rc::new(value.alias(name.to_string(), cx.names.len(), None)));
        return Ok(Some(value));
    };
    if !claimed {
        return err(
            format!(
                "`{method}` is a `mut self` method, so it updates its receiver, and `{receiver}` cannot be \
                 updated here: call it on a `let mut` local of this function's own blocks (not through a λ), \
                 or call `{method}` by its qualified name for the `Mutated` record"
            ),
            span,
        );
    }
    let whole = LetValue::new(Rc::new(term), ty.clone(), level);
    let mut bind = |cx: &mut Cx, alias: &str, index: usize| -> R<()> {
        let (term, ty, level) =
            elab.project_destructured_field(cx, &record, &ty, Rc::clone(&whole.term), index, span)?;
        cx.aliases.push(Rc::new(Alias {
            spliced: Some(Rc::clone(&whole.spliced)),
            skel: None,
            name: alias.to_string(),
            depth: cx.names.len(),
            term: Rc::new(term),
            ty,
            level,
            shifted: Default::default(),
        }));
        Ok(())
    };
    if direct {
        bind(cx, receiver, 0)?;
    } else {
        // `x.f.m(a)`: the field after the call under a private name, and
        // `x` rebound to itself with that field replaced. The private alias
        // records no splice, so the call is kept by a use of `x`, as it is
        // for a local.
        let (term, ty, level) =
            elab.project_destructured_field(cx, &record, &ty, Rc::clone(&whole.term), 0, span)?;
        let after = "#after";
        let outside = cx.aliases.len();
        cx.aliases.push(Rc::new(Alias {
            spliced: None,
            skel: None,
            name: after.to_string(),
            depth: cx.names.len(),
            term: Rc::new(term),
            ty,
            level,
            shifted: Default::default(),
        }));
        let hole = Expr { kind: ExprKind::Var(after.to_string()), span: recv.span };
        let (root, update) = heather_syntax::place_update(recv, hole).expect("the parser marks calls on a place only");
        let updated = elab.infer_statement_expression(cx, &update);
        cx.aliases.truncate(outside);
        let (term, ty, level) = updated?;
        cx.aliases.push(Rc::new(Alias {
            spliced: Some(Rc::clone(&whole.spliced)),
            skel: None,
            name: root,
            depth: cx.names.len(),
            term: Rc::new(term),
            ty,
            level,
            shifted: Default::default(),
        }));
    }
    if !statement {
        if flat {
            // A flat return tuple's places and answer are read from its
            // end by the statements after this one (`\0end:k`), so the
            // name is the whole record.
            cx.aliases.push(Rc::new(whole.alias(name.to_string(), cx.names.len(), None)));
        } else {
            bind(cx, name, 1)?;
        }
    }
    Ok(Some(whole))
}

/// The record a method call `x.m(ā)` of type `ty` answers when it threads
/// its receiver, `None` when it does not, and whether it is a flat return
/// tuple: the receiver first and, after it, the other places the call lends
/// and the answer (issues/named-dependent-return-tuples.md), rather than the
/// `Mutated` pair of a receiver alone. The callee's recorded receiver mode
/// decides ([`StatementElab::threads_receiver`]): a `mut self` method (or
/// `self: &mut`) threads, and a plain `self` whose result happens to be
/// `Mutated` answers that record
/// (issues/mutated-result-dot-call-diagnostic.md). Where no mode is recorded
/// (a local function), a `Mutated` result threads, as it always has.
fn threaded_record(
    elab: &impl StatementElab,
    cx: &Cx,
    call: &Expr,
    ty: &Type,
    span: Span,
) -> R<Option<(Rc<Inductive>, bool)>> {
    let any = elab.record_for_destructuring(cx, ty, span);
    let mutated = any.clone().filter(|r| r.name == heather_syntax::MUTATED_RECORD);
    match elab.threads_receiver(cx, call) {
        None => Ok(mutated.map(|r| (r, false))),
        Some(false) => Ok(None),
        Some(true) => match (mutated, any) {
            (Some(r), _) => Ok(Some((r, false))),
            (None, Some(r)) if crate::path_calls::PathCalls::lends(call) => Ok(Some((r, true))),
            _ => err("a method whose receiver is `&mut` answers a `Mutated` record", span),
        },
    }
}

/// A place as written, `x.f.g`, for a message.
fn place_text(place: &Expr) -> String {
    match &place.kind {
        ExprKind::Var(x) => x.clone(),
        ExprKind::Dot { recv, name, .. } => format!("{}.{name}", place_text(recv)),
        _ => "_".to_string(),
    }
}

/// `\0mutated_after(x.m(a))`, `\0mutated_value(x.m(a))` or
/// `\0mutated_whole(x.m(a))` ([`heather_syntax::MUTATED_AFTER`]) in
/// expression position: one part of a claimed call, read as
/// [`elaborate_mut_call`] binds it, or both. When `m` returns `Mutated`,
/// the record's `after` (what the receiver is rebound to), its `value`
/// (what `let p = …` binds), or the record, which is the call; otherwise
/// the receiver unchanged, the call itself, or `Mutated` of the two. `None`
/// when `e` is none of the markers.
pub(crate) fn mut_call_part(elab: &impl StatementElab, cx: &Cx, e: &Expr) -> Option<R<(Term, Type, Level)>> {
    enum Part {
        After,
        Value,
        Whole,
    }
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    let ExprKind::Var(n) = &head.kind else { return None };
    let part = if n == heather_syntax::MUTATED_AFTER {
        Part::After
    } else if n == heather_syntax::MUTATED_VALUE {
        Part::Value
    } else if n == heather_syntax::MUTATED_WHOLE {
        Part::Whole
    } else {
        return None;
    };
    let [call] = args.as_slice() else { return Some(err("a marked call takes one call", e.span)) };
    let ExprKind::Dot { recv, .. } = &call.kind else { return Some(err("a marked call is a method call", e.span)) };
    Some((|| {
        let (term, ty, level) = elab.infer_mut_call(cx, call)?;
        let record = threaded_record(elab, cx, call, &ty, e.span)?;
        match (record, part) {
            (Some(_), Part::Whole) => Ok((term, ty, level)),
            // A flat return tuple's rest is read from its end
            // ([`elaborate_mut_call`]), so its value part is the record.
            (Some((_, true)), Part::Value) => Ok((term, ty, level)),
            (Some((record, flat)), part) => {
                let index = if matches!(part, Part::After) || flat { 0 } else { 1 };
                elab.project_destructured_field(cx, &record, &ty, Rc::new(term), index, e.span)
            }
            (None, Part::After) => elab.infer_statement_expression(cx, recv),
            (None, Part::Value) => Ok((term, ty, level)),
            // Not a `mut self` method: the receiver as it stands, beside
            // the call, written as the body's end is where no call ends it.
            (None, Part::Whole) => {
                let var = |n: &str| Expr { kind: ExprKind::Var(n.into()), span: e.span };
                let pair = Expr {
                    kind: ExprKind::App {
                        head: Box::new(var(heather_syntax::MUTATED_RECORD)),
                        args: vec![(**recv).clone(), call.clone()],
                        named: Vec::new(),
                        explicit: false,
                        goal_oriented: false,
                    },
                    span: e.span,
                };
                elab.infer_statement_expression(cx, &pair)
            }
        }
    })())
}

/// A written `let`'s value (a record `let`'s whole right side), kept until
/// its block is built. Every alias it bound shares `spliced`.
pub(crate) struct LetValue {
    term: Rc<Term>,
    ty: Rc<Type>,
    level: Level,
    spliced: Rc<AtomicBool>,
}

impl LetValue {
    pub(crate) fn new(term: Rc<Term>, ty: Type, level: Level) -> Self {
        LetValue {
            term,
            ty: Rc::new(ty),
            level,
            spliced: Rc::new(AtomicBool::new(false)),
        }
    }

    /// The alias a written `let x = v;` binds at `depth`, sharing this
    /// value's record of being spliced.
    pub(crate) fn alias(&self, name: String, depth: usize, skel: Option<Rc<Skel>>) -> Alias {
        Alias {
            name,
            depth,
            term: Rc::clone(&self.term),
            ty: (*self.ty).clone(),
            level: self.level.clone(),
            skel,
            spliced: Some(Rc::clone(&self.spliced)),
            shifted: Default::default(),
        }
    }

    /// `body`, of `body_type` at `body_level` in `cx`, the context the values
    /// were bound in, with every value no use spliced discarded around it as
    /// `(λ _: T. λ b: B. b)(v)(body)` — outermost first, so the redexes read
    /// in the order the `let`s were written. The block's type is unchanged:
    /// the discarding function is the identity on `B` once `v` is given.
    ///
    /// Each value, its type and `body` stay at the block's own depth: only
    /// `B` goes under the discarding binder, once for the whole block
    /// ([`Discard`]). Wrapping as `(λ _: T. body)(v)` instead put the rest
    /// of the block one binder deeper per value, so `k` unused proofs about
    /// a shared chain shifted the body `k` times and handed the gate the
    /// chain at `k` depths (`issues/discarded-let-values-nest-binders.md`).
    pub(crate) fn discard_around(
        elab: &impl StatementElab,
        cx: &Cx,
        values: Vec<LetValue>,
        body: Term,
        body_type: &Type,
        body_level: &Level,
    ) -> Term {
        let unused: Vec<LetValue> = values
            .into_iter()
            .filter(|value| !value.spliced.load(Ordering::Relaxed))
            .collect();
        if unused.is_empty() {
            return body;
        }
        let discard = Discard::new(elab, cx, body_type, body_level);
        unused.into_iter().rev().fold(body, |body, value| discard.around(elab, cx, value, body))
    }
}

/// What every discarding redex of one block shares: the block's type `B`
/// and the identity on it under the discarded value's binder, built once so
/// that each redex holds the same nodes.
struct Discard {
    level: Level,
    /// `B`, as an annotation slot.
    ty: Rc<Type>,
    /// `B` under one binder: the codomain of `app(…; b: B. B↑)`.
    ty_under: Rc<Type>,
    /// `λ b: B↑. b`, under the discarded value's binder.
    identity: Rc<Term>,
    /// Its type there, `Π(b: B↑). B↑↑`.
    identity_ty: Rc<Type>,
}

impl Discard {
    fn new(elab: &impl StatementElab, cx: &Cx, body_type: &Type, body_level: &Level) -> Self {
        let ty = elab.annotation(cx, body_type);
        let ty_under = Rc::new(ty.shift_local(1));
        let identity_ty = Rc::new(Type::Pi {
            dom_level: body_level.clone(),
            cod_level: body_level.clone(),
            dom: Rc::clone(&ty_under),
            cod: Rc::new(ty.shift_local(2)),
        });
        let identity = Rc::new(Term::Lam {
            dom_level: body_level.clone(),
            cod_level: body_level.clone(),
            dom: Rc::clone(&ty_under),
            body: Rc::new(Term::Var(LocalVar(0))),
        });
        Discard { level: body_level.clone(), ty: Rc::new(ty), ty_under, identity, identity_ty }
    }

    /// `app(app(λ(_: T). λ(b: B↑). b; v); body)`, both applications in the
    /// kernel's annotated form ([`HaveValue::redex`]). `Π(b: B↑). B↑↑` has
    /// level `l_B ⊔ l_B`, which is `l_B`.
    fn around(&self, elab: &impl StatementElab, cx: &Cx, value: LetValue, body: Term) -> Term {
        let keep = HaveValue {
            term: value.term,
            ty: Rc::new(elab.annotation(cx, &value.ty)),
            level: value.level,
        }
        .redex_shared(Rc::clone(&self.identity), Rc::clone(&self.identity_ty), self.level.clone());
        Term::App {
            fun: Rc::new(keep),
            dom_level: self.level.clone(),
            cod_level: self.level.clone(),
            dom: Rc::clone(&self.ty),
            cod: Rc::clone(&self.ty_under),
            arg: Rc::new(body),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_block(
    elab: &impl BlockCheckingElab,
    cx: &Cx,
    block: &Block,
    expected: &Type,
    level: &Level,
    hint: Option<(&str, &str)>,
    skeleton: Option<&Skel>,
    capture_slots: bool,
) -> R<Term> {
    check_statements(
        elab,
        cx,
        &block.stmts,
        &block.result,
        expected,
        level,
        hint,
        skeleton,
        capture_slots,
    )
}

/// [`check_block`] over a suffix of a block's statements. At a `have` the
/// rest is checked under the new binder against the expected type weakened
/// past it, which keeps the block checking-transparent
/// (docs/language/have-design.md §4).
#[allow(clippy::too_many_arguments)]
fn check_statements(
    elab: &impl BlockCheckingElab,
    cx: &Cx,
    statements: &[Stmt],
    result: &Expr,
    expected: &Type,
    level: &Level,
    hint: Option<(&str, &str)>,
    skeleton: Option<&Skel>,
    capture_slots: bool,
) -> R<Term> {
    let (cx, values, rest) = elaborate(elab, cx, statements)?;
    let body = match rest.split_first() {
        None => elab.check_block_result(
            &cx,
            result,
            expected,
            level,
            hint,
            skeleton,
            capture_slots,
        )?,
        Some((have, rest)) => {
            let (inner, value) = elaborate_have(elab, &cx, have)?;
            let body_type = expected.shift_local(1);
            let body = check_statements(
                elab,
                &inner,
                rest,
                result,
                &body_type,
                level,
                hint,
                skeleton,
                capture_slots,
            )?;
            value.redex(body, body_type, level.clone())
        }
    };
    Ok(LetValue::discard_around(elab, &cx, values, body, expected, level))
}

pub(crate) fn infer_block(
    elab: &impl StatementElab,
    cx: &Cx,
    block: &Block,
) -> R<(Term, Type, Level)> {
    infer_statements(elab, cx, &block.stmts, &block.result)
}

/// [`infer_block`] over a suffix of a block's statements. At a `have` the
/// rest is inferred under the new binder, and the block's type is the rest's
/// with the value substituted back in (docs/language/have-design.md §4).
fn infer_statements(
    elab: &impl StatementElab,
    cx: &Cx,
    statements: &[Stmt],
    result: &Expr,
) -> R<(Term, Type, Level)> {
    let (cx, values, rest) = elaborate(elab, cx, statements)?;
    let (body, ty, level) = match rest.split_first() {
        None => elab.infer_statement_expression(&cx, result)?,
        Some((have, rest)) => {
            let (inner, value) = elaborate_have(elab, &cx, have)?;
            let (body, body_type, body_level) = infer_statements(elab, &inner, rest, result)?;
            let ty = body_type
                .apply_local(&LocalSubst::id(&cx.gamma).extended(Rc::clone(&value.term)));
            (value.redex(body, body_type, body_level.clone()), ty, body_level)
        }
    };
    Ok((LetValue::discard_around(elab, &cx, values, body, &ty, &level), ty, level))
}

/// A `have`'s elaborated value, ready to be applied to the rest of its block.
struct HaveValue {
    term: Rc<Term>,
    ty: Rc<Type>,
    level: Level,
}

impl HaveValue {
    /// `app(λ(x: T). body; l_T, l_B; x: T. B; v)` — the kernel's annotated
    /// application, not `AppAt`: the unannotated form infers its function,
    /// and a λ whose body only checks does not infer.
    fn redex(self, body: Term, body_type: Type, body_level: Level) -> Term {
        self.redex_shared(Rc::new(body), Rc::new(body_type), body_level)
    }

    /// [`Self::redex`] over a body and type already shared.
    fn redex_shared(self, body: Rc<Term>, body_type: Rc<Type>, body_level: Level) -> Term {
        Term::App {
            fun: Rc::new(Term::Lam {
                dom_level: self.level.clone(),
                cod_level: body_level.clone(),
                dom: Rc::clone(&self.ty),
                body,
            }),
            dom_level: self.level,
            cod_level: body_level,
            dom: self.ty,
            cod: body_type,
            arg: self.term,
        }
    }
}

/// Elaborate `have x = e;` in `cx`: its value exactly as a `let`'s, and the
/// context the rest of the block sees, where `x` is a binder and not an
/// alias.
fn elaborate_have(elab: &impl StatementElab, cx: &Cx, have: &Stmt) -> R<(Cx, HaveValue)> {
    let Stmt::Let { name, ty: annotation, expr, opaque: true, .. } = have else {
        unreachable!("`elaborate` stops only at a `have`")
    };
    let (term, ty, level, skeleton) = let_value(elab, cx, annotation.as_ref(), expr)?;
    let mut inner = cx.clone();
    if let Some(annotation) = annotation
        && let Some(dictionary) = elab.dictionary_alias(name, annotation)
    {
        inner.dicts.push(Rc::new(dictionary));
    }
    inner.push_skel(name.clone(), ty.clone(), level.clone(), skeleton);
    Ok((
        inner,
        HaveValue {
            term: Rc::new(term),
            ty: Rc::new(ty),
            level,
        },
    ))
}

fn elaborate_let(
    elab: &impl StatementElab,
    cx: &mut Cx,
    name: &str,
    annotation: Option<&Ty>,
    expression: &Expr,
) -> R<Option<LetValue>> {
    if annotation.is_none()
        && let Some(splice) = renamed(cx, expression)
    {
        // `let y = x;`, which `match` desugaring writes for every pattern
        // variable: a local is well-typed by construction and an alias's
        // value is its own `let`'s, so there is nothing of `y`'s to check.
        // A use of `y` is a use of `x`'s value, so it records `x`'s splice.
        let ExprKind::Var(name_read) = &expression.kind else { unreachable!() };
        let (term, ty, level) = elab.read_local(cx, name_read, expression.span)?;
        cx.aliases.push(Rc::new(Alias {
            skel: None,
            name: name.to_string(),
            depth: cx.names.len(),
            term: Rc::new(term),
            ty,
            level,
            spliced: splice,
            shifted: Default::default(),
        }));
        return Ok(None);
    }
    let (term, ty, level, skeleton) = let_value(elab, cx, annotation, expression)?;
    if let Some(annotation) = annotation
        && let Some(dictionary) = elab.dictionary_alias(name, annotation)
    {
        cx.dicts.push(Rc::new(dictionary));
    }
    let value = LetValue::new(Rc::new(term), ty, level);
    cx.aliases.push(Rc::new(value.alias(name.to_string(), cx.names.len(), skeleton)));
    Ok(Some(value))
}

/// When `expression` is a bare name of a local or an alias in scope, the
/// splice record a use of it should set: the alias's own, or none for a
/// local. Shadowing as `resolve` decides it: an alias bound after a local of
/// the same name hides it.
fn renamed(cx: &Cx, expression: &Expr) -> Option<Option<Rc<AtomicBool>>> {
    let ExprKind::Var(name) = &expression.kind else { return None };
    let local = cx.names.lookup(name);
    let alias = cx.aliases.iter_inner().find(|a| a.name == *name);
    match (local, alias) {
        (Some(pos), Some(a)) if a.depth <= pos => Some(None),
        (_, Some(a)) => Some(a.spliced.clone()),
        (Some(_), None) => Some(None),
        (None, None) => None,
    }
}

/// A `let` or `have` right-hand side: checked against its annotation, or
/// inferred, with a λ's written marks harvested into the skeleton.
fn let_value(
    elab: &impl StatementElab,
    cx: &Cx,
    annotation: Option<&Ty>,
    expression: &Expr,
) -> R<(Term, Type, Level, Option<Rc<Skel>>)> {
    Ok(match annotation {
        Some(annotation) => {
            let (ty, level) = elab.lower_let_annotation(cx, annotation)?;
            let skeleton = skel_of_ty(annotation);
            let term = elab.check_let_value(cx, expression, &ty, &level, skeleton.as_deref())?;
            (term, ty, level, skeleton)
        }
        None => {
            let (term, ty, level, skeleton) = match &expression.kind {
                ExprKind::Lam { binders, body } => {
                    let inferred = elab.infer_let_lambda(cx, binders, body)?;
                    (
                        inferred.0,
                        inferred.1,
                        inferred.2,
                        skel_of_lam_binders(binders),
                    )
                }
                _ => {
                    let inferred = elab.infer_statement_expression(cx, expression)?;
                    (inferred.0, inferred.1, inferred.2, None)
                }
            };
            (term, ty, level, skeleton)
        }
    })
}

fn elaborate_record_let(
    elab: &impl StatementElab,
    cx: &mut Cx,
    fields: &[heather_syntax::RecordPatField],
    expression: &Expr,
    span: Span,
) -> R<LetValue> {
    let (term, record_type, record_level) = elab.infer_statement_expression(cx, expression)?;
    let whole = LetValue::new(Rc::new(term), record_type.clone(), record_level);
    let value = Rc::clone(&whole.term);

    // Positional `let ⟨p1, p2, …⟩ = e;` patterns
    // (issues/conjunction-facts-read-by-counting.md).
    if let Some(first) = fields.first()
        && first.name.starts_with(heather_syntax::POSITIONAL_FIELD_PREFIX)
    {
        let pats: Vec<&Pat> = if first.name == heather_syntax::POSITIONAL_EMPTY {
            Vec::new()
        } else {
            fields.iter().map(|f| &f.pat).collect()
        };
        bind_positional_fields(elab, cx, &whole.spliced, value, &record_type, &pats, span)?;
        return Ok(whole);
    }

    let Some(record) = elab.record_for_destructuring(cx, &record_type, span) else {
        return err("a `let { … }` pattern needs a record on the right", span);
    };
    let mut selected = vec![None; record.ctors[0].fields.len()];
    for field in fields {
        let Some(index) = record.field_index(&field.name) else {
            return err(
                format!("`{}` has no field `{}`", record.name, field.name),
                field.span,
            );
        };
        if selected[index].replace(field).is_some() {
            return err(
                format!(
                    "field `{}` appears twice in this record pattern",
                    field.name
                ),
                field.span,
            );
        }
    }

    // A dependent record's declaration order is semantic; written pattern
    // order is presentation only.
    for (index, field) in selected.into_iter().enumerate() {
        let Some(field) = field else { continue };
        if matches!(&field.pat, Pat::Var { name, .. } if name == "_") {
            continue;
        }
        let (term, ty, level) = elab.project_destructured_field(
            cx,
            &record,
            &record_type,
            Rc::clone(&value),
            index,
            field.pat.span(),
        )?;
        bind_record_pat(
            elab,
            cx,
            &whole.spliced,
            Rc::new(term),
            &ty,
            level,
            skel_of_ty(&record.ctors[0].fields[index].1),
            &field.pat,
        )?;
    }
    Ok(whole)
}

/// Bind one irrefutable pattern (`name`, `_`, or nested `⟨…⟩`) against a
/// projected record field, sharing `whole_spliced` with the root `LetValue`.
#[allow(clippy::too_many_arguments)]
fn bind_record_pat(
    elab: &impl StatementElab,
    cx: &mut Cx,
    whole_spliced: &Rc<AtomicBool>,
    value: Rc<Term>,
    ty: &Type,
    level: Level,
    skel: Option<Rc<Skel>>,
    pat: &Pat,
) -> R<()> {
    match pat {
        Pat::Var { name, .. } => {
            if name == "_" {
                return Ok(());
            }
            cx.aliases.push(Rc::new(Alias {
                spliced: Some(Rc::clone(whole_spliced)),
                skel,
                name: name.clone(),
                depth: cx.names.len(),
                term: value,
                ty: ty.clone(),
                level,
                shifted: Default::default(),
            }));
            Ok(())
        }
        Pat::Ctor { name, args, span } if name == heather_syntax::ANON_CTOR_ONLY => {
            let pats: Vec<&Pat> = args.iter().collect();
            bind_positional_fields(elab, cx, whole_spliced, value, ty, &pats, *span)
        }
        _ => err(
            "a record `let` field is irrefutable: use a name, `_`, or nested `⟨…⟩`; \
             use `match` or `if let` for a constructor pattern",
            pat.span(),
        ),
    }
}

/// Bind positional patterns `pats` against `value : record_type`.
/// When `pats.len() > n_fields` and `n_fields >= 2`, the final field is peeled
/// recursively as a right-nested record (`let ⟨a, b, c⟩ = e;` on `A ∧ B ∧ C`
/// or `∃ x, P(x) ∧ Q(x)`).
fn bind_positional_fields(
    elab: &impl StatementElab,
    cx: &mut Cx,
    whole_spliced: &Rc<AtomicBool>,
    value: Rc<Term>,
    record_type: &Type,
    pats: &[&Pat],
    span: Span,
) -> R<()> {
    let Some(record) = elab.record_for_destructuring(cx, record_type, span) else {
        return err("a `let ⟨…⟩` pattern needs a record type on the right", span);
    };
    let n_fields = record.ctors[0].fields.len();
    if pats.len() == n_fields {
        for (index, pat) in pats.iter().enumerate() {
            if matches!(pat, Pat::Var { name, .. } if name == "_") {
                continue;
            }
            let (term, ty, level) = elab.project_destructured_field(
                cx,
                &record,
                record_type,
                Rc::clone(&value),
                index,
                pat.span(),
            )?;
            bind_record_pat(
                elab,
                cx,
                whole_spliced,
                Rc::new(term),
                &ty,
                level,
                skel_of_ty(&record.ctors[0].fields[index].1),
                pat,
            )?;
        }
        return Ok(());
    }
    if pats.len() > n_fields && n_fields >= 2 {
        let last_idx = n_fields - 1;
        for (index, pat) in pats[..last_idx].iter().enumerate() {
            if matches!(pat, Pat::Var { name, .. } if name == "_") {
                continue;
            }
            let (term, ty, level) = elab.project_destructured_field(
                cx,
                &record,
                record_type,
                Rc::clone(&value),
                index,
                pat.span(),
            )?;
            bind_record_pat(
                elab,
                cx,
                whole_spliced,
                Rc::new(term),
                &ty,
                level,
                skel_of_ty(&record.ctors[0].fields[index].1),
                pat,
            )?;
        }
        let tail_pats = &pats[last_idx..];
        let tail_span = tail_pats[0].span().join(tail_pats[tail_pats.len() - 1].span());
        let (tail_term, tail_ty, _) = elab.project_destructured_field(
            cx,
            &record,
            record_type,
            Rc::clone(&value),
            last_idx,
            tail_span,
        )?;
        if elab.record_for_destructuring(cx, &tail_ty, tail_span).is_none() {
            return err(
                format!(
                    "`{}` has {} fields, not {} (and its last field is not a record that can absorb the remaining {} patterns)",
                    record.name,
                    n_fields,
                    pats.len(),
                    tail_pats.len()
                ),
                span,
            );
        }
        return bind_positional_fields(
            elab,
            cx,
            whole_spliced,
            Rc::new(tail_term),
            &tail_ty,
            tail_pats,
            tail_span,
        );
    }
    err(
        format!(
            "`{}` has {} field{}, but this `let ⟨…⟩` pattern gives {}",
            record.name,
            n_fields,
            if n_fields == 1 { "" } else { "s" },
            pats.len()
        ),
        span,
    )
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use heather_syntax::TyKind;

    const SPAN: Span = Span { start: 0, end: 1 };

    #[derive(Default)]
    struct Fake {
        lowered: Cell<usize>,
        checked: Cell<usize>,
        harvested: Cell<usize>,
    }

    impl StatementElab for Fake {
        fn lower_let_annotation(&self, _cx: &Cx, annotation: &Ty) -> R<(Type, Level)> {
            assert!(matches!(annotation.kind, TyKind::Nat));
            self.lowered.set(self.lowered.get() + 1);
            Ok((Type::Nat, Level::Zero))
        }

        fn check_let_value(
            &self,
            cx: &Cx,
            expression: &Expr,
            expected: &Type,
            level: &Level,
            _skeleton: Option<&Skel>,
        ) -> R<Term> {
            assert_eq!((expected, level), (&Type::Nat, &Level::Zero));
            let ExprKind::Var(name) = &expression.kind else {
                panic!("the fixture checks an alias reference");
            };
            assert!(cx.aliases.iter_inner().any(|alias| alias.name == *name));
            self.checked.set(self.checked.get() + 1);
            Ok(Term::Zero)
        }

        fn infer_statement_expression(
            &self,
            _cx: &Cx,
            expression: &Expr,
        ) -> R<(Term, Type, Level)> {
            assert!(matches!(expression.kind, ExprKind::Num(_)));
            Ok((Term::Zero, Type::Nat, Level::Zero))
        }

        fn read_local(&self, _cx: &Cx, _name: &str, _span: Span) -> R<(Term, Type, Level)> {
            Ok((Term::Zero, Type::Nat, Level::Zero))
        }

        fn annotation(&self, _cx: &Cx, ty: &Type) -> Type {
            ty.clone()
        }

        fn infer_let_lambda(
            &self,
            _cx: &Cx,
            _binders: &[LamBinder],
            _body: &Expr,
        ) -> R<(Term, Type, Level)> {
            self.harvested.set(self.harvested.get() + 1);
            Ok((Term::Zero, Type::Nat, Level::Zero))
        }

        fn dictionary_alias(&self, _name: &str, _annotation: &Ty) -> Option<DictBinder> {
            None
        }

        fn record_for_destructuring(
            &self,
            _cx: &Cx,
            _record_type: &Type,
            _span: Span,
        ) -> Option<Rc<Inductive>> {
            None
        }

        fn project_destructured_field(
            &self,
            _cx: &Cx,
            _record: &Inductive,
            _record_type: &Type,
            _value: Rc<Term>,
            _index: usize,
            _span: Span,
        ) -> R<(Term, Type, Level)> {
            unreachable!("the fixture has no records")
        }
    }

    #[test]
    fn statement_sequencing_and_lambda_harvest_need_no_elaborator() {
        let fake = Fake::default();
        let statements = vec![
            Stmt::Let {
                name: "x".into(),
                ty: None,
                expr: Expr {
                    kind: ExprKind::Num(1u64.into()),
                    span: SPAN,
                },
                span: SPAN,
                opaque: false,
            },
            Stmt::Let {
                name: "y".into(),
                ty: Some(Ty {
                    kind: TyKind::Nat,
                    span: SPAN,
                }),
                expr: Expr {
                    kind: ExprKind::Var("x".into()),
                    span: SPAN,
                },
                span: SPAN,
                opaque: false,
            },
            Stmt::Let {
                name: "f".into(),
                ty: None,
                expr: Expr {
                    kind: ExprKind::Lam {
                        binders: vec![LamBinder {
                            name: "A".into(),
                            ty: Some(Ty {
                                kind: TyKind::Nat,
                                span: SPAN,
                            }),
                            implicit: true,
                            span: SPAN,
                        }],
                        body: Box::new(Expr {
                            kind: ExprKind::Num(0u64.into()),
                            span: SPAN,
                        }),
                    },
                    span: SPAN,
                },
                span: SPAN,
                opaque: false,
            },
        ];

        let (cx, _, rest) = elaborate(&fake, &Cx::empty(), &statements).unwrap();
        assert!(rest.is_empty());
        assert_eq!(
            cx.aliases
                .iter()
                .map(|alias| alias.name.as_str())
                .collect::<Vec<_>>(),
            ["x", "y", "f"]
        );
        assert!(cx.aliases[2].skel.is_some());
        assert_eq!(
            (fake.lowered.get(), fake.checked.get(), fake.harvested.get()),
            (1, 1, 1)
        );
    }

    /// The alias pass stops at a `have` and hands back the statements from it
    /// on, since only the caller holding the block's result can scope the
    /// binder over the rest (docs/language/have-design.md §5).
    #[test]
    fn the_alias_pass_stops_at_the_first_have() {
        let number = |name: &str, opaque| Stmt::Let {
            name: name.into(),
            ty: None,
            expr: Expr {
                kind: ExprKind::Num(1u64.into()),
                span: SPAN,
            },
            span: SPAN,
            opaque,
        };
        let statements = vec![number("a", false), number("h", true), number("b", false)];
        let (cx, _, rest) = elaborate(&Fake::default(), &Cx::empty(), &statements).unwrap();
        assert_eq!(cx.aliases.len(), 1);
        assert_eq!(rest.len(), 2);
        assert!(matches!(&rest[0], Stmt::Let { name, opaque: true, .. } if name == "h"));
    }

    #[test]
    fn program_statements_refuse_meta_let_code_locally() {
        let statement = Stmt::LetCode {
            name: "code".into(),
            expr: Expr {
                kind: ExprKind::Num(0u64.into()),
                span: SPAN,
            },
            span: SPAN,
        };
        assert!(elaborate(&Fake::default(), &Cx::empty(), &[statement]).is_err());
    }
}
