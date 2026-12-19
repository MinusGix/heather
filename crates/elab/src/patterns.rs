//! Deep patterns and the `_` arm — the pattern-matrix preprocessing
//! (`docs/language/matching/nested-match-patterns-design.md`).
//!
//! This module is the mechanization of that document and is meant to be read
//! against it; the section numbers in the comments are its.
//!
//! The doctrine, in one line: **nothing here builds a kernel term.** The pass
//! rewrites surface arms into surface arms, and every lowering below it —
//! `elab_match_nat`, `elab_match_fin`, `elab_match_data`, `elab_match_wf`,
//! `elab_match_indexed`, `elab_match_iwf` — is called with exactly the arm
//! shape it accepted before this existed (§1). The one thing that is not pure
//! surface is the *sharing* device of §5, which elaborates one body early and
//! parks it in an [`Alias`]; that too is machinery the elaborator already had.
//!
//! The pass is **idempotent** and its fast path is "no arm is `_` and no
//! binder is a constructor pattern", which is every `match` written before
//! this round (§9).

use heather_kernel::rc::Rc;

use heather_kernel::level::Level;
use heather_kernel::term::{LocalVar, Term, Type};
use heather_syntax::{
    ANON_CTOR_LEFT, ANON_CTOR_ONLY, ANON_CTOR_RIGHT, Arm, Block, Expr, ExprKind, MatchForm, Pat,
    Span, Stmt,
};

use crate::inductive::{FieldKind, decoded};
use crate::{Alias, Cx, Elaborator, R, err};
use crate::indexed::IndexedFamilies;
use crate::iwf_family::IwfFamily;

/// One row of the matrix: a pattern per column, the body it selects, and the
/// pattern variables the columns it has already been specialized *past* bound
/// (§3.2 — those become `let` aliases at the leaf).
#[derive(Clone)]
struct Row {
    pats: Vec<Pat>,
    /// Index into the arm list, which is also the identity of the body: two
    /// leaves carrying the same `body` are two copies of one arm (§5).
    body: usize,
    /// `(user name, column variable)`, innermost last.
    binds: Vec<(String, String)>,
    span: Span,
}

fn is_qualified_arm(a: &Arm) -> bool {
    !a.default && a.ctor.contains("::")
}

fn is_anonymous_ctor(name: &str) -> bool {
    matches!(name, ANON_CTOR_ONLY | ANON_CTOR_LEFT | ANON_CTOR_RIGHT)
}

/// A constructor written with a qualifier — `m::C` (module), `T::C` (type),
/// `m::T::C` — read against the scrutinee's own inductive `ind`: its bare
/// name when the qualified spelling names a constructor of `ind`, else `None`.
/// The bare name is what every lowering and the pattern matrix compare
/// against, so a qualified arm left as written would group with nothing and,
/// beside a `_`, silently never match
/// (issues/qualified-constructor-pattern-never-matches.md).
fn qualified_ctor_name<'a>(el: &Elaborator, ind: &'a crate::inductive::Inductive, written: &str) -> Option<&'a str> {
    let (qual, base) = written.rsplit_once("::")?;
    let ctor = ind.ctors.iter().find(|c| c.name == base)?;
    if qual == ind.name {
        return Some(ctor.name.as_str());
    }
    let (found, k) = el.lookup_ctor(written)?;
    (found.name == ind.name && found.ctors[k].name == base).then_some(ctor.name.as_str())
}

/// The bare constructor name a written pattern head stands for at `ind`:
/// an anonymous `⟨…⟩` sentinel or a qualified spelling resolved, any other
/// name unchanged.
fn written_ctor_name<'a>(el: &Elaborator, ind: &'a crate::inductive::Inductive, written: &'a str) -> &'a str {
    anonymous_ctor_name(ind, written)
        .or_else(|| qualified_ctor_name(el, ind, written))
        .unwrap_or(written)
}

fn anonymous_ctor_name<'a>(ind: &'a crate::inductive::Inductive, written: &str) -> Option<&'a str> {
    let index = match written {
        ANON_CTOR_ONLY if ind.ctors.len() == 1 => 0,
        ANON_CTOR_LEFT if ind.ctors.len() == 2 => 0,
        ANON_CTOR_RIGHT if ind.ctors.len() == 2 => 1,
        _ => return None,
    };
    Some(ind.ctors[index].name.as_str())
}

/// The type evidence attached to one pattern-matrix column. A stored field
/// type may depend on the fields before it, so the context travels with the
/// type rather than being reconstructed from a surface name later.
#[derive(Clone)]
struct PatCol {
    cx: Cx,
    ty: Type,
    lvl: Level,
}

/// The mutable state of one compilation: the fresh-name counter and the leaf
/// census that §5 needs.
struct Compile {
    next: usize,
    /// The number this compilation's first placeholder takes ([`slot`]). A
    /// shared body is parked in an alias under its placeholder's name (§5.2),
    /// and this pass runs again on every level it emits (§9) with that alias
    /// in scope, so an inner run that counted from zero would park its own
    /// shared body under the outer run's name and every reference to the
    /// outer body below it would read the inner one: an arm would silently
    /// get another arm's body
    /// (issues/shared-arm-body-shadowed-by-inner-level.md). Each run starts
    /// past every placeholder in scope, as the column names do.
    base: usize,
    /// The form the *written* match was spelled as, carried so that a
    /// generated inner level names it rather than saying `match` at a block
    /// whose text says `split` (issues/diagnostics-name-the-written-form.md).
    /// A generated level has no spelling of its own — it stands for a pattern
    /// column — so the one it inherits is the only honest answer available.
    form: MatchForm,
    /// Whether the arms being compiled are a generated level's (§7.1 of
    /// `docs/elaborator/diagnostic-warnings-design.md`): ours, not the writer's, so an
    /// unreachable one is not their problem to hear about.
    generated: bool,
    /// How many leaves each arm's body reached.
    uses: Vec<usize>,
    /// Whether each arm ever bound a pattern variable at a leaf. A row that
    /// binds nothing means the same term wherever it lands, which is §5.1's
    /// condition 1.
    binding: Vec<bool>,
    /// The `_` arm each arm was expanded from, when it is one of
    /// [`Patterns::rebind_default`]'s: reported as that `_`, once, and only
    /// when none of its expansions is reached.
    synthetic: Vec<Option<Arm>>,
}

impl Compile {
    fn fresh(&mut self) -> String {
        let n = self.next;
        self.next += 1;
        format!("#p{n}")
    }
}

/// What to say about an arm that reached no leaf, given the arms *before* it —
/// which are the only ones that can have shadowed it, first match being the
/// rule (§3.3).
///
/// The two shapes are the two the redundancy issue lists, and they want
/// different advice: a `_` that covers nothing is a spelling the writer can
/// simply drop, while a shadowed constructor arm usually means one of the
/// earlier patterns is wider than its author thought.
fn unreachable_msg(a: &Arm, before: &[Arm], form: MatchForm) -> String {
    let kw = form.keyword();
    if a.default {
        return format!(
            "this `_` arm can never be reached: the arms above it already cover every \
             constructor, so it stands for nothing. Deleting it does not change what \
             this `{kw}` means"
        );
    }
    let shadowed_by_same = before.iter().any(|b| b.ctor == a.ctor);
    format!(
        "this `{}` arm can never be reached: {} already matches every value it does, and \
         first match wins (docs/language/matching/nested-match-patterns-design.md §3.3), so its body is \
         never run — and never checked",
        a.ctor,
        if shadowed_by_same {
            format!("an earlier `{}` arm", a.ctor)
        } else {
            format!("an earlier arm of this `{kw}`")
        }
    )
}

/// The placeholder a leaf carries until §5 decides between sharing and
/// copying. Unspellable, so it can only ever refer to what this module put
/// there. `number` is the arm's index past its compilation's
/// [`Compile::base`].
fn slot(number: usize) -> String {
    format!("#arm{number}")
}

/// The number of a placeholder's name, [`slot`]'s inverse.
fn slot_number(name: &str) -> Option<usize> {
    name.strip_prefix("#arm").and_then(|d| d.parse::<usize>().ok())
}

/// Pattern elaboration's part of the elaborator.
pub(crate) struct Patterns<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for Patterns<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl Patterns<'_> {
    /// §9. Rewrite a `match`'s arms so that every binder is a plain name and
    /// no arm is `_`. Returns `None` when there was nothing to do — the common
    /// case, and the one that must stay free.
    ///
    /// The returned [`Cx`] differs from the argument only in `aliases`: it is
    /// `Γ`-identical, so a caller may use it for the arms and the original for
    /// anything scoped before the match without either being wrong.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_arms(
        &self,
        cx: &Cx,
        form: MatchForm,
        // Whether the pattern compiler built the node these arms came from.
        // Read only to decide whether an unreachable arm is worth reporting
        // (`docs/elaborator/diagnostic-warnings-design.md` §7.1).
        generated: bool,
        arms: &[Arm],
        scrut_t: &Term,
        scrut_ty: &Type,
        scrut_lvl: &Level,
        result: &Type,
        independent: bool,
        mlvl: &Level,
        span: Span,
    ) -> R<Option<(Cx, Vec<Arm>)>> {
        let had_anonymous = arms.iter().any(|a| is_anonymous_ctor(&a.ctor) || is_qualified_arm(a));
        let arms = self.resolve_written_arms(cx, arms, scrut_ty, span)?;
        let arms = arms.as_slice();
        let has_named = arms.iter().any(|a| a.binders.iter().any(Pat::has_named));
        // The fast path, and the reason the pass may be called from three
        // entry points without anyone costing it (§9). A bare identifier is
        // classified against its own column type, not the global constructor
        // table: two visible constructors of one name must not turn it into a
        // binder (issues/deep-pattern-ctor-needs-column-type.md).
        // Each arm's columns are read once, for the refusal, the fast path
        // and the reclassification below (normalizing named patterns keeps
        // the arms' order and puts each arm's binders in declaration order,
        // which is how its columns are indexed).
        let arm_cols: Vec<Option<Vec<PatCol>>> = arms
            .iter()
            .map(|a| self.pattern_fields_at(cx, scrut_ty, scrut_lvl, &a.ctor, span))
            .collect();
        for (a, cols) in arms.iter().zip(&arm_cols) {
            if !a.default {
                self.check_classifiable(&a.binders, cols.as_deref())?;
            }
        }
        let has_deep = arms.iter().zip(&arm_cols).any(|(a, cols)| {
            a.binders
                .iter()
                .enumerate()
                .any(|(j, p)| self.pat_is_deep_at(p, cols.as_ref().and_then(|cs| cs.get(j))))
        });
        if !had_anonymous && !has_named && !arms.iter().any(|a| a.default) && !has_deep {
            return Ok(None);
        }
        self.check_default_arms(arms, span)?;
        let arms = if has_named {
            self.normalize_named_arms(cx, arms, scrut_ty, span)?
        } else {
            arms.to_vec()
        };
        // §3.5: a sub-pattern identifier that names a constructor *of its
        // column type* is that constructor. Done before anything else, so
        // `is_deep` below sees the reclassified shape.
        let arms: Vec<Arm> = arms
            .iter()
            .zip(&arm_cols)
            .map(|(a, cols)| Arm {
                binders: {
                    a.binders
                        .iter()
                        .enumerate()
                        .map(|(j, p)| self.reclassify_at(p, cols.as_ref().and_then(|cs| cs.get(j))))
                        .collect()
                },
                ..a.clone()
            })
            .collect();
        let (arms, synthetic) = match independent {
            true => { let n = arms.len(); (arms, vec![None; n]) }
            false => self.rebind_default(cx, arms, scrut_t, scrut_ty, span),
        };
        let deep = arms.iter().any(|a| a.binders.iter().any(|p| p.is_deep()));
        if deep {
            self.check_deep_allowed(cx, form, &arms, scrut_t, scrut_ty, span)?;
        }
        let (rows, ctors) = self.matrix(cx, &arms, scrut_ty, span)?;
        // The generated column names must shadow *nothing*: a leaf deep in the
        // tree refers to a column bound several levels above it, and this pass
        // runs again on every level it emits (§9), so a per-call counter
        // starting at zero would have the inner run rebind the outer run's
        // names. Start past everything in scope and everything the arms
        // already mention, which is exactly the set a generated name could
        // collide with.
        let mut next = 0;
        let mut bump = |n: &str| {
            if let Some(k) = n.strip_prefix("#p").and_then(|d| d.parse::<usize>().ok()) {
                next = next.max(k + 1);
            }
        };
        cx.names.iter().for_each(|n| bump(n));
        cx.aliases.iter().for_each(|a| bump(&a.name));
        for a in &arms {
            pat_names(&a.binders, &mut bump);
        }
        // The same for the placeholders: an enclosing run's shared bodies are
        // aliases in scope here, and this run's must not take their names.
        let base = cx.aliases.iter().filter_map(|a| slot_number(&a.name)).map(|k| k + 1).max().unwrap_or(0);
        let mut st = Compile {
            form,
            generated,
            next,
            base,
            uses: vec![0; arms.len()],
            binding: vec![false; arms.len()],
            synthetic,
        };
        let out = self.emit_top(&mut st, &arms, rows, ctors, span)?;
        self.settle(cx, &arms, out, &st, result, independent, mlvl)
            .map(Some)
    }

    /// A `_` arm over a variable scrutinee sees that variable as the
    /// constructor it stands for (issues/wildcard-arm-sees-its-constructor.md,
    /// docs/language/matching/nested-match-patterns-design.md §4.1). A written
    /// arm gets this by spelling the constructor again; `_` cannot, so it is
    /// expanded here into one arm per constructor it can reach, each binding
    /// the fields under names the source cannot spell and opening with
    /// `let s: TypeOf(s) = C(fields);`. The annotation is elaborated before
    /// the `let` binds, so it is the scrutinee's own type, and checking the
    /// constructor there fills the type's parameters.
    ///
    /// Only where the motive depends on the scrutinee: there each arm's goal
    /// is its constructor's, while a non-dependent `_ => s` already has the
    /// type it needs, and keeps the shared body and the value it returns
    /// (a `runtime fn` returns `s`, not a rebuilt copy). A hypothesis about
    /// the scrutinee that the arm reads makes the motive dependent, since it
    /// is generalized into it. Only when the `_` body names the scrutinee (a
    /// body that does not means the same term either way, and keeps the old
    /// expansion byte for byte),
    /// over a declared inductive that is not an indexed family (where the
    /// constructor's indices are not the variable's), and never for a body
    /// with a `?goal`, which copying would raise more than once. The other
    /// arms are returned unchanged; the second vector is
    /// [`Compile::synthetic`].
    fn rebind_default(&self, cx: &Cx, arms: Vec<Arm>, scrut_t: &Term, scrut_ty: &Type, span: Span) -> (Vec<Arm>, Vec<Option<Arm>>) {
        let plain = |arms: Vec<Arm>| {
            let n = arms.len();
            (arms, vec![None; n])
        };
        let Some(d) = arms.iter().position(|a| a.default) else { return plain(arms) };
        let Some(name) = scrutinee_name(cx, scrut_t) else { return plain(arms) };
        let mut named = false;
        crate::surface::walk_expr(&arms[d].body, &mut |e| {
            if matches!(&e.kind, ExprKind::Var(n) if *n == name) {
                named = true;
            }
        });
        if !named || IwfFamily(self).iwf_of_at(cx, scrut_ty).is_some() || IndexedFamilies(self).indexed_of_at(cx, scrut_ty).is_some() {
            return plain(arms);
        }
        let Ok(head) = self.whnf(cx, scrut_ty, span) else { return plain(arms) };
        let Some(ind) = self.tag_of(&head) else { return plain(arms) };
        // The constructors no earlier arm names get an arm each. One that
        // only deep arms name keeps the plain `_`: its fields reach the arm
        // as columns of a generated inner `match`, and those are not rebound
        // to that match's constructors, so `C(fields)` would not be what the
        // goal was refined to.
        let named = |c: &str| arms[..d].iter().any(|a| a.ctor == c);
        let covered = |c: &str| arms[..d].iter().any(|a| a.ctor == c && !a.binders.iter().any(Pat::is_deep));
        let reach: Vec<&crate::inductive::Ctor> = ind.ctors.iter().filter(|c| !named(&c.name)).collect();
        let partial = ind.ctors.iter().any(|c| named(&c.name) && !covered(&c.name));
        if reach.is_empty() || (reach.len() + partial as usize > 1 && crate::count_holes_expr(&arms[d].body) > 0) {
            return plain(arms);
        }
        let unnamed: Vec<&str> = reach.iter().map(|c| c.name.as_str()).collect();
        let dflt = arms[d].clone();
        let sp = dflt.span;
        let var = |n: &str| Expr { kind: ExprKind::Var(n.to_string()), span: sp };
        let mut out: Vec<Arm> = arms[..d].to_vec();
        let mut synthetic = vec![None; d];
        for c in reach {
            // §4's `sole` naming, kept: the one constructor no arm names
            // binds its fields as `__else_…`, which `known` reads.
            let fields: Vec<String> = (0..c.fields.len())
                .map(|j| match unnamed.len() == 1 {
                    true => format!("__else_{}_{j}", sp.start),
                    false => format!("#w{}_{j}", sp.start),
                })
                .collect();
            let built = match fields.is_empty() {
                true => var(&c.name),
                false => Expr {
                    kind: ExprKind::App {
                        head: Box::new(var(&c.name)),
                        args: fields.iter().map(|f| var(f)).collect(),
                        named: vec![],
                        explicit: false,
                        goal_oriented: false,
                    },
                    span: sp,
                },
            };
            let rebind = Stmt::Let {
                name: name.clone(),
                ty: Some(heather_syntax::Ty { kind: heather_syntax::TyKind::TypeOf(Box::new(var(&name))), span: sp }),
                expr: built,
                span: sp,
                opaque: false,
            };
            out.push(Arm {
                ctor: c.name.clone(),
                default: false,
                binders: fields.iter().map(|f| Pat::Var { name: f.clone(), span: sp }).collect(),
                body: Expr {
                    kind: ExprKind::Block(Box::new(Block { stmts: vec![rebind], result: Box::new(dflt.body.clone()), ons: vec![], span: dflt.body.span })),
                    span: dflt.body.span,
                },
                span: sp,
            });
            synthetic.push(Some(dflt.clone()));
        }
        if partial {
            out.push(dflt.clone());
            synthetic.push(Some(dflt));
        }
        (out, synthetic)
    }

    // -- validation (§4, §6, §7) --------------------------------------------

    /// §4: at most one `_`, and it is last. First-match semantics (§3.3) would
    /// otherwise make every following arm dead, silently.
    fn check_default_arms(&self, arms: &[Arm], _span: Span) -> R<()> {
        let mut seen: Option<&Arm> = None;
        for a in arms {
            if let Some(prev) = seen {
                return err(
                    format!(
                        "a `_` arm must be the last arm: `{}` after it can never be \
                         reached, because `_` already stands for every constructor \
                         with no arm of its own",
                        if a.default { "_" } else { a.ctor.as_str() }
                    ),
                    prev.span,
                );
            }
            if a.default {
                seen = Some(a);
            }
        }
        Ok(())
    }

    /// §6 and §7 — the two places a deep pattern is refused, both because some
    /// *other* machinery reads the binder this feature would move.
    fn check_deep_allowed(
        &self,
        cx: &Cx,
        form: MatchForm,
        arms: &[Arm],
        scrut_t: &Term,
        scrut_ty: &Type,
        span: Span,
    ) -> R<()> {
        // §6: the termination guard matches a self-call's argument against
        // this level's binder, and a deep pattern moves it one level down.
        // The trigger is a self-call *in an arm*, not merely a match on a
        // parameter: the guard is only ever read by `elab_self_call`, so a
        // declaration that does not call itself here has nothing to lose. The
        // scan is a sound over-approximation — a mention of the name that is
        // not a call still refuses, and there is no such mention that
        // elaborates (a bare self-reference is already an error). A case
        // split inside the recursion (`recursion::guard_param`) hands its
        // arms the enclosing guard, so its patterns may be deep. The scan is
        // the self-call walk (`surface::walk_expr`), which enters blocks and
        // nested matches: the positivity scan `inductive::expr_mentions`
        // answers "yes" for any block, which refused every `if let` with a
        // deep pattern on a parameter, since its branches are blocks.
        if let Some(dec) = crate::recursion::guard_param(cx, scrut_t, arms)
            && let Some(s) = cx.selfref.as_ref()
            && arms
                .iter()
                .any(|a| {
                    crate::measure::mentions(&a.body, &s.name)
                        || (s.written_name != s.name
                            && crate::measure::mentions(&a.body, &s.written_name))
                })
        {
            return err(
                format!(
                    "a deep pattern is not available in this `{}`: it descends on \
                     `{}`, a parameter of `{}`, so its arm binders are what the \
                     termination guard matches a recursive call's argument against. \
                     Match the field in a nested `match` inside the arm instead \
                     (docs/language/matching/nested-match-patterns-design.md \u{a7}6)",
                    form.keyword(),
                    s.params[dec].0,
                    s.name
                ),
                span,
            );
        }
        // §7: an index field's binder is not a value binder — it is aliased to
        // a component of the index pattern, and the guard's `rebind` reads it.
        let fam = IwfFamily(self)
            .iwf_of_at(cx, scrut_ty)
            .map(|(i, _)| i)
            .or_else(|| IndexedFamilies(self).indexed_of_at(cx, scrut_ty).map(|(i, _)| i));
        let Some(ind) = fam else { return Ok(()) };
        for a in arms {
            let Some(i) = crate::inductive::arm_ctor_index(&ind, &a.ctor) else {
                continue;
            };
            for (k, p) in a.binders.iter().enumerate() {
                if p.is_deep() && matches!(ind.ctors[i].kind.get(k), Some(FieldKind::IndexVar)) {
                    return err(
                        format!(
                            "a deep pattern is not available at field {k} of `{}`: `{}` \
                             is an indexed family, and that binder is the arm's *index* \
                             pattern variable rather than a value — it is determined by \
                             the scrutinee's index, so there is nothing here to case on \
                             (docs/language/matching/nested-match-patterns-design.md \u{a7}7)",
                            a.ctor, ind.name
                        ),
                        p.span(),
                    );
                }
            }
        }
        Ok(())
    }

    // -- the matrix (§3.3) ---------------------------------------------------

    /// The initial rows, plus the constructor set when one is needed.
    ///
    /// The set is needed exactly when a `_` arm is present (§4): that is the
    /// one question the pattern compiler cannot defer to the level below,
    /// because the level below is what it would have to *build*.
    #[allow(clippy::type_complexity)]
    fn matrix(
        &self,
        cx: &Cx,
        arms: &[Arm],
        scrut_ty: &Type,
        span: Span,
    ) -> R<(Vec<(usize, Row)>, Option<Vec<(String, usize)>>)> {
        let mut rows = Vec::new();
        for (i, a) in arms.iter().enumerate() {
            if a.default {
                continue;
            }
            rows.push((
                i,
                Row {
                    pats: a.binders.clone(),
                    body: i,
                    binds: vec![],
                    span: a.span,
                },
            ));
        }
        if !arms.iter().any(|a| a.default) {
            return Ok((rows, None));
        }
        let Some(ctors) = self.ctors_at(cx, scrut_ty, span) else {
            return err(
                "a `_` arm needs the scrutinee's type to have a known set of \
                 constructors, and this one does not — there is nothing to expand it \
                 to. Write the arms out",
                span,
            );
        };
        Ok((rows, Some(ctors)))
    }

    /// The top level: group the rows by their arm's constructor, and emit one
    /// arm per constructor (§3.3). The `_` row, if there is one, joins *every*
    /// group as an all-wildcard row and supplies the constructors that have no
    /// group at all — which is §4's expansion, done in the same step.
    fn emit_top(
        &self,
        st: &mut Compile,
        arms: &[Arm],
        rows: Vec<(usize, Row)>,
        ctors: Option<Vec<(String, usize)>>,
        span: Span,
    ) -> R<Vec<Arm>> {
        let dflt = arms.iter().position(|a| a.default);
        // Constructor order: the declaration's when we have it (so the `_`
        // expansion is deterministic), the source's otherwise.
        let mut order: Vec<String> = Vec::new();
        if let Some(cs) = &ctors {
            order.extend(cs.iter().map(|(n, _)| n.clone()));
            // A row whose constructor is not in the expansion would join no
            // group and vanish, and the `_` would take its values without a
            // word (issues/qualified-constructor-pattern-never-matches.md).
            if let Some((i, _)) = rows.iter().find(|(i, _)| !order.contains(&arms[*i].ctor)) {
                let written = &arms[*i].ctor;
                let hint = match written.rsplit_once("::") {
                    Some((_, base)) if order.iter().any(|n| n == base) => {
                        format!(". Write the bare `{base}`")
                    }
                    _ => String::new(),
                };
                return err(
                    format!(
                        "`{written}` is not a constructor of this `{}`'s scrutinee type, whose \
                         constructors are {}{hint}",
                        st.form.keyword(),
                        order.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
                    ),
                    arms[*i].span,
                );
            }
        } else {
            for (i, _) in &rows {
                if !order.contains(&arms[*i].ctor) {
                    order.push(arms[*i].ctor.clone());
                }
            }
        }
        // The one constructor the `_` row stands for alone, when there is
        // one (an `if let`'s `else` on a two-constructor type): its fields
        // are bound, under names the source cannot spell, so a tactic or
        // `known` in the arm reads why the other arms did not match
        // (docs/language/when-design.md §5, §10). Anywhere else `_` binds nothing.
        let sole = match (&ctors, dflt) {
            (Some(cs), Some(_)) => {
                let mut uncovered = cs.iter().map(|(n, _)| n).filter(|n| !rows.iter().any(|(i, _)| arms[*i].ctor == **n));
                match (uncovered.next(), uncovered.next()) {
                    (Some(n), None) => Some(n.clone()),
                    _ => None,
                }
            }
            _ => None,
        };
        let mut out = Vec::new();
        for name in order {
            let group: Vec<&Row> = rows
                .iter()
                .filter(|(i, _)| arms[*i].ctor == name)
                .map(|(_, r)| r)
                .collect();
            // The arity: the declared one when known, else what the arms
            // agree on. A disagreement is the ordinary arity error, raised by
            // the lowering below once the true arity is in hand — except that
            // the columns have to line up *here*, so a disagreement inside a
            // group is caught here too.
            let arity = match &ctors {
                Some(cs) => cs.iter().find(|(n, _)| *n == name).map(|(_, k)| *k),
                None => None,
            };
            let arity = match arity {
                Some(k) => k,
                None => group.first().map(|r| r.pats.len()).unwrap_or(0),
            };
            for r in &group {
                if r.pats.len() != arity && ctors.is_some() {
                    return err(
                        format!("`{name}` binds {arity} field(s), found {}", r.pats.len()),
                        r.span,
                    );
                }
            }
            let mut sub: Vec<Row> = group.iter().map(|r| (*r).clone()).collect();
            if let Some(d) = dflt {
                let field = |j: usize| match sole.as_deref() == Some(name.as_str()) {
                    true => Pat::Var { name: format!("__else_{}_{j}", arms[d].span.start), span },
                    false => wild(span),
                };
                sub.push(Row {
                    pats: (0..arity).map(field).collect(),
                    body: d,
                    binds: vec![],
                    span: arms[d].span,
                });
            }
            if sub.is_empty() {
                // No arm and no `_`: the missing-arm error belongs to the
                // lowering, which knows the family's name.
                continue;
            }
            // Preserve the pre-feature output exactly when there is nothing to
            // compile: one row, all binders plain. This is what keeps a
            // `match` that only gained a `_` arm byte-identical to the one
            // that spells its arms out.
            // First match (§3.3): if the *first* row's patterns are all
            // variables it wins at every leaf below this constructor, so the
            // rows behind it are unreachable here and there is nothing to
            // compile. This is also what keeps a `match` that only gained a
            // `_` arm emitting byte-identically to one that spells its arms
            // out.
            let flat = !sub[0].pats.iter().any(|p| p.is_deep());
            let (binders, body) = if flat {
                let r = &sub[0];
                st.uses[r.body] += 1;
                if r.pats.iter().any(|p| p.name() != "_") {
                    st.binding[r.body] = true;
                }
                (r.pats.clone(), placeholder(st.base + r.body, arms[r.body].body.span))
            } else {
                let cols: Vec<String> = (0..arity).map(|_| st.fresh()).collect();
                let body = self.compile(st, arms, &cols, sub, span)?;
                let binders = cols
                    .iter()
                    .map(|c| Pat::Var {
                        name: c.clone(),
                        span,
                    })
                    .collect();
                (binders, body)
            };
            // The arm's span is its *first* source row's, so an arity or
            // duplicate diagnostic still lands where the user wrote it.
            let aspan = group.first().map(|r| r.span).unwrap_or(span);
            out.push(Arm {
                ctor: name,
                default: false,
                binders,
                body,
                span: aspan,
            });
        }
        Ok(out)
    }

    /// The matrix recursion (§3.3): pick the leftmost column some row does not
    /// have a variable at, `match` on it, and recurse. A column with no
    /// constructor pattern anywhere is never split, which is what makes the
    /// emitted nesting the one the pattern reads like.
    fn compile(
        &self,
        st: &mut Compile,
        arms: &[Arm],
        cols: &[String],
        rows: Vec<Row>,
        span: Span,
    ) -> R<Expr> {
        let col = cols
            .iter()
            .enumerate()
            .position(|(j, _)| rows.iter().any(|r| r.pats[j].is_deep()));
        let Some(j) = col else {
            // A leaf: first match wins (§3.3).
            let r = &rows[0];
            return Ok(self.leaf(st, arms, cols, r));
        };
        // Group by the constructor at column `j`, in source order; every
        // variable row joins every group *and* forms the `_` branch.
        let mut order: Vec<String> = Vec::new();
        for r in &rows {
            if let Pat::Ctor { name, .. } = &r.pats[j] {
                if !order.contains(name) {
                    order.push(name.clone());
                }
            }
        }
        let mut out: Vec<Arm> = Vec::new();
        for name in &order {
            let arity = rows
                .iter()
                .find_map(|r| match &r.pats[j] {
                    Pat::Ctor { name: n, args, .. } if n == name => Some(args.len()),
                    _ => None,
                })
                .expect("the name came from a row");
            let sub_cols: Vec<String> = (0..arity).map(|_| st.fresh()).collect();
            let mut cols2 = cols.to_vec();
            cols2.splice(j..j + 1, sub_cols.iter().cloned());
            let mut sub: Vec<Row> = Vec::new();
            for r in &rows {
                match &r.pats[j] {
                    Pat::Ctor { name: n, args, .. } if n == name => {
                        if args.len() != arity {
                            return err(
                                format!(
                                    "`{name}` binds {arity} field(s) in an earlier \
                                     pattern of this `{}`, found {}",
                                    st.form.keyword(),
                                    args.len()
                                ),
                                r.pats[j].span(),
                            );
                        }
                        let mut r2 = r.clone();
                        r2.pats.splice(j..j + 1, args.iter().cloned());
                        sub.push(r2);
                    }
                    Pat::Ctor { .. } => {}
                    Pat::Var { name: v, .. } => {
                        let mut r2 = r.clone();
                        if v != "_" {
                            r2.binds.push((v.clone(), cols[j].clone()));
                        }
                        r2.pats.splice(j..j + 1, (0..arity).map(|_| wild(r.span)));
                        sub.push(r2);
                    }
                    Pat::Named { .. } | Pat::Rest { .. } => {
                        unreachable!("named patterns are normalized first")
                    }
                }
            }
            let body = self.compile(st, arms, &cols2, sub, span)?;
            out.push(Arm {
                ctor: name.clone(),
                default: false,
                binders: sub_cols
                    .iter()
                    .map(|c| Pat::Var {
                        name: c.clone(),
                        span,
                    })
                    .collect(),
                body,
                span,
            });
        }
        // The `_` branch carries the variable rows only — they are the rows
        // that match a constructor with no group, and they do not bind that
        // constructor's fields, which is exactly right: they never named them.
        let fallthrough: Vec<Row> = rows
            .iter()
            .filter(|r| !r.pats[j].is_deep())
            .map(|r| {
                let mut r2 = r.clone();
                if let Pat::Var { name: v, .. } = &r.pats[j]
                    && v != "_"
                {
                    r2.binds.push((v.clone(), cols[j].clone()));
                }
                r2.pats.remove(j);
                r2
            })
            .collect();
        if !fallthrough.is_empty() {
            let mut cols2 = cols.to_vec();
            cols2.remove(j);
            let body = self.compile(st, arms, &cols2, fallthrough, span)?;
            out.push(Arm {
                ctor: "_".to_string(),
                default: true,
                binders: vec![],
                body,
                span,
            });
        }
        Ok(Expr {
            kind: ExprKind::Match {
                form: st.form,
                // §7.1: our level, our arms.
                generated: true,
                scrut: Box::new(Expr {
                    kind: ExprKind::Var(cols[j].clone()),
                    span,
                }),
                eqbind: None,
                motive: None,
                arms: out,
                test: None,
            },
            // The whole match's span: a missing-arm error inside a *generated*
            // level has nowhere better to point (§3.4).
            span,
        })
    }

    /// A leaf: the row's body, wrapped in the `let` aliases that bind its
    /// pattern variables to the columns they came from (§3.2). An alias is
    /// inlined at each use, so this costs nothing in the emitted term.
    fn leaf(&self, st: &mut Compile, arms: &[Arm], cols: &[String], r: &Row) -> Expr {
        let span = arms[r.body].body.span;
        st.uses[r.body] += 1;
        let mut stmts: Vec<Stmt> = Vec::new();
        for (name, col) in &r.binds {
            stmts.push(let_alias(name, col, span));
        }
        for (j, p) in r.pats.iter().enumerate() {
            if p.name() != "_" {
                stmts.push(let_alias(p.name(), &cols[j], span));
            }
        }
        if stmts.is_empty() {
            return placeholder(st.base + r.body, span);
        }
        st.binding[r.body] = true;
        Expr {
            kind: ExprKind::Block(Box::new(Block {
                stmts,
                result: Box::new(placeholder(st.base + r.body, span)),
                ons: vec![],
                span,
            })),
            span,
        }
    }

    // -- §5: sharing, or copying -------------------------------------------

    /// Replace every placeholder with the arm body it stands for, sharing the
    /// ones that landed in more than one leaf when §5.1 allows.
    #[allow(clippy::too_many_arguments)]
    fn settle(
        &self,
        cx: &Cx,
        arms: &[Arm],
        out: Vec<Arm>,
        st: &Compile,
        result: &Type,
        independent: bool,
        mlvl: &Level,
    ) -> R<(Cx, Vec<Arm>)> {
        let mut cx2 = cx.clone();
        let mut bodies: Vec<Option<Expr>> = vec![None; arms.len()];
        for (i, a) in arms.iter().enumerate() {
            match st.uses[i] {
                // No leaf: nothing this arm matches is left by the arms above
                // it, so its body is never elaborated and never runs. That
                // silence was deliberate and is the redundancy half of
                // issues/match-arm-redundancy-warning.md; with a warning
                // channel it can finally be *said*
                // (docs/elaborator/diagnostic-warnings-design.md §7). The census is the
                // one §5 already computes for sharing — reachability is not a
                // new analysis, it is this number being zero.
                0 if st.synthetic[i].is_some() => {
                    let from = st.synthetic[i].as_ref().unwrap();
                    let last = (i + 1..arms.len()).all(|k| st.synthetic[k].as_ref().is_none_or(|f| f.span != from.span));
                    let reached = (0..arms.len())
                        .any(|k| st.uses[k] > 0 && st.synthetic[k].as_ref().is_some_and(|f| f.span == from.span));
                    // A `_` arm's message names no earlier arm, so it needs none.
                    if last && !reached && !st.generated {
                        self.emit_lint(crate::Lint::UnreachableMatchArm, unreachable_msg(from, &[], st.form), from.span);
                    }
                }
                0 => {
                    if !st.generated {
                        self.emit_lint(
                            crate::Lint::UnreachableMatchArm,
                            unreachable_msg(a, &arms[..i], st.form),
                            a.span,
                        );
                    }
                }
                1 => bodies[i] = Some(a.body.clone()),
                n => {
                    if independent && !st.binding[i] {
                        // §5.2: elaborate once, park it in an alias, and let
                        // alias resolution do the per-arm weakening.
                        let t = self.elab_check(&cx2, &a.body, result, mlvl)?;
                        cx2.aliases.push(Rc::new(Alias {
                            skel: None,
                            name: slot(st.base + i),
                            depth: cx2.names.len(),
                            term: Rc::new(t),
                            ty: result.clone(),
                            level: mlvl.clone(),
                            spliced: None,
                            shifted: Default::default(),
                        }));
                        // The placeholder already *is* a reference to it.
                        continue;
                    }
                    if crate::count_holes_expr(&a.body) > 0 {
                        return err(
                            format!(
                                "this arm's body is used by {n} of the compiled arms, and \
                                 it contains a `?goal`, which cannot be elaborated more \
                                 than once. {} Write the arms out, or move the goal \
                                 outside the `match` \
                                 (docs/language/matching/nested-match-patterns-design.md \u{a7}10.3)",
                                if independent {
                                    "It is copied because it binds pattern variables, \
                                     which mean different things in different arms."
                                } else {
                                    "It is copied because the motive mentions the \
                                     scrutinee, so the arms have different types."
                                }
                            ),
                            a.body.span,
                        );
                    }
                    bodies[i] = Some(a.body.clone());
                }
            }
        }
        let out = out.into_iter().map(|a| fill_arm(a, st.base, &bodies)).collect();
        Ok((cx2, out))
    }

    // -- helpers -------------------------------------------------------------

    /// §3.5. The parser cannot know whether a bare identifier is a nullary
    /// constructor. The column type can: it names exactly one declaration,
    /// even when the written constructor name is ambiguous in the surrounding
    /// module scope.
    fn reclassify_at(&self, p: &Pat, col: Option<&PatCol>) -> Pat {
        match p {
            Pat::Var { name, span }
                if col.is_some_and(|c| {
                    self.pattern_fields_at(&c.cx, &c.ty, &c.lvl, name, *span)
                        .is_some()
                }) =>
            {
                Pat::Ctor {
                    name: name.clone(),
                    args: vec![],
                    span: *span,
                }
            }
            Pat::Var { .. } => p.clone(),
            Pat::Ctor { name, args, span } => {
                let resolved = col
                    .and_then(|c| self.inductive_at(&c.cx, &c.ty, *span))
                    .map(|ind| written_ctor_name(self, &ind, name).to_owned())
                    .unwrap_or_else(|| name.clone());
                Pat::Ctor {
                    name: resolved.clone(),
                    args: {
                        let cols = col.and_then(|c| {
                            self.pattern_fields_at(&c.cx, &c.ty, &c.lvl, &resolved, *span)
                        });
                        args.iter()
                            .enumerate()
                            .map(|(j, a)| {
                                self.reclassify_at(a, cols.as_ref().and_then(|cs| cs.get(j)))
                            })
                            .collect()
                    },
                    span: *span,
                }
            }
            Pat::Named { field, pat, span } => Pat::Named {
                field: field.clone(),
                pat: Box::new(self.reclassify_at(pat, col)),
                span: *span,
            },
            Pat::Rest { .. } => p.clone(),
        }
    }

    /// §3.5's other half: a bare identifier is classified against its
    /// column's type, and where that type cannot be read there is no
    /// classification to make. Reading the identifier as a binder then is a
    /// guess, and a wrong one is silent: `Cons(c, Nil)` matches every
    /// non-empty list. So a constructor's name in a column of unknown type
    /// is refused (issues/deep-pattern-ctor-unknown-column-type.md). A
    /// name that is no visible nullary constructor is a binder, as always.
    fn check_classifiable(&self, pats: &[Pat], cols: Option<&[PatCol]>) -> R<()> {
        for (j, p) in pats.iter().enumerate() {
            match p {
                Pat::Var { name, span } if cols.is_none() => {
                    // Only a constructor can make this a pattern. An unrestricted
                    // probe would demand a later theorem named like a binder,
                    // creating a cycle when it uses the function being checked.
                    if let Some(key) = crate::name_lookup::NameLookup(self).key_of_kinds(name, &[crate::names::NameKind::Ctor])
                        && let Some((ind, k)) = self.types.constructor(&key)
                        && ind.ctors[*k].fields.is_empty()
                    {
                        return err(
                            format!(
                                "`{name}` is a constructor of `{}`, but the type of the field it is \
                                 written at is not known here, so it cannot be told from a variable \
                                 named `{name}`, which would match anything. Give the scrutinee its \
                                 type where it is bound, or match this field in a `match` of its own \
                                 inside the arm",
                                ind.name
                            ),
                            *span,
                        );
                    }
                }
                Pat::Var { .. } => {}
                Pat::Ctor { name, args, span } => {
                    let sub = cols
                        .and_then(|cs| cs.get(j))
                        .and_then(|c| self.pattern_fields_at(&c.cx, &c.ty, &c.lvl, name, *span));
                    self.check_classifiable(args, sub.as_deref())?;
                }
                // A named pattern's column is found once its siblings are
                // back in declaration order; `reclassify_at` reads it then.
                Pat::Named { .. } | Pat::Rest { .. } => {}
            }
        }
        Ok(())
    }

    fn pat_is_deep_at(&self, p: &Pat, col: Option<&PatCol>) -> bool {
        match p {
            Pat::Ctor { .. } => true,
            Pat::Var { name, span } => col.is_some_and(|c| {
                self.pattern_fields_at(&c.cx, &c.ty, &c.lvl, name, *span)
                    .is_some()
            }),
            Pat::Named { pat, .. } => self.pat_is_deep_at(pat, col),
            Pat::Rest { .. } => false,
        }
    }

    /// The actual types of constructor fields at one instantiated scrutinee
    /// type. Payloads are read from the lowering's Sigma spine, so a field
    /// declared as `A` at `Outer<Inner>` is seen here as `Inner`, not as the
    /// stored surface variable. Plain recursive children have the scrutinee's
    /// own type. This is the same information the arm lowerings project when
    /// the generated inner match is elaborated.
    fn pattern_fields_at(
        &self,
        cx: &Cx,
        ty: &Type,
        lvl: &Level,
        ctor_name: &str,
        span: Span,
    ) -> Option<Vec<PatCol>> {
        if let Type::Fin { len } = &*decoded(ty) {
            let len_w = self.whnf_tm(cx, len, span).ok()?;
            let pred = match crate::inductive::nat_head(&len_w) {
                crate::inductive::NatHead::Zero => return None,
                crate::inductive::NatHead::Succ(k) => k,
                crate::inductive::NatHead::Neutral => return None,
            };
            return match ctor_name {
                "FZ" => Some(vec![]),
                "FS" => Some(vec![PatCol {
                    cx: cx.clone(),
                    ty: Type::Fin { len: pred },
                    lvl: Level::Zero,
                }]),
                _ => None,
            };
        }
        let head = self.whnf(cx, ty, span).ok()?;
        if matches!(head, Type::Nat) {
            return match ctor_name {
                "Zero" => Some(vec![]),
                "Succ" => Some(vec![PatCol {
                    cx: cx.clone(),
                    ty: Type::Nat,
                    lvl: Level::Zero,
                }]),
                _ => None,
            };
        }
        let ind = self.inductive_at(cx, ty, span)?;
        let ctor_name = written_ctor_name(self, &ind, ctor_name);
        let i = crate::inductive::arm_ctor_index(&ind, ctor_name)?;
        let ctor = &ind.ctors[i];
        // The type as written first: an indexed family's literal index
        // reduces the family away. Where the written type is not the
        // declaration's shape but reduces to it, the reduced one is read:
        // a type that arrived as an application of a carrier's argument
        // (`M(A)` solved to `List<Nat>` for a `let x <- t;` continuation)
        // is such a type, and without this its columns were unknown and a
        // nullary constructor in them a binder
        // (issues/deep-pattern-ctor-unknown-column-type.md).
        let spine = self
            .spine(ty, lvl, ind.ctors.len(), span)
            .or_else(|_| self.spine(&head, lvl, ind.ctors.len(), span))
            .ok()?;
        let mut pcx = cx.clone();
        let mut cur = (*spine.ctors[i].0).clone();
        let mut payloads = Vec::new();
        let mut first = true;
        loop {
            let Type::Sigma {
                fst_level,
                snd,
                fst,
                ..
            } = self.whnf(&pcx, &cur, span).ok()?
            else {
                break;
            };
            if !first {
                payloads.push(PatCol {
                    cx: pcx.clone(),
                    ty: (*fst).clone(),
                    lvl: fst_level.clone(),
                });
            }
            first = false;
            let next = snd.apply_local(
                &crate::embed(&pcx.gamma, 1).extended(Rc::new(Term::Var(LocalVar(0)))),
            );
            pcx.push(
                format!("#pat{}", pcx.names.len()),
                (*fst).clone(),
                fst_level,
            );
            cur = next;
        }
        if payloads.len() != ctor.payload().count() {
            return None;
        }
        let mut payloads = payloads.into_iter();
        let by = (pcx.names.len() - cx.names.len()) as u32;
        let unknown = || PatCol {
            cx: pcx.clone(),
            ty: Type::Ty(Level::Zero),
            lvl: Level::succ(Level::Zero),
        };
        let fields = ctor
            .kind
            .iter()
            .map(|kind| match kind {
                FieldKind::Payload => payloads.next(),
                FieldKind::Plain => Some(PatCol {
                    cx: pcx.clone(),
                    ty: ty.shift_local(by),
                    lvl: lvl.clone(),
                }),
                // A container is a primitive Vec and an IndexVar is supplied
                // by the family eliminator. Neither has declared constructors
                // for a deep surface pattern to select here; retain an
                // explicitly constructor-less column so sibling payloads do
                // not lose their type evidence.
                FieldKind::Container { .. } | FieldKind::IndexVar | FieldKind::FnChild => {
                    Some(unknown())
                }
            })
            .collect::<Option<Vec<_>>>()?;
        Some(fields)
    }

    /// The written arm heads that are not yet bare constructor names — an
    /// anonymous `⟨…⟩` and a qualified `m::C` / `T::C` — resolved against the
    /// scrutinee's type. A qualified head that names no constructor of that
    /// type is refused here: left as written it would match nothing, and
    /// beside a `_` arm the `_` would silently take its values
    /// (issues/qualified-constructor-pattern-never-matches.md).
    fn resolve_written_arms(
        &self,
        cx: &Cx,
        arms: &[Arm],
        scrut_ty: &Type,
        span: Span,
    ) -> R<Vec<Arm>> {
        let anonymous = arms.iter().any(|a| is_anonymous_ctor(&a.ctor));
        if !anonymous && !arms.iter().any(is_qualified_arm) {
            return Ok(arms.to_vec());
        }
        let Some(ind) = self.inductive_at(cx, scrut_ty, span) else {
            if anonymous {
                return err(
                    "anonymous constructor patterns need an inductive or record scrutinee",
                    span,
                );
            }
            // `Nat`, `Fin` and the other built-in heads: their lowerings
            // refuse an unknown arm name by themselves, and the `_`
            // expansion refuses one it cannot place (`emit_top`).
            return Ok(arms.to_vec());
        };
        arms.iter()
            .map(|arm| {
                if is_qualified_arm(arm) {
                    let Some(name) = qualified_ctor_name(self, &ind, &arm.ctor) else {
                        let base = arm.ctor.rsplit_once("::").map_or(arm.ctor.as_str(), |(_, b)| b);
                        let hint = match ind.ctors.iter().any(|c| c.name == base) {
                            true => format!(
                                "; `{}` does name a constructor of `{}`, but `{}` does not \
                                 lead to it. Write the bare `{base}`",
                                base, ind.name, arm.ctor
                            ),
                            false => String::new(),
                        };
                        return err(
                            format!(
                                "`{}` is not a constructor of `{}`, the type of this `match`'s \
                                 scrutinee{hint}",
                                arm.ctor, ind.name
                            ),
                            arm.span,
                        );
                    };
                    return Ok(Arm { ctor: name.to_owned(), ..arm.clone() });
                }
                if !is_anonymous_ctor(&arm.ctor) {
                    return Ok(arm.clone());
                }
                let Some(name) = anonymous_ctor_name(&ind, &arm.ctor) else {
                    let want = if arm.ctor == ANON_CTOR_ONLY { 1 } else { 2 };
                    return err(
                        format!(
                            "this anonymous constructor pattern needs a type with {want} constructor(s), but `{}` has {}",
                            ind.name,
                            ind.ctors.len()
                        ),
                        arm.span,
                    );
                };
                Ok(Arm { ctor: name.to_owned(), ..arm.clone() })
            })
            .collect()
    }

    /// Restore declaration order for every `field := pattern` list before
    /// the positional pattern matrix sees it. Omitted named fields become
    /// `_`; the old positional path is returned unchanged apart from nested
    /// named patterns.
    fn normalize_named_arms(
        &self,
        cx: &Cx,
        arms: &[Arm],
        scrut_ty: &Type,
        span: Span,
    ) -> R<Vec<Arm>> {
        let ind = self.inductive_at(cx, scrut_ty, span);
        let mut out = Vec::with_capacity(arms.len());
        for arm in arms {
            if arm.default {
                out.push(arm.clone());
                continue;
            }
            let Some(ind) = ind.as_ref() else {
                if arm.binders.iter().any(Pat::has_named) {
                    return err(positional_only(&arm.ctor, &arm.binders), arm.span);
                }
                out.push(arm.clone());
                continue;
            };
            let Some(i) = crate::inductive::arm_ctor_index(ind, &arm.ctor) else {
                // Preserve the ordinary unknown-constructor diagnostic.
                out.push(arm.clone());
                continue;
            };
            let binders = self.normalize_pat_args(&arm.ctor, &arm.binders, &ind.ctors[i].fields)?;
            out.push(Arm {
                binders,
                ..arm.clone()
            });
        }
        Ok(out)
    }

    fn normalize_pat(&self, p: &Pat) -> R<Pat> {
        match p {
            Pat::Var { .. } => Ok(p.clone()),
            Pat::Named { .. } | Pat::Rest { .. } => {
                unreachable!("a named pattern or `..` is normalized with its siblings")
            }
            Pat::Ctor { name, args, span } => {
                let fields = self
                    .ctor_of(name)
                    .map(|(ind, i)| ind.ctors[i].fields.clone());
                let args = match fields {
                    Some(fields) => self.normalize_pat_args(name, args, &fields)?,
                    None if args.iter().any(Pat::has_named) => {
                        return err(positional_only(name, args), *span);
                    }
                    None => args
                        .iter()
                        .map(|a| self.normalize_pat(a))
                        .collect::<R<_>>()?,
                };
                Ok(Pat::Ctor {
                    name: name.clone(),
                    args,
                    span: *span,
                })
            }
        }
    }

    fn normalize_pat_args(
        &self,
        ctor: &str,
        args: &[Pat],
        fields: &[(Option<String>, heather_syntax::Ty)],
    ) -> R<Vec<Pat>> {
        // `..` first: a positional list becomes the full-arity list it
        // abbreviates, a named list just loses the marker (§5).
        let expanded;
        let args = if args.iter().any(|p| matches!(p, Pat::Rest { .. })) {
            expanded = Pat::expand_rest(args, fields.len()).or_else(|(msg, span)| {
                err(msg.replace("the constructor", &format!("`{ctor}`")), span)
            })?;
            &expanded[..]
        } else {
            args
        };
        let named = args.iter().any(|p| matches!(p, Pat::Named { .. }));
        if !named {
            return args.iter().map(|p| self.normalize_pat(p)).collect();
        }
        if args.iter().any(|p| !matches!(p, Pat::Named { .. })) {
            return err(
                format!(
                    "a `{ctor}` pattern cannot mix positional binders with `field := pattern`; use one form"
                ),
                args.iter()
                    .find(|p| !matches!(p, Pat::Named { .. }))
                    .unwrap()
                    .span(),
            );
        }
        if fields.iter().all(|(n, _)| n.is_none()) {
            return err(
                format!(
                    "`{ctor}` has positional-only pattern fields; write its binders by position"
                ),
                args[0].span(),
            );
        }
        let mut out: Vec<Pat> = fields.iter().map(|_| wild(args[0].span())).collect();
        let mut used = vec![false; fields.len()];
        for arg in args {
            let Pat::Named { field, pat, span } = arg else {
                unreachable!()
            };
            let Some(i) = fields.iter().position(|(n, _)| n.as_deref() == Some(field)) else {
                return err(format!("`{ctor}` has no field `{field}`"), *span);
            };
            if used[i] {
                return err(
                    format!("field `{field}` appears twice in this `{ctor}` pattern"),
                    *span,
                );
            }
            used[i] = true;
            out[i] = self.normalize_pat(pat)?;
        }
        Ok(out)
    }

    fn inductive_at(
        &self,
        cx: &Cx,
        ty: &Type,
        span: Span,
    ) -> Option<Rc<crate::inductive::Inductive>> {
        if let Some((ind, _)) = IwfFamily(self).iwf_of_at(cx, ty) {
            return Some(ind);
        }
        let head = self.whnf(cx, ty, span).ok()?;
        if !matches!(head, Type::Empty { .. })
            && let Some((ind, _)) = IndexedFamilies(self).indexed_of_at(cx, ty)
        {
            return Some(ind);
        }
        self.tag_of(&head)
    }

    /// §4: the scrutinee type's constructors and their arities, in declaration
    /// order. Mirrors [`Routes::elab_match`](crate::matching::Routes::elab_match)'s dispatch, and deliberately
    /// so: a `_` must expand to exactly the arms that dispatch will demand.
    fn ctors_at(&self, cx: &Cx, scrut_ty: &Type, span: Span) -> Option<Vec<(String, usize)>> {
        let named = |ind: &crate::inductive::Inductive| {
            ind.ctors
                .iter()
                .map(|c| (c.name.clone(), c.fields.len()))
                .collect::<Vec<_>>()
        };
        if let Some((ind, fam)) = IwfFamily(self).iwf_of_at(cx, scrut_ty) {
            // A mutual group's member: its own constructors, the only ones a
            // `match` on it has arms for (docs/inductives/mutual-inductive-design.md §4).
            if let Some(m) = (!ind.members.is_empty())
                .then(|| IwfFamily(self).iwf_member_at(cx, &ind, &fam.idx, span))
                .flatten()
            {
                return Some(
                    ind.members[m]
                        .ctors
                        .iter()
                        .map(|&k| (ind.ctors[k].name.clone(), ind.ctors[k].fields.len()))
                        .collect(),
                );
            }
            return Some(named(&ind));
        }
        let head = self.whnf(cx, scrut_ty, span).ok()?;
        if !matches!(head, Type::Empty { .. })
            && let Some((ind, _)) = IndexedFamilies(self).indexed_of_at(cx, scrut_ty)
        {
            return Some(named(&ind));
        }
        if let Some(ind) = self.tag_of(&head) {
            return Some(named(&ind));
        }
        if let Type::Fin { len } = &*decoded(scrut_ty) {
            let len_w = self.whnf_tm(cx, len, span).ok()?;
            return match crate::inductive::nat_head(&len_w) {
                crate::inductive::NatHead::Zero => Some(vec![]),
                crate::inductive::NatHead::Succ(_) => {
                    Some(vec![("FZ".into(), 0), ("FS".into(), 1)])
                }
                crate::inductive::NatHead::Neutral => None,
            };
        }
        match head {
            Type::Empty { .. } => Some(vec![]),
            Type::Nat => Some(vec![("Zero".into(), 0), ("Succ".into(), 1)]),
            _ => None,
        }
    }
}

/// The name a use of which, here, is the scrutinee: a local variable's own
/// name, or an alias of exactly that term (a field of an enclosing arm, which
/// the structural lowerings bind as a projection of the matched value). `None`
/// when the name is shadowed, or the source cannot spell it.
fn scrutinee_name(cx: &Cx, scrut_t: &Term) -> Option<String> {
    let n = cx.names.len();
    let spellable = |name: &str| name != "_" && !name.starts_with('#');
    // The alias a name resolves to, when it does: the latest of that name,
    // and only if no binder after it has the name too.
    let alias_of = |name: &str| {
        let alias = cx.aliases.iter().rev().find(|a| a.name == name)?;
        match cx.names.lookup(name) {
            Some(p) if p >= alias.depth => None,
            _ => Some(alias),
        }
    };
    if let Term::Var(LocalVar(i)) = scrut_t {
        let at = n.checked_sub(1 + *i as usize)?;
        let name = cx.names.get(at)?;
        if spellable(name) && cx.names.lookup(name) == Some(at) && alias_of(name).is_none_or(|a| a.depth <= at) {
            return Some(name.to_string());
        }
    }
    let alias = cx.aliases.iter().rev().find(|a| {
        spellable(&a.name) && a.depth <= n && a.at((n - a.depth) as u32).0 == *scrut_t
    })?;
    alias_of(&alias.name).is_some_and(|a| std::ptr::eq(&**a, &**alias)).then(|| alias.name.clone())
}

/// Every binder name written anywhere in a pattern list.
fn pat_names(ps: &[Pat], f: &mut impl FnMut(&str)) {
    for p in ps {
        match p {
            Pat::Var { name, .. } => f(name),
            Pat::Ctor { args, .. } => pat_names(args, f),
            Pat::Named { pat, .. } => pat_names(std::slice::from_ref(pat), f),
            Pat::Rest { .. } => {}
        }
    }
}

fn wild(span: Span) -> Pat {
    Pat::Var {
        name: "_".to_string(),
        span,
    }
}

fn placeholder(number: usize, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(slot(number)),
        span,
    }
}

fn let_alias(name: &str, col: &str, span: Span) -> Stmt {
    Stmt::Let {
        name: name.to_string(),
        ty: None,
        expr: Expr {
            kind: ExprKind::Var(col.to_string()),
            span,
        },
        span,
        opaque: false,
    }
}

/// Substitute the settled bodies for their placeholders, which are numbered
/// from `base`. Only the node shapes this module generates are walked — a
/// placeholder cannot occur anywhere else, since its name is unspellable. A
/// placeholder numbered below `base` is an enclosing compilation's shared
/// body and stays the reference to it.
fn fill_arm(a: Arm, base: usize, bodies: &[Option<Expr>]) -> Arm {
    Arm {
        body: fill(a.body, base, bodies),
        ..a
    }
}

fn fill(e: Expr, base: usize, bodies: &[Option<Expr>]) -> Expr {
    match e.kind {
        ExprKind::Var(ref n) => {
            let Some(i) = slot_number(n).and_then(|k| k.checked_sub(base)) else {
                return e;
            };
            match bodies.get(i).and_then(|b| b.clone()) {
                // `None` is the shared case: the alias is in scope and the
                // placeholder is already the reference to it.
                None => e,
                Some(b) => b,
            }
        }
        ExprKind::Block(b) => {
            let Block {
                stmts,
                result,
                ons,
                span,
            } = *b;
            Expr {
                kind: ExprKind::Block(Box::new(Block {
                    stmts,
                    result: Box::new(fill(*result, base, bodies)),
                    ons,
                    span,
                })),
                span: e.span,
            }
        }
        ExprKind::Match {
            form,
            generated,
            scrut,
            eqbind,
            motive,
            arms,
            test,
        } => Expr {
            kind: ExprKind::Match {
                form,
                generated,
                scrut,
                eqbind,
                motive,
                arms: arms.into_iter().map(|a| fill_arm(a, base, bodies)).collect(),
                test: test.clone(),
            },
            span: e.span,
        },
        _ => e,
    }
}

/// The refusal for a field-list form (`f := p` or `..`) at a constructor
/// whose fields this normalizer cannot see: a built-in `Nat`/`Fin`
/// constructor, or a scrutinee whose type is not a declared inductive.
fn positional_only(ctor: &str, args: &[Pat]) -> String {
    if args.iter().any(|p| matches!(p, Pat::Rest { .. }))
        && !args.iter().any(|p| matches!(p, Pat::Named { .. }))
    {
        format!("`..` needs `{ctor}`'s declared field list, which this pattern cannot see; write its binders by position")
    } else {
        format!("`{ctor}` has positional-only pattern fields; write its binders by position")
    }
}
