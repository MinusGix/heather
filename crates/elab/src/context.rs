//! The kernel local context and its parallel surface-level bindings.

use heather_kernel::rc::Rc;
use std::sync::Arc;
use std::cell::{OnceCell, RefCell};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::borrow::Cow;

use heather_kernel::level::Level;
use heather_kernel::term::{CtxEntry, LocalCtx, Term, Type};
use heather_syntax::{Expr, ExprKind, Ty};

use crate::recursion::{Guard, SelfRef};
use crate::spine::{Binders, Spine};
use crate::{R, Skel, quote};

/// Elaboration context: kernel Γ plus the parallel name list
/// (`names[j]` names `gamma.entries[j]`, outermost first).
///
/// Every per-binder column is a persistent [`Spine`] (or [`Binders`]), as Γ's
/// own entries are, so a clone, which every probe, retry and diagnostic takes,
/// is a handful of refcount bumps rather than a copy of every name
/// (issues/elab-cx-persistent-binders.md).
#[derive(Clone)]
pub(crate) struct Cx {
    /// One enclosing dot call's chain, shared by lookup and its cloned
    /// desugared argument. Only source dots are keyed, by span and by what
    /// they say: desugaring builds applications, but a surface generator
    /// that substitutes into an expression (`decreases` writes its measure
    /// at each call's arguments) leaves two different dots at one span.
    pub(crate) dot_receiver: Option<Rc<DotReceivers>>,
    /// Parallel to `gamma.entries`: each binder's written name and the
    /// implicitness skeleton of its *written* type, where it had one
    /// (docs/language/implicit-binders-design.md §3.1; [`Binders::skel`]). Maintained
    /// by [`Cx::push`] (defaulting the skeleton to `None`) and
    /// [`Cx::push_skel`] — one push path, so the two cannot desync. Nothing
    /// in a skeleton is subject to substitution or shifting (§3.2), so
    /// entries are never updated.
    pub(crate) names: Binders,
    pub(crate) gamma: LocalCtx,
    /// The declaration being elaborated, once its telescope is in scope.
    pub(crate) selfref: Option<Rc<SelfRef>>,
    /// Set inside a `Succ(k)` arm; `None` outside every such arm, where a
    /// self-call has no induction hypothesis to become.
    pub(crate) guard: Option<Rc<Guard>>,
    /// A `match` in checking position whose self-calls vary a parameter
    /// plans its generalization here for the route that builds the arms'
    /// guards (`generalize.rs`). Keyed by the `match`'s span, so it is inert
    /// for every other `match` it is cloned into.
    pub(crate) generalized: Option<Rc<crate::generalize::Generalization>>,
    /// `let` bindings in scope, outermost first. Not kernel binders: an alias
    /// is inlined at each use, so `Γ` is unchanged.
    pub(crate) aliases: Spine<Rc<Alias>>,
    /// Block-scoped `let instance` installations (`issues/scoped-instance-installation.md`),
    /// outermost first. Consulted before `derived_hit` and the ambient registry.
    pub(crate) scoped_instances: Spine<Rc<Alias>>,
    /// An `inductive`'s type parameters, while its field types are being
    /// lowered at an instantiation. Empty everywhere else: type parameters are
    /// monomorphized, so they never survive into a kernel term.
    pub(crate) tyvars: Spine<TyVar>,
    /// Earlier named fields of the `record` / `class` currently being lowered,
    /// as `(field_name, binder_pos)` (issues/class-body-receiver-dispatch.md).
    /// Empty outside a record field telescope.
    pub(crate) record_fields: Spine<(String, usize)>,
    /// Class dictionaries in scope, outermost first, **as written**
    /// (docs/language/classes/operation-indexed-classes-design.md §5, ladder step 2). A value
    /// index is never searched for; where it is not already ground it comes
    /// from a binder of the goal's class — or of a descendant — whose own index
    /// pins it, and that index is a surface expression valid in this very
    /// context. Empty for every declaration with no class binder, which is what
    /// keeps the whole mechanism off code that has nothing to do with classes.
    pub(crate) dicts: Spine<Rc<DictBinder>>,
    /// Index names that a *repeated* constraint left bound to nothing
    /// (`docs/language/classes/operation-indexed-classes-design.md` §5.2), with the refusal
    /// each one owes. Consulted only where the answer would otherwise have
    /// been "unbound name".
    pub(crate) index_ambiguity: Spine<(String, String)>,
    /// Operator symbols a constraint binder **installed**, as (symbol, the
    /// index binder's generated name) — the first rung of a symbol's
    /// resolution (docs/language/classes/operators-onto-classes-design.md §4, §5).
    ///
    /// `<A: Monoid(+)>` puts `("+", "#op+@0_0")` here for the whole
    /// declaration, signature and body alike, which is what makes
    /// `x + A.unit` in a *result type* the bound index rather than an ambient
    /// operator. Later entries shadow earlier ones. Empty for every
    /// declaration that names no symbol, which is every declaration written
    /// before this round.
    pub(crate) op_locals: Spine<(String, String)>,
    /// The meta-layer binder environment, present exactly while a `meta fn`'s
    /// body — or a quote payload inside it — elaborates
    /// (docs/metaprogramming/in-language-map-design.md §5). `None` everywhere else, which is
    /// what keeps the entire quotation machinery inert for ordinary code.
    pub(crate) meta: Option<Rc<quote::MetaEnv>>,
    /// Set while a **corecursive** body elaborates (docs/inductives/codata-elaborator-design.md
    /// §5): the definition's step and child types, which a checking position
    /// at either of them is elaborated against by `Elaborator::corec_check`.
    /// `None` everywhere else, which keeps the hook inert.
    pub(crate) corec: Option<Rc<crate::codata::CorecSite>>,
    /// Set while a **friend**'s body is re-elaborated over a corecursive
    /// definition's free carrier (docs/inductives/codata-elaborator-design.md §5.5):
    /// its codata arguments are nodes of that carrier, read by
    /// `Elaborator::friend_check`. `None` everywhere else.
    pub(crate) friend: Option<Rc<crate::codata::FriendMode>>,
    /// The codata type of the innermost `match` on codata, while its arms
    /// elaborate — only so an unguarded self-call there can say that codata
    /// has no structural order (docs/inductives/codata-elaborator-design.md §4).
    pub(crate) codata_match: Option<Arc<str>>,
    /// The `match`es on a parameter, inside the recursion, that were passed
    /// over as case splits (`recursion::guard_param`), each with the guard
    /// that stood through it — only so a self-call that descends neither can
    /// name every `match` it was checked against. Empty outside them.
    pub(crate) case_splits: Rc<Vec<(usize, Rc<crate::recursion::Guard>)>>,
    /// The enclosing matches whose arm equation is pending: in scope for the
    /// readers of hypotheses, not yet in Γ
    /// (docs/language/matching/dependent-match-compiler-design.md §4.3). A reader records the
    /// identities here as wanted, and a match whose arms then fail is
    /// elaborated again as its convoy. Empty outside every match.
    pub(crate) pending_eqs: Rc<Vec<u32>>,
    /// The test of each pending equation, with the context length it is
    /// scoped at: what a term in an arm may need carrying along
    /// (docs/language/matching/arm-readings-design.md §5).
    pub(crate) pending_tests: Rc<Vec<(u32, Term, usize)>>,
    /// Set while a motive-less `match` probes its arms for a constant motive
    /// (`matching::probe_arm_type`, docs/language/matching/dependent-match-compiler-design.md
    /// §6): an arm body checked against the probe's marker type is inferred
    /// instead, and its type recorded if it lives outside the arm.
    pub(crate) arm_type_probe: Option<Rc<crate::matching::ArmTypeProbe>>,
    /// The names an enclosing `match` bound as a refined copy of a
    /// hypothesis, or as its equation: each has a second reading
    /// (`readings.rs`, docs/language/matching/arm-readings-design.md).
    pub(crate) readings: Spine<Rc<crate::readings::Reading>>,
}

type ReceiverInference = OnceCell<R<(Term, Type, Level)>>;

pub(crate) struct DotReceivers {
    gamma: LocalCtx,
    aliases: Spine<Rc<Alias>>,
    inferred: RefCell<BTreeMap<(usize, usize, u64), Rc<ReceiverInference>>>,
}

/// A receiver's key: its span, and a fingerprint of the expression itself.
/// The span alone is not an identity: a generated copy of a source
/// expression keeps its spans, and `decreases` states its obligation with
/// the measure written twice, once at the call's arguments
/// (issues/decreases-self-call-in-method-receiver.md), so a dot in one
/// copy would be read as its twin in the other.
fn receiver_key(e: &Expr) -> (usize, usize, u64) {
    use std::hash::Hasher;
    struct Feed(std::collections::hash_map::DefaultHasher);
    impl std::fmt::Write for Feed {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            self.0.write(s.as_bytes());
            Ok(())
        }
    }
    let mut feed = Feed(std::collections::hash_map::DefaultHasher::new());
    let _ = std::fmt::write(&mut feed, format_args!("{e:?}"));
    (e.span.start, e.span.end, feed.0.finish())
}

impl DotReceivers {
    fn matches(&self, cx: &Cx) -> bool {
        cx.gamma == self.gamma && cx.aliases.len() == self.aliases.len()
            && (cx.aliases.ptr_eq(&self.aliases)
                || cx.aliases.iter_inner().zip(self.aliases.iter_inner()).all(|(a, b)| Rc::ptr_eq(a, b)))
    }

    pub(crate) fn inference(&self, cx: &Cx, e: &Expr) -> Option<Rc<ReceiverInference>> {
        if !matches!(e.kind, ExprKind::Dot { .. }) || !self.matches(cx) {
            return None;
        }
        // Most dots checked inside a chain are not its receivers: only a
        // span that was registered pays for the fingerprint.
        let span = (e.span.start, e.span.end);
        if !self.inferred.borrow().range((span.0, span.1, 0)..=(span.0, span.1, u64::MAX)).any(|_| true) {
            return None;
        }
        self.inferred.borrow().get(&receiver_key(e)).cloned()
    }

    fn register(&self, e: &Expr) {
        self.inferred.borrow_mut().entry(receiver_key(e))
            .or_insert_with(|| Rc::new(OnceCell::new()));
    }
}

/// One type parameter, bound to the type it is instantiated at
/// (`docs/inductives/inductive-tier0-lowering.md` §3.1).
///
/// `depth` is `names.len()` at the binding — the same device [`Alias`] uses,
/// and needed for the same reason. The instantiation is lowered in the
/// *ambient* context, and the constructor's field spine then pushes the
/// nominal tag and every earlier field on top of it, so a use in field `j`
/// sits `1 + j` binders deeper than where its type is scoped and must be
/// weakened by exactly that.
///
/// Getting this wrong is invisible for a *closed* instantiation, which is
/// every instantiation the suite had until 2026-07-26
/// (issues/tyvar-scoping-in-lowered-fields.md). The surface's one
/// context-dependent type is `=`, whose endpoints are terms.
#[derive(Clone)]
pub(crate) struct TyVar {
    pub(crate) name: String,
    pub(crate) ty: Type,
    pub(crate) level: Level,
    pub(crate) depth: usize,
}

/// A `let`-bound name: the elaborated right-hand side, inlined at every use
/// (the same doctrine as an inlined `fn`). `depth` is `names.len()` at the
/// binding, which is what decides shadowing against ordinary binders and how
/// far a use must be shifted.
pub(crate) struct Alias {
    pub(crate) name: String,
    pub(crate) depth: usize,
    /// The value, for reading only. A use that puts it into the term being
    /// built goes through [`Alias::splice`] instead, so a written `let` knows
    /// whether its value ever reaches the kernel.
    pub(crate) term: Rc<Term>,
    pub(crate) ty: Type,
    pub(crate) level: Level,
    /// The alias's implicitness skeleton, when its `let` annotation, its
    /// RHS lambda's written marks, or the record field it projects carried
    /// one (docs/language/implicit-binders-design.md §3.1). `None` everywhere else.
    pub(crate) skel: Option<Rc<Skel>>,
    /// Set by [`Alias::splice`] for a written `let` (shared by every field
    /// of a record `let`); `None` for the elaborator's own aliases, whose
    /// values it built rather than read from the source.
    /// Read once the block is built (`statements::LetValue::discard_around`):
    /// a value no use spliced is still handed to the kernel there, since an
    /// alias is not a kernel binder and the elaborator leaves conversions (a
    /// `refl`, a constructor's field types) to the kernel's gate.
    pub(crate) spliced: Option<Rc<AtomicBool>>,
    /// The value and type at each depth a use has shifted them to so far.
    /// Every use at one depth gets the same shifted value, so a later alias
    /// built from two uses of this one holds one copy, not two: without it,
    /// a chain of lets each bound one binder deeper and using the previous
    /// twice doubled per link (`issues/subst-shared-node-memo.md`). The
    /// shift itself keeps a shared value's own sharing
    /// (`heather_kernel::subst`, §Keeping a shared DAG shared).
    pub(crate) shifted: Mutex<Vec<(u32, Rc<Term>, Type)>>,
}

impl Alias {
    /// The value and type at a use `by` binders past the binding, the value
    /// recorded as having reached the term being built. Only a use whose
    /// result goes into that term may call this: recording a value the term
    /// never contains would let a `let` the kernel never saw pass unchecked.
    ///
    /// What it hands out is a copy of the value's root, since the term being
    /// built takes a `Term`; the value itself is recorded with the
    /// declaration being elaborated ([`SplicedValues`]), which restores it
    /// at every copy once the body is built, so the value is one node at all
    /// its uses (issues/elaborated-let-sharing-lost.md).
    pub(crate) fn splice(&self, by: u32) -> (Term, Type) {
        if let Some(spliced) = &self.spliced {
            spliced.store(true, Ordering::Relaxed);
        }
        let (term, ty) = self.at_rc(by);
        SplicedValues::record(&term);
        ((*term).clone(), ty)
    }

    /// The value and type at a use `by` binders past the binding, for
    /// reading. Shifted once per depth (see [`Alias::shifted`]); a clone of
    /// either is a clone of its root node.
    pub(crate) fn at(&self, by: u32) -> (Term, Type) {
        let (term, ty) = self.at_rc(by);
        ((*term).clone(), ty)
    }

    /// [`Self::at`], the value as its node.
    fn at_rc(&self, by: u32) -> (Rc<Term>, Type) {
        if by == 0 {
            return (Rc::clone(&self.term), self.ty.clone());
        }
        let mut shifted = self.shifted.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((_, term, ty)) = shifted.iter().find(|(at, _, _)| *at == by) {
            return (Rc::clone(term), ty.clone());
        }
        let (term, ty) = (Rc::new(self.term.shift_local(by)), self.ty.shift_local(by));
        shifted.push((by, Rc::clone(&term), ty.clone()));
        (term, ty)
    }
}

thread_local! {
    /// One entry per declaration body being elaborated on this thread,
    /// innermost last ([`SplicedValues::enter`]).
    static SPLICED: RefCell<Vec<heather_kernel::subst::SharedValues>> = const { RefCell::new(Vec::new()) };
}

/// The `let` values a declaration's body spliced, for
/// [`heather_kernel::subst::reshare`] to make each one node again: a use
/// hands the term being built a copy of the value's root (the elaborator
/// builds terms by value), so without this every use of a `let` is a node
/// of its own, and a reader keyed on node identity (the tactic host's
/// handles, the kernel's memos) meets the value once per use
/// (issues/elaborated-let-sharing-lost.md). Entered for a body's extent;
/// a value recorded outside every body is not kept.
pub(crate) struct SplicedValues(());

impl SplicedValues {
    pub(crate) fn enter() -> SplicedValues {
        SPLICED.with(|s| s.borrow_mut().push(heather_kernel::subst::SharedValues::new()));
        SplicedValues(())
    }

    fn record(value: &Rc<Term>) {
        SPLICED.with(|s| {
            if let Some(values) = s.borrow_mut().last_mut() {
                values.insert(value);
            }
        });
    }

    /// `body` with every spliced value one node at all its uses.
    pub(crate) fn reshare(&self, body: Term) -> Term {
        SPLICED.with(|s| {
            let s = s.borrow();
            let Some(values) = s.last().filter(|v| !v.is_empty()) else { return body };
            let shared = heather_kernel::subst::reshare(&Rc::new(body), values);
            Rc::try_unwrap(shared).unwrap_or_else(|shared| (*shared).clone())
        })
    }
}

impl Drop for SplicedValues {
    fn drop(&mut self) {
        SPLICED.with(|s| s.borrow_mut().pop());
    }
}

impl Cx {
    pub(crate) fn empty() -> Cx {
        Cx {
            dot_receiver: None,
            names: Binders::default(),
            gamma: LocalCtx::nil(),
            selfref: None,
            guard: None,
            generalized: None,
            aliases: Spine::new(),
            scoped_instances: Spine::new(),
            tyvars: Spine::new(),
            record_fields: Spine::new(),
            dicts: Spine::new(),
            index_ambiguity: Spine::new(),
            op_locals: Spine::new(),
            meta: None,
            corec: None,
            friend: None,
            codata_match: None,
            case_splits: Rc::new(Vec::new()),
            pending_eqs: Rc::new(Vec::new()),
            pending_tests: Rc::new(Vec::new()),
            arm_type_probe: None,
            readings: Spine::new(),
        }
    }

    /// This context with every local **renamed out of reach**: the binders
    /// and aliases keep their types, positions and order, but each is renamed
    /// to a reserved `__caller_<name>` spelling (a hidden `#` binder stays
    /// hidden), and the self-reference is dropped. Dictionaries over a type
    /// parameter and the operator symbols their constraints installed stay,
    /// under the reserved spellings, so a tactic at a class carrier can
    /// still spell the carrier's constants and relations. The new names are still
    /// *source*, which is what lets a tactic that reconstructs a certificate
    /// as source (`omega`) cite a hypothesis; the `__` prefix is the same
    /// reserved spelling `omega`'s own renaming uses
    /// (`omega_cert::source_context`).
    ///
    /// Where a default runs (docs/language/named-arguments-design.md §9.4): its goal
    /// is the caller's, open in the caller's locals, so it is checked here;
    /// its *names* must resolve where it was declared, so none of the
    /// caller's may capture one. A tactic still sees every hypothesis — by
    /// type, which is how `omega` and `positivity` search — so a default
    /// can run a search over the surrounding context without the caller's
    /// spelling meaning anything to it.
    pub(crate) fn hygienic(&self) -> Cx {
        // The written name stays legible inside the reserved spelling, so a
        // tactic's diagnostic still says which hypothesis it meant; two
        // locals that shared a name still do, and shadow as they did.
        let hide = |name: &str| {
            if name.starts_with('#') { name.to_string() } else { format!("__caller_{name}") }
        };
        Cx {
            dot_receiver: None,
            names: self.names.renamed(hide),
            gamma: self.gamma.clone(),
            selfref: None,
            guard: None,
            generalized: None,
            aliases: self
                .aliases
                .iter()
                .map(|a| {
                    Rc::new(Alias {
                        spliced: a.spliced.clone(),
                        name: hide(&a.name),
                        depth: a.depth,
                        term: Rc::clone(&a.term),
                        ty: a.ty.clone(),
                        level: a.level.clone(),
                        skel: a.skel.clone(),
                        shifted: Default::default(),
                    })
                })
                .collect(),
            scoped_instances: self.scoped_instances.clone(),
            tyvars: self
                .tyvars
                .iter()
                .map(|t| TyVar { name: hide(&t.name), ..t.clone() })
                .collect(),
            record_fields: Spine::new(),
            // A dictionary over a type parameter stays, under the parameter's
            // reserved spelling: a tactic default at a class carrier
            // (`h: K.unit < x := nlinarith` in `section<K: OrderedField(…)>`)
            // spells the carrier's constants as `__caller_K.unit`, which only
            // the dictionary can answer. Nothing the default's writer can
            // spell reaches it.
            dicts: self
                .dicts
                .iter()
                .map(|d| {
                    let mut d = (**d).clone();
                    let local = |n: &str| self.tyvars.iter().any(|t| t.name == n) || self.names.iter().any(|b| b == n);
                    if let heather_syntax::TyKind::Named { name, .. } = &mut d.carrier.kind
                        && local(name)
                    {
                        *name = hide(name);
                    }
                    for e in &mut d.index {
                        if let ExprKind::Var(name) = &mut e.kind
                            && local(name)
                        {
                            *name = hide(name);
                        }
                    }
                    if !d.name.starts_with('#') {
                        d.name = hide(&d.name);
                    }
                    Rc::new(d)
                })
                .collect(),
            index_ambiguity: Spine::new(),
            // The symbols a constraint binder installed name its hidden
            // index binders (`#op≈@0_0`), so they stay too: a certificate
            // generated at a class carrier is written with `≈` and `<`.
            op_locals: self.op_locals.clone(),
            meta: None,
            corec: None,
            friend: None,
            codata_match: None,
            case_splits: Rc::new(Vec::new()),
            // A match's pending equations stay: a default's search under a
            // plain `if` reads the arm's test as a written search there
            // does, by asking for the equation (`want_match_equations`),
            // which binds it in scope under the caller's spelling
            // (`__caller___match_eq`). Dropped, `if i < s.len() { s[i] }`
            // left `at`'s proof to a search that could not see `i < n`.
            pending_eqs: self.pending_eqs.clone(),
            pending_tests: Rc::new(Vec::new()),
            arm_type_probe: None,
            readings: Spine::new(),
        }
    }

    pub(crate) fn with_dot_receiver(&self, recv: &Expr) -> Cow<'_, Cx> {
        if !matches!(recv.kind, ExprKind::Dot { .. }) || crate::has_free_slots(recv) {
            return Cow::Borrowed(self);
        }
        // Keep all prefix outcomes through checking retries of this chain,
        // rather than recreating each inner receiver's cache on every retry.
        if let Some(receivers) = &self.dot_receiver
            && receivers.matches(self)
        {
            receivers.register(recv);
            return Cow::Borrowed(self);
        }
        let mut cx = self.clone();
        let receivers = Rc::new(DotReceivers {
            gamma: self.gamma.clone(),
            aliases: self.aliases.clone(),
            inferred: RefCell::new(BTreeMap::new()),
        });
        receivers.register(recv);
        cx.dot_receiver = Some(receivers);
        Cow::Owned(cx)
    }

    pub(crate) fn push(&mut self, name: String, ty: Type, level: Level) {
        self.push_skel(name, ty, level, None);
    }

    /// This context cut back to its first `n` binders — the context in which a
    /// binder at position `n`, or an [`Alias`] bound at `depth == n`, has its
    /// type scoped. Display only: a stored type is scoped in the *prefix* of Γ
    /// that precedes its binder, so rendering it against the whole of Γ reads
    /// every de Bruijn index one or more names too late
    /// (issues/goal-context-entry-printed-in-the-wrong-context.md). The
    /// context's base is kept — a prefix of Γ shares it — and everything that
    /// is not a binder rides along unchanged, since nothing on the display
    /// path indexes into those positionally.
    pub(crate) fn prefix(&self, n: usize) -> Cx {
        let mut out = self.clone();
        out.dot_receiver = None;
        out.names.truncate(n);
        out.gamma.entries = self.gamma.entries.prefix(n);
        out
    }

    /// [`Cx::push`] for the sites that carry an implicitness skeleton: the
    /// declaration telescope loop, `elab_ty`'s `Fn` arm, and the lambda
    /// binder pushes (docs/language/implicit-binders-design.md §3.1).
    pub(crate) fn push_skel(
        &mut self,
        name: String,
        ty: Type,
        level: Level,
        skel: Option<Rc<Skel>>,
    ) {
        self.dot_receiver = None;
        self.names.push(name, skel);
        self.gamma.entries.push(CtxEntry {
            ty: Rc::new(ty),
            level,
        });
    }
}

/// A class dictionary in scope, as the declaration wrote it
/// (`docs/language/classes/operation-indexed-classes-design.md` §5). The carrier and the index
/// are **surface** and are re-elaborated in the context that consults them,
/// which is what keeps the index an ordinary expression of the use site rather
/// than a kernel term that would have to be re-scoped.
#[derive(Clone)]
pub(crate) struct DictBinder {
    /// The binder's own name, where it has a spellable one — what `d.op`
    /// looks itself up by. `#`-prefixed for an inline constraint, which
    /// deliberately offers no way to project the dictionary and therefore no
    /// way to reach this either.
    pub(crate) name: String,
    /// The class, as written — resolved through the ordinary name regime.
    pub(crate) class: String,
    pub(crate) carrier: Ty,
    pub(crate) index: Vec<Expr>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_syntax::Span;

    #[test]
    fn receiver_outcomes_are_shared_only_in_their_original_scope() {
        let recv = Expr {
            kind: ExprKind::Dot {
                recv: Box::new(Expr { kind: ExprKind::Var("x".into()), span: Span { start: 0, end: 1 } }),
                name: "f".into(), tyargs: vec![], args: Some(vec![]), named: vec![],
            },
            span: Span { start: 0, end: 5 },
        };
        let mut cx = Cx::empty();
        cx.push("x".into(), Type::Nat, Level::Zero);
        let scoped = cx.with_dot_receiver(&recv).into_owned();
        let receivers = scoped.dot_receiver.as_ref().unwrap();
        let first = receivers.inference(&scoped, &recv).unwrap();
        first.set(Ok((Term::Var(heather_kernel::term::LocalVar(0)), Type::Nat, Level::Zero))).unwrap();
        let retry = scoped.with_dot_receiver(&recv);
        let second = retry.dot_receiver.as_ref().unwrap().inference(&retry, &recv.clone()).unwrap();
        assert!(Rc::ptr_eq(&first, &second));
        assert!(second.get().unwrap().is_ok());
        // A different dot at the same span (a generated copy with something
        // substituted into it) is not this receiver.
        let mut twin = recv.clone();
        if let ExprKind::Dot { recv, .. } = &mut twin.kind {
            recv.kind = ExprKind::Var("y".into());
        }
        assert!(receivers.inference(&scoped, &twin).is_none());

        let mut changed = scoped.clone();
        changed.gamma.base = heather_kernel::term::CtxBase::Var(heather_kernel::term::GlobalVar::index(0));
        assert!(receivers.inference(&changed, &recv).is_none());
        changed = scoped.clone();
        changed.aliases.push(Rc::new(Alias {
            name: "x".into(), depth: 1, term: Rc::new(Term::Zero),
            ty: Type::Nat, level: Level::Zero, skel: None,
            spliced: None,
            shifted: Default::default(),
        }));
        assert!(receivers.inference(&changed, &recv).is_none());
        changed = scoped.clone();
        changed.push("y".into(), Type::Nat, Level::Zero);
        assert!(changed.dot_receiver.is_none());
        assert!(scoped.prefix(1).dot_receiver.is_none());
    }

    #[test]
    fn every_kernel_push_keeps_surface_metadata_parallel() {
        let mut cx = Cx::empty();
        cx.push("x".into(), Type::Nat, Level::Zero);
        cx.push("y".into(), Type::Nat, Level::Zero);

        assert_eq!(cx.names.len(), cx.gamma.entries.len());
    }

    #[test]
    fn a_prefix_keeps_non_positional_dynamic_scope() {
        let mut cx = Cx::empty();
        cx.push("x".into(), Type::Nat, Level::Zero);
        cx.push("y".into(), Type::Nat, Level::Zero);
        cx.op_locals.push(("+".into(), "#plus".into()));

        let prefix = cx.prefix(1);
        assert_eq!(prefix.names, ["x"]);
        assert_eq!(prefix.gamma.entries.len(), 1);
        assert_eq!(prefix.op_locals, [(String::from("+"), String::from("#plus"))]);
    }
}
