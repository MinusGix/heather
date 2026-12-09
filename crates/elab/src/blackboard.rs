//! The blackboard's native core: a proof-producing congruence closure with
//! the constructors' laws, goal rewriting, case splits and lemma instances,
//! run inside the host as one request (`Congruence`,
//! docs/tactics/blackboard-solvers-design.md §6).
//!
//! `cs_grind`'s coordinator (`lib/std/tactic/blackboard.hthr`) asked the
//! host one question at a time (`View`, `Whnf`, `Defeq`, …), each a round
//! trip through the tactic's evaluator, and rebuilt grind's E-graph from
//! nothing at every branch. This module answers the closing question in one
//! request: it reads the goal's locals and the facts it is handed, closes
//! them under congruence and the constructors' laws, rewrites the goal's
//! blocking `match` scrutinees by the classes they are in, splits a local a
//! `match` is stuck on, instantiates the lemmas it is handed, and returns a
//! proof of the goal.
//!
//! Nothing here is trusted. Every step is an ordinary `Expr` over the
//! host's handles and the prelude's, grind's and the blackboard's laws
//! (`trans`, `sym`, `cong`, and `logic`'s `eq_congr`, `eq_congr_fun`,
//! `eq_defn`, `false_elim`, `eq_rfl`, `eq_subst_l`) and the host's own `inj`, `absurd`, `Cases`
//! and `Arith`, read by [`Host::reify`] like any tactic's result and checked
//! by the kernel with the declaration.
//!
//! - **Nodes** are committed terms at the graph's scope, one per term
//!   (syntactic equality), read by `Spine` into a head and arguments. A
//!   dependent argument (a type, an implicit index) is a leaf compared as
//!   itself, never by its class, so every congruence is one `cong`,
//!   `congr_fun` or `congr` at a non-dependent function.
//! - **Classes** are a union-find with a proof forest: each union records
//!   why (a hypothesis, congruence, a definitional step, a field equation
//!   read off a constructor equation), and an explanation walks the forest
//!   between two nodes, composing `trans` and `sym`.
//! - **Constructors**: two values of one constructor in a class make their
//!   fields' classes one (`inj`); two different constructors in a class, or
//!   a class meeting a disequality, are a contradiction (`absurd`, or the
//!   disequality applied to the explanation). A disequality between
//!   constructor values, `¬(Arg(i) = Arg(k))`, so refutes `i = k` by
//!   congruence: a lemma's premise `k ≠ i` is proved by opening it and
//!   finding that clash.
//! - **Definitional steps**: a call whose one-step spelling (`Spell`) is a
//!   call, a local or a value joins its spelling (`logic::eq_defn`), so a
//!   wrapper such as `routine_rooms(rs)` meets the hypothesis about the
//!   `rooms_rounds(…)` it stands for, and `Env(xs, ys).args` meets `xs`.
//! - **The goal**: an equation whose sides are one class is closed; else
//!   a `match` a side is stuck on is found by unfolding heads only (as
//!   `unfold_to_match` does), and its scrutinee is rewritten to the
//!   constructor value of its class (`logic::eq_subst_l` at the abstracted goal),
//!   or, where it is a local of a type `Cases` splits, split on; a
//!   scrutinee that is a call is looked into for the local it is stuck on.
use super::*;
use std::collections::HashMap;

/// `HEATHER_CC_TRACE=1`: say on stderr which route each goal took or why
/// none closed it.
fn tracing() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("HEATHER_CC_TRACE").is_some_and(|v| v != "0"))
}

macro_rules! trace {
    ($($t:tt)*) => {
        if tracing() {
            eprintln!("cc: {}", format!($($t)*));
        }
    };
}

/// The node budget of one graph: past it no term is added (the graph still
/// closes what it has).
const NODE_BUDGET: usize = 700;
/// How deep a hypothesis' sides are read into arguments.
const READ_DEPTH: u32 = 10;
/// Spelling rounds per graph.
const SPELL_ROUNDS: u32 = 3;
/// Case splits and rewrites one request may nest.
const SPLIT_DEPTH: u32 = 4;
const REWRITE_DEPTH: u32 = 10;
/// Lemma instances one graph takes.
const INSTANCE_BUDGET: usize = 48;
/// Head unfoldings to expose a `match`.
const UNFOLD_FUEL: u32 = 8;
/// Goals one request may visit (each split branch, rewrite and opened `Π`
/// is one): a request that is not closing stops here rather than split on.
const SOLVE_BUDGET: u32 = 96;

type NodeId = usize;

/// A proof of `a = b` between two nodes, being built: `Refl` when the two
/// are one node.
#[derive(Clone, Debug)]
enum Pf {
    Refl,
    Of(RExpr),
}

/// Why two nodes were made one class, read from `from` to `to` of the
/// union that recorded it.
#[derive(Clone, Debug)]
enum Just {
    /// A proof of `from = to`.
    Given(RExpr),
    /// Applications whose heads and arguments are one class pairwise.
    Cong,
    /// Applications with identical head whose non-squash arguments are one
    /// class pairwise, transporting later `Type::Squash` arguments along `J`.
    SquashCong,
    /// Definitionally equal: one is the other's spelling.
    Defn,
    /// Field `k` of the constructor values `lhs` and `rhs`, one class.
    Inj { lhs: NodeId, rhs: NodeId, k: u64 },
    /// Values of one constructor whose fields are one class pairwise.
    CtorCong,
    /// Reads of one field of records that are one class.
    FieldCong,
    /// A field read `o.f` whose record `o` is in the class of constructor `ctor`
    /// (`ctor` is a one-constructor record whose field `f` is `to`).
    FieldBeta { ctor: NodeId },
}

/// A proof-forest edge: towards `to`, why, and whether `why` was stated
/// from `to` to this node (the edge was turned by a rerooting).
#[derive(Clone, Debug)]
struct Edge {
    to: NodeId,
    why: Just,
    turned: bool,
}

struct Node {
    term: Rc<Term>,
    h: u64,
    /// The application's head and arguments, each with whether the
    /// function's type depends on it; `None` for a leaf.
    app: Option<(NodeId, Vec<(NodeId, bool)>)>,
    /// Present only when the spine has at least one `SquashDep` argument
    /// (depended on solely by later `Type::Squash` arguments).
    squash_args: Option<Vec<crate::rewrite::SpineArgKind>>,
    /// A constructor value: its type's reference, its constructor's number
    /// and its fields.
    ctor: Option<(u64, u64, Vec<NodeId>)>,
    /// A field read a record's declaration left inline (no projection
    /// definition to apply): the field's name, the record's node, and
    /// optionally `(record_type_ref, field_index)` for constructor β-reduction.
    field: Option<(String, NodeId, Option<(u64, usize)>)>,
    /// The global a call applies, by its name and reference.
    global: Option<String>,
    global_ref: Option<u64>,
    /// Whether spelling it was tried.
    spelled: bool,
    /// Whether it was read into its parts.
    read: bool,
}

/// A disequality `¬(a = b)`: its proof and its sides.
struct Diseq {
    a: NodeId,
    b: NodeId,
    proof: RExpr,
}

/// The laws proofs are built from, as the run's global references.
#[derive(Clone, Copy)]
struct Laws {
    trans: u64,
    sym: u64,
    cong: u64,
    congr: u64,
    congr_fun: u64,
    defn: u64,
    rfl: u64,
    elim_false: u64,
    and_curry: Option<u64>,
    subst_l: Option<u64>,
    /// `Bool`'s reference, and the reflection laws [`Engine::reflect_round`]
    /// reads a decided connective or comparison by (each optional: a world
    /// without `solver_bool` reflects nothing).
    bool_ty: Option<u64>,
    /// The connectives and comparisons, by reference.
    not_fn: Option<u64>,
    and_fn: Option<u64>,
    or_fn: Option<u64>,
    leb_fn: Option<u64>,
    same_fn: Option<u64>,
    not_true: Option<u64>,
    not_false: Option<u64>,
    and_left: Option<u64>,
    and_right: Option<u64>,
    or_left: Option<u64>,
    or_right: Option<u64>,
    le_of_leb: Option<u64>,
    not_le_of_leb: Option<u64>,
    same_sound: Option<u64>,
    ne_of_same: Option<u64>,
}

/// A left-inverse law `∀x, G(F(x)) = x` (or `x = G(F(x))`) read off a local
/// or a record's field (`r.back_there`), at the graph's scope: the law, and
/// `F`'s head and leading arguments under the law's binder.
#[derive(Clone)]
struct CancelLaw {
    proof: RExpr,
    head: Term,
    prefix: Vec<Term>,
    /// `G`'s head, under the binder too.
    outer: Term,
}

/// A contradiction: two constructors in a class, a disequality whose sides
/// are one class, or a proof of `False` outright.
#[derive(Clone)]
enum Clash {
    Ctors(NodeId, NodeId),
    Diseq(RExpr, NodeId, NodeId),
    False(RExpr),
}

struct Graph {
    at: usize,
    nodes: Vec<Node>,
    /// Nodes by a shallow shape hash, compared by `==` inside a bucket.
    index: HashMap<u64, Vec<NodeId>>,
    parent: Vec<NodeId>,
    size: Vec<usize>,
    edge: Vec<Option<Edge>>,
    /// A constructor node of each class, at its root.
    ctor_of: Vec<Option<NodeId>>,
    diseqs: Vec<Diseq>,
    pending: Vec<(NodeId, NodeId, Just)>,
    clash: Option<Clash>,
    instances: usize,
    /// The lemma instances added, by the node they were matched at.
    instanced: Vec<(usize, NodeId)>,
    /// Facts for `omega` the reflection derived (`a ≤ b`, `¬(a ≤ b)`,
    /// `a ≠ b`), beside the request's.
    arith: Vec<RExpr>,
    /// The connective and comparison nodes already reflected.
    reflected: Vec<NodeId>,
    /// The left-inverse laws read off the scope, and where each was tried.
    cancel_laws: Vec<CancelLaw>,
    cancelled: Vec<(usize, NodeId)>,
    /// The nodes a cancellation added (`G(F(a))`): never read as another
    /// spelling of their class's calls ([`Engine::variants`]), or the
    /// variants would nest `G(F(G(F(…))))` without end.
    cancel_made: Vec<NodeId>,
    /// Representative nodes of `∥P∥` (`Type::Squash`) types: any two terms
    /// of convertible `∥P∥` types are definitionally equal (`Just::Defn`),
    /// so congruence across squashed proof arguments (`When::val`, `Vec::at`,
    /// bounded APIs) fires automatically.
    squash_reps: Vec<NodeId>,
    /// Representative nodes of `Type::Ty(_)` (type codes): convertible type
    /// codes (e.g. a record name `CVar` vs its unfolded `Sigma`) share one
    /// node id on interning so polymorphic dependent type arguments match.
    type_reps: Vec<NodeId>,
    /// General negations `e : P → False` (`(P_handle, e)`) and non-negation
    /// hypotheses `(ty_handle, e)` seen in scope: if `fails : ¬P` meets
    /// `h : P`, immediately close the branch via `Clash::False(fails(h))`
    /// (e.g. an unreachable `When::Absent(fails)` arm when `P` is in scope).
    negs: Vec<(u64, RExpr)>,
    hyps: Vec<(u64, RExpr)>,
}

/// A shallow structural hash of a term: its form, a variable's index, and
/// the first levels of applications. Equal terms hash equally.
fn shape(t: &Term, depth: u32) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    std::mem::discriminant(t).hash(&mut h);
    match t {
        Term::Var(v) => v.hash(&mut h),
        Term::GlobalTm { var, .. } => var.hash(&mut h),
        Term::App { fun, arg, .. } | Term::AppAt { fun, arg } if depth > 0 => {
            shape(fun, depth - 1).hash(&mut h);
            shape(arg, depth - 1).hash(&mut h);
        }
        Term::Succ(n) if depth > 0 => shape(n, depth - 1).hash(&mut h),
        _ => {}
    }
    h.finish()
}

impl Graph {
    fn new(at: usize) -> Graph {
        Graph {
            at,
            nodes: Vec::new(),
            index: HashMap::new(),
            parent: Vec::new(),
            size: Vec::new(),
            edge: Vec::new(),
            ctor_of: Vec::new(),
            diseqs: Vec::new(),
            pending: Vec::new(),
            clash: None,
            instances: 0,
            instanced: Vec::new(),
            arith: Vec::new(),
            reflected: Vec::new(),
            cancel_laws: Vec::new(),
            cancelled: Vec::new(),
            cancel_made: Vec::new(),
            squash_reps: Vec::new(),
            type_reps: Vec::new(),
            negs: Vec::new(),
            hyps: Vec::new(),
        }
    }

    fn find(&self, mut n: NodeId) -> NodeId {
        while self.parent[n] != n {
            n = self.parent[n];
        }
        n
    }

    fn same(&self, a: NodeId, b: NodeId) -> bool {
        self.find(a) == self.find(b)
    }

    fn lookup(&self, t: &Term) -> Option<NodeId> {
        self.index.get(&shape(t, 3))?.iter().copied().find(|&n| *self.nodes[n].term == *t)
    }

    /// Turn the proof forest's path from `n` to its root around, so `n` is
    /// its tree's root.
    fn reroot(&mut self, n: NodeId) {
        let mut carried: Option<Edge> = None;
        let mut cur = n;
        loop {
            let next = self.edge[cur].take();
            self.edge[cur] = carried.take();
            match next {
                None => break,
                Some(e) => {
                    let to = e.to;
                    carried = Some(Edge { to: cur, why: e.why, turned: !e.turned });
                    cur = to;
                }
            }
        }
    }

    /// The nodes from `n` to its proof tree's root, `n` first.
    fn path(&self, mut n: NodeId) -> Vec<NodeId> {
        let mut out = vec![n];
        while let Some(e) = &self.edge[n] {
            n = e.to;
            out.push(n);
        }
        out
    }

    /// The classes' members, by root.
    fn classes(&self) -> HashMap<NodeId, Vec<NodeId>> {
        let mut out: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for n in 0..self.nodes.len() {
            out.entry(self.find(n)).or_default().push(n);
        }
        out
    }
}

/// One `Congruence` request: the host, the laws, and what it was handed.
struct Engine<'h, 'e> {
    host: &'h Host<'e>,
    laws: Laws,
    /// Hypotheses the request was handed (`a = b`, `¬(a = b)`, a record of
    /// them), beside the goal's locals.
    facts: Vec<RExpr>,
    /// Lemmas the request was handed: a `∀` ending in an equation.
    lemmas: Vec<(RExpr, usize)>,
    /// Each lemma's pattern head, read once.
    heads: std::cell::RefCell<HashMap<usize, Option<String>>>,
    /// Goals left to visit ([`SOLVE_BUDGET`]).
    work: std::cell::Cell<u32>,
    span: Span,
}

impl Host<'_> {
    /// `goal` restated at the deepest scope a handed fact lives in, when the
    /// goal's own scope encloses it: the graph reads the locals and facts
    /// of its scope, and a goal built from a hypothesis's own premise (an
    /// induction hypothesis's, whose scope comes before the invariants
    /// reverted into its motive) would otherwise leave those facts unread.
    fn goal_under_facts(&self, run: &mut Run, goal: u64, facts: &[RExpr]) -> Result<u64, Fault> {
        let at = run.held(goal)?.0;
        let mut deep = at;
        for f in facts {
            if let Ok(s) = run.scope_of(f)
                && run.encloses(deep, s)
            {
                deep = s;
            }
        }
        if deep == at {
            return Ok(goal);
        }
        let mark = run.trail.len();
        match self.reify_ty(run, &RExpr::Hd(goal), deep) {
            Ok((ty, level)) => Ok(run.issue_now(deep, Held::Type(run.partial_ty(&ty), level))),
            Err(_) => {
                run.restore(mark);
                Ok(goal)
            }
        }
    }

    /// `Congruence(goal, facts)`: a proof of the goal by the native
    /// blackboard core (the module doc). Refused, with the reason the last
    /// route gave, when nothing closes it.
    pub(super) fn congruence_request(&self, run: &mut Run, goal: u64, facts: &[RExpr], span: Span) -> Result<u64, Fault> {
        let law = |run: &mut Run, name: &str| {
            self.lookup_request(run, name).map_err(|why| Fault::Ill(format!("the law `{name}` is not in scope: {why}")))
        };
        let laws = Laws {
            trans: law(run, "trans")?,
            sym: law(run, "sym")?,
            cong: law(run, "cong")?,
            congr: law(run, "logic::eq_congr")?,
            congr_fun: law(run, "logic::eq_congr_fun")?,
            defn: law(run, "logic::eq_defn")?,
            rfl: law(run, "logic::eq_rfl")?,
            elim_false: law(run, "logic::false_elim")?,
            and_curry: self.lookup_request(run, "logic::and_curry").ok(),
            subst_l: self.lookup_request(run, "logic::eq_subst_l").ok(),
            bool_ty: self.lookup_request(run, "Bool").ok(),
            not_fn: self.lookup_request(run, "Bool::not").ok(),
            and_fn: self.lookup_request(run, "Bool::and").ok(),
            or_fn: self.lookup_request(run, "Bool::or").ok(),
            leb_fn: self.lookup_request(run, "Nat::leb").ok(),
            same_fn: self.lookup_request(run, "Nat::same").ok(),
            not_true: self.lookup_request(run, "solver_bool::br_not_true").ok(),
            not_false: self.lookup_request(run, "solver_bool::br_not_false").ok(),
            and_left: self.lookup_request(run, "solver_bool::br_and_left").ok(),
            and_right: self.lookup_request(run, "solver_bool::br_and_right").ok(),
            or_left: self.lookup_request(run, "solver_bool::br_or_left").ok(),
            or_right: self.lookup_request(run, "solver_bool::br_or_right").ok(),
            le_of_leb: self.lookup_request(run, "Nat::le_of_leb").ok(),
            not_le_of_leb: self.lookup_request(run, "Nat::not_le_of_leb").ok(),
            same_sound: self.lookup_request(run, "Nat::same_sound").ok(),
            ne_of_same: self.lookup_request(run, "Nat::ne_of_same").ok(),
        };
        let mut engine = Engine {
            host: self,
            laws,
            facts: Vec::new(),
            lemmas: Vec::new(),
            heads: Default::default(),
            work: std::cell::Cell::new(SOLVE_BUDGET),
            span,
        };
        for f in facts {
            let mark = run.trail.len();
            let Ok(ty) = self.infer_request(run, f) else {
                run.restore(mark);
                continue;
            };
            match run.held(ty) {
                Ok((_, Held::Type(t, _))) => match pi_count(&t) {
                    0 => {
                        trace!("  fact {}", engine.shown(run, ty));
                        engine.facts.push(f.clone())
                    }
                    n => engine.lemmas.push((f.clone(), n)),
                },
                _ => continue,
            }
        }
        trace!("{} facts, {} lemmas of {} handed", engine.facts.len(), engine.lemmas.len(), facts.len());
        let mark = run.trail.len();
        let goal = self.goal_under_facts(run, goal, facts)?;
        let at = run.held(goal)?.0;
        // Whatever went wrong inside, the request refuses (the coordinator's
        // own loop then runs): a route the core took is never the tactic's
        // failure.
        let refuse = |run: &mut Run, f: Fault| {
            run.restore(mark);
            Fault::Ill(f.msg())
        };
        let proof = engine.solve(run, goal, SPLIT_DEPTH, REWRITE_DEPTH).map_err(|f| refuse(run, f))?;
        let r = self.reify(run, &proof, at).map_err(|f| refuse(run, f))?;
        trace!("closed");
        let (Some(t), Some(ty)) = (run.committed_tm(&r.term), run.committed_ty(&r.ty)) else {
            run.restore(mark);
            return Err(Fault::Ill("congruence: the proof mentions a hole nothing solved".into()));
        };
        Ok(run.issue(at, Held::Term(t, ty, r.level)))
    }
}

/// How many `Π`s a type is, read syntactically.
fn pi_count(t: &Type) -> usize {
    match t {
        Type::Pi { cod, .. } => 1 + pi_count(cod),
        _ => 0,
    }
}

fn apps(f: RExpr, args: Vec<RExpr>) -> RExpr {
    args.into_iter().fold(f, |f, a| RExpr::App(Box::new(f), Box::new(a)))
}

fn ill(msg: impl Into<String>) -> Fault {
    Fault::Ill(msg.into())
}

/// Where an equation goal is stuck: the goal with the side unfolded to spell
/// it, the chain of scrutinees from that `match` inwards
/// ([`Engine::chain`]), and whether `blocker` found it.
struct Site {
    goal: u64,
    chain: Vec<u64>,
    /// Each scrutinee of `chain` unfolded until it spells the next one
    /// (`None` where it already does: a field read's record).
    unfolded: Vec<Option<u64>>,
    blocker: bool,
    left: bool,
    /// The goal's sides: the stuck one as unfolded, and the other.
    side: u64,
    other: u64,
}

/// A connective or comparison [`Engine::reflect_round`] reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Not,
    And,
    Or,
    Leb,
    Same,
}

/// What a goal is, read off its view.
enum GoalForm {
    Eq(u64, u64),
    Pi,
    False,
    Other,
}

impl Engine<'_, '_> {
    // -----------------------------------------------------------------
    // The driver

    /// Is `h` the empty type (`False`, the kernel's `Empty`)?
    /// The connective or comparison the global `r` is.
    fn op(&self, r: u64) -> Option<Op> {
        let l = &self.laws;
        [(l.not_fn, Op::Not), (l.and_fn, Op::And), (l.or_fn, Op::Or), (l.leb_fn, Op::Leb), (l.same_fn, Op::Same)]
            .into_iter()
            .find(|(f, _)| *f == Some(r))
            .map(|(_, o)| o)
    }

    /// `Nat::leb` / `Nat::same`: a decision split as itself, not by
    /// unfolding it to the `match` on a number it is.
    fn is_decision(&self, r: u64) -> bool {
        matches!(self.op(r), Some(Op::Leb | Op::Same))
    }

    fn is_false(&self, run: &Run, h: u64) -> bool {
        match run.held(h) {
            Ok((_, Held::Type(t, _))) => match run.committed_ty(&t) {
                Some(Type::Empty { .. } | Type::SEmpty { .. }) => true,
                Some(Type::El { tm, .. }) => matches!(&*tm, Term::TmEmpty { .. } | Term::TmSEmpty { .. }),
                _ => false,
            },
            _ => false,
        }
    }

    fn form(&self, run: &mut Run, h: u64) -> Result<GoalForm, Fault> {
        if self.is_false(run, h) {
            return Ok(GoalForm::False);
        }
        Ok(match self.host.view_request(run, h)? {
            HeadView::Eq(l, r) => GoalForm::Eq(l, r),
            HeadView::Pi(_) => GoalForm::Pi,
            HeadView::Global(_, name, args) if name == "False" && args.is_empty() => GoalForm::False,
            _ => GoalForm::Other,
        })
    }

    fn is_order_prop(&self, run: &Run, h: u64) -> bool {
        self.host.is_order_prop_handle(run, h)
    }

    fn deadline_exceeded(&self) -> bool {
        self.host.0.policy.probe_deadline.is_some_and(|d| std::time::Instant::now() >= d)
    }

    /// A proof of the type `goal` stands for, at its scope.
    fn solve(&self, run: &mut Run, goal: u64, splits: u32, rewrites: u32) -> Result<RExpr, Fault> {
        if self.deadline_exceeded() {
            return Err(ill("congruence: exceeded the probe time limit"));
        }
        match self.work.get() {
            0 => return Err(ill("congruence: the request's goal budget is spent")),
            w => self.work.set(w - 1),
        }
        let mut form = self.form(run, goal)?;
        let mut goal = goal;
        if matches!(form, GoalForm::Other)
            && !self.is_order_prop(run, goal)
            && let Ok(w) = self.host.whnf_request(run, goal)
        {
            let f = self.form(run, w)?;
            if !matches!(f, GoalForm::Other) {
                goal = w;
                form = f;
            }
        }
        if let GoalForm::Pi = form {
            let op = self.host.open_request(run, goal, "h".into())?;
            let body = self.solve(run, op.body, splits, rewrites)?;
            return Ok(RExpr::Lam(op.local.id, Box::new(body)));
        }
        // A rewrite leaves `match C { … }` where the scrutinee was: each side
        // reduced past such a `match` first, so it reads as the term it is.
        if let GoalForm::Eq(l, r) = form {
            let (l2, r2) = (self.settle(run, l), self.settle(run, r));
            if (l2, r2) != (l, r) {
                goal = self.host.as_type_request(run, &RExpr::Equation(Box::new(RExpr::Hd(l2)), Box::new(RExpr::Hd(r2))))?;
                form = GoalForm::Eq(l2, r2);
            }
        }
        let at = run.held(goal)?.0;
        trace!("solve {} (splits {splits}, rewrites {rewrites})", self.shown(run, goal));
        let mut g = Graph::new(at);
        self.load(run, &mut g, true);
        if let Some(c) = g.clash.clone() {
            return self.clash_proof(run, &g, &c, goal);
        }
        // Fast path: if the goal is already convertible with a loaded
        // hypothesis, close immediately without saturating the E-graph.
        for (hyp_ty, hyp_e) in &g.hyps {
            if self.host.defeq_at(run, at, &RExpr::Hd(*hyp_ty), &RExpr::Hd(goal)).unwrap_or(false) {
                trace!("closed (assumption)");
                return Ok(hyp_e.clone());
            }
        }
        let goal_has_holes = matches!(run.held(goal), Ok((_, Held::Type(t, _))) if run.committed_ty(&t).is_none());
        let sides = match form {
            GoalForm::Eq(l, r) => self.node(run, &mut g, l, READ_DEPTH).zip(self.node(run, &mut g, r, READ_DEPTH)),
            _ => None,
        };
        if goal_has_holes && sides.is_none() {
            self.saturate(&mut g);
            self.check_negs(run, &mut g);
        } else if matches!(form, GoalForm::Other)
            && !self.is_order_prop(run, goal)
            && g.diseqs.is_empty()
            && g.negs.is_empty()
        {
            // A non-equation, non-`False`, non-order goal (e.g. `Or<…>` from an
            // unfolded predicate) with no disequalities or negated hypotheses in
            // scope can only close by a constructor clash, which cheap
            // congruence saturation finds without spelling or instantiating
            // lemmas over hundreds of nodes.
            self.saturate(&mut g);
        } else {
            self.close_graph(run, &mut g, true, sides);
        }
        if let Some(c) = g.clash.clone() {
            return self.clash_proof(run, &g, &c, goal);
        }
        if let Some((l, r)) = sides {
            if g.same(l, r) {
                return self.explain_expr(run, &g, l, r);
            }
            if self.host.defeq_at(run, at, &RExpr::Hd(g.nodes[l].h), &RExpr::Hd(g.nodes[r].h)).unwrap_or(false) {
                return Ok(self.rfl(&g, l));
            }
        }
        let mut why = String::from("congruence: the classes do not close the goal");
        if let Some(p) = self.arith(run, &g, goal, &form) {
            return Ok(p);
        }
        if let Some((l, r)) = sides
            && self.arith_bridge(run, &mut g, l, r)
        {
            self.saturate(&mut g);
            if let Some(c) = g.clash.clone() {
                return self.clash_proof(run, &g, &c, goal);
            }
            if g.same(l, r) {
                return self.explain_expr(run, &g, l, r);
            }
        }
        // A `match` the goal is stuck on: its scrutinee (or one that one is
        // stuck on in turn) rewritten to its class's constructor, and only
        // where no rewrite applies, split.
        if let GoalForm::Eq(l, r) = form {
            let sites = self.sites(run, at, goal, l, r)?;
            // Phase 1: rewrites, the outermost `match` first. A scrutinee
            // already in a constructor's class is decided without a split
            // (`all_five(a, …) = True` beside `a = True`, …).
            if rewrites > 0 && self.laws.subst_l.is_some() {
                for site in &sites {
                    match self.rewrite_chain(run, &mut g, site, splits, rewrites) {
                        Ok(Some(p)) => return Ok(p),
                        Ok(None) => {}
                        Err(e) => {
                            why = e.msg();
                            trace!("rewrite failed: {why}");
                        }
                    }
                }
            }
            // Phase 2: a split, by preference on what both sides are stuck
            // on, so they reduce together.
            if splits == 0 {
                if !sites.is_empty() {
                    why = "congruence: split depth exhausted".into();
                }
            } else {
                for (goal2, s) in self.split_candidates(run, &mut g, at, &sites, l, r) {
                    match self.split_on(run, &mut g, goal2, s, splits, rewrites) {
                        Ok(p) => return Ok(p),
                        Err(e) => {
                            why = e.msg();
                            trace!("split failed: {why}");
                        }
                    }
                }
            }
        }
        trace!("gave up: {why} ({} nodes, {} diseqs)", g.nodes.len(), g.diseqs.len());
        Err(ill(why))
    }

    /// The places the equation `goal` (`l = r`) is stuck, each a goal whose
    /// side is unfolded to spell it and the chain of scrutinees from the
    /// `match` there inwards: each side's outermost stuck `match`
    /// (`expose_match`), then what each side's reduction is stuck on,
    /// deepest first, as `split_all` finds it (`blocker`).
    fn sites(&self, run: &mut Run, at: usize, goal: u64, l: u64, r: u64) -> Result<Vec<Site>, Fault> {
        let mut out = Vec::new();
        let eq = |run: &mut Run, left: bool, s2: u64| -> Result<u64, Fault> {
            let (a, b) = if left { (s2, r) } else { (l, s2) };
            self.host.as_type_request(run, &RExpr::Equation(Box::new(RExpr::Hd(a)), Box::new(RExpr::Hd(b))))
        };
        for left in [true, false] {
            let side = if left { l } else { r };
            let Some((side2, scrut)) = self.expose_match(run, side) else { continue };
            trace!("stuck on {} in {}", self.shown(run, scrut), self.shown(run, side2));
            let goal2 = if side2 == side { goal } else { eq(run, left, side2)? };
            let other = if left { r } else { l };
            let (chain, unfolded) = self.chain(run, scrut);
            out.push(Site { goal: goal2, chain, unfolded, blocker: false, left, side: side2, other });
        }
        for left in [true, false] {
            let side = if left { l } else { r };
            let Some(scrut) = self.blocker(run, at, side) else { continue };
            trace!("blocked on {}", self.shown(run, scrut));
            // The side unfolded until it spells the blocker, so a rewrite
            // can abstract it.
            let (goal2, side2) = match self.expose_to(run, at, side, scrut) {
                Some(s2) if s2 != side => (eq(run, left, s2)?, s2),
                _ => (goal, side),
            };
            let other = if left { r } else { l };
            let (chain, unfolded) = self.chain(run, scrut);
            out.push(Site { goal: goal2, chain, unfolded, blocker: true, left, side: side2, other });
        }
        Ok(out)
    }

    /// `scrut` and what it is stuck on in turn, outermost first: a field
    /// read's record, a call's stuck scrutinee; ending at a local, a `Nat`
    /// decision, or what does not unfold to a stuck `match`.
    fn chain(&self, run: &mut Run, scrut: u64) -> (Vec<u64>, Vec<Option<u64>>) {
        let mut out = Vec::new();
        let mut unfolded = Vec::new();
        let mut scrut = scrut;
        for _ in 0..UNFOLD_FUEL {
            out.push(scrut);
            match self.host.view_request(run, scrut) {
                Ok(HeadView::Local(_, args)) if args.is_empty() => break,
                // A field of a record a `match` is stuck on: the record.
                Ok(HeadView::Field(rec, _, _)) => {
                    unfolded.push(None);
                    scrut = rec;
                    continue;
                }
                Ok(HeadView::Global(gr, _, _)) if self.is_decision(gr) => break,
                _ => {}
            }
            match self.expose_match(run, scrut) {
                Some((u, inner)) => {
                    unfolded.push(Some(u));
                    scrut = inner;
                }
                None => break,
            }
        }
        (out, unfolded)
    }

    /// Phase 1 at one site: the first scrutinee of `chain` whose class has
    /// a constructor, rewritten to it (`logic::eq_subst_l` at the abstracted goal).
    /// `None` where no scrutinee's class has one.
    fn rewrite_chain(&self, run: &mut Run, g: &mut Graph, site: &Site, splits: u32, rewrites: u32) -> Result<Option<RExpr>, Fault> {
        let Some(subst_l) = self.laws.subst_l else { return Ok(None) };
        // The goal spelling the scrutinee reached so far: each earlier one
        // replaced by its unfolding, which spells the next (conversion
        // relates them).
        let mut goal = site.goal;
        for (k, &scrut) in site.chain.iter().enumerate() {
            if self.deadline_exceeded() {
                return Err(ill("congruence: exceeded the probe time limit"));
            }
            let at_k = goal;
            if let Some(Some(u)) = site.unfolded.get(k).copied() {
                let mark = run.trail.len();
                match self.host.abstract_request(run, at_k, &RExpr::Hd(scrut)) {
                    Ok(m) if self.binds(run, m) => match self.host.as_type_request(run, &RExpr::App(Box::new(RExpr::Hd(m)), Box::new(RExpr::Hd(u))))
                    {
                        Ok(next) => goal = next,
                        Err(_) => run.restore(mark),
                    },
                    _ => run.restore(mark),
                }
            }
            let before_nodes = g.nodes.len();
            let Some(n) = self.node(run, g, scrut, READ_DEPTH) else { continue };
            // The lemmas too: a registered rewrite of the scrutinee
            // (`renamed.fits(…) = m.fits(…)`) relates it to the other side's.
            // Only re-close when reading `scrut` actually introduced new nodes.
            if g.nodes.len() > before_nodes {
                self.close_graph(run, g, true, None);
            }
            let c = match g.ctor_of[g.find(n)] {
                Some(c) => c,
                // A comparison bit no class decides (`x.unsigned_lt_bit(n)`
                // under `h: x < n`): decided by arithmetic, so an `if` the
                // facts settle is taken without a split.
                None => match self.decide_bit(run, g, n) {
                    Some(c) => c,
                    None => continue,
                },
            };
            if g.nodes[n].ctor.is_some() {
                continue;
            }
            trace!("chain {k}: {} is {}", self.shown(run, scrut), self.shown(run, g.nodes[c].h));
            let eq = self.explain_expr(run, g, n, c)?;
            let mut motive = self.host.abstract_request(run, at_k, &RExpr::Hd(g.nodes[n].h))?;
            // A scrutinee inside a call the site's side still spells
            // (`m.fits(…)` inside `m.take(…)`): that side unfolded until it
            // spells it.
            if !self.binds(run, motive)
                && let Some(s2) = self.expose_to(run, g.at, site.side, scrut)
                && s2 != site.side
            {
                let (a, b) = if site.left { (s2, site.other) } else { (site.other, s2) };
                let goal2 = self.host.as_type_request(run, &RExpr::Equation(Box::new(RExpr::Hd(a)), Box::new(RExpr::Hd(b))))?;
                motive = self.host.abstract_request(run, goal2, &RExpr::Hd(g.nodes[n].h))?;
            }
            // A goal that does not spell the scrutinee is no different
            // after the rewrite.
            if !self.binds(run, motive) {
                trace!("the goal does not spell {}", self.shown(run, scrut));
                continue;
            }
            trace!("rewrite {} to {}", self.shown(run, scrut), self.shown(run, g.nodes[c].h));
            let goal2 = self.host.as_type_request(run, &RExpr::App(Box::new(RExpr::Hd(motive)), Box::new(RExpr::Hd(g.nodes[c].h))))?;
            let sub = self.solve(run, goal2, splits, rewrites - 1)?;
            return Ok(Some(apps(RExpr::Global(subst_l), vec![RExpr::Blank, RExpr::Blank, RExpr::Blank, RExpr::Hd(motive), eq, sub])));
        }
        Ok(None)
    }

    /// A `Bool` scrutinee `n` in no constructor's class, decided by
    /// arithmetic over the facts in scope: `n = True`, else `n = False`,
    /// proved by `omega` (which hands a word's comparison bit to
    /// `bv_omega`) and joined to the graph as a hypothesis. The
    /// constructor's node, or `None` where neither is proved.
    fn decide_bit(&self, run: &mut Run, g: &mut Graph, n: NodeId) -> Option<NodeId> {
        let bool_ty = self.laws.bool_ty?;
        let h = g.nodes[n].h;
        let mark = run.trail.len();
        // Only a comparison is asked about: a word's bit is `bv_omega`'s,
        // `Nat`'s `leb`/`same` `omega`'s; any other `Bool` is no arithmetic.
        const WORD: [&str; 5] = ["unsigned_lt_bit", "unsigned_le_bit", "eq_bit", "signed_lt_bit", "signed_le_bit"];
        const NAT: [&str; 2] = ["leb", "same"];
        let decider = match self.host.view_request(run, h) {
            Ok(HeadView::Global(_, name, _)) => {
                let base = name.rsplit("::").next().unwrap_or(&name);
                if WORD.contains(&base) {
                    Decider::BvOmega
                } else if NAT.contains(&base) {
                    Decider::Omega
                } else {
                    run.restore(mark);
                    return None;
                }
            }
            _ => {
                run.restore(mark);
                return None;
            }
        };
        let ty = self.host.infer_request(run, &RExpr::Hd(h)).ok();
        let is_bool = ty.is_some_and(|ty| {
            self.host.view_request(run, ty).is_ok_and(|v| matches!(v, HeadView::Global(gr, _, _) if gr == bool_ty))
        });
        let ctors = match ty {
            Some(ty) if is_bool => self.host.ctors_request(run, ty).ok(),
            _ => None,
        };
        let Some(ctors) = ctors else {
            run.restore(mark);
            return None;
        };
        let facts: Vec<RExpr> = self.facts.iter().chain(g.arith.iter()).cloned().collect();
        for ctor in ctors.iter().filter_map(|c| c.ctor) {
            let attempt = run.trail.len();
            let Ok(goal) = self.host.as_type_request(run, &RExpr::Equation(Box::new(RExpr::Hd(h)), Box::new(RExpr::Hd(ctor)))) else {
                run.restore(attempt);
                continue;
            };
            match self.host.arith_request(run, goal, &facts, decider, self.span) {
                Ok(p) => {
                    trace!("decided {} by arithmetic", self.shown(run, h));
                    self.hyp(run, g, &RExpr::Hd(p), 0);
                    // The equation joins its sides at the next saturation.
                    self.saturate(g);
                    if let Some(c) = g.ctor_of[g.find(n)] {
                        return Some(c);
                    }
                }
                Err(_) => run.restore(attempt),
            }
        }
        None
    }

    /// What phase 2 may split, best first, each with the goal to split it
    /// in: a scrutinee both sides spell (each read as it is and one
    /// unfolding on), so both reduce together
    /// (issues/rule-fire-inner-scrutinee-split.md); an undecided `Nat::leb`
    /// / `Nat::same` the goal mentions or is stuck on; then the local each
    /// chain ends at, the blockers' first.
    fn split_candidates(&self, run: &mut Run, g: &mut Graph, at: usize, sites: &[Site], l: u64, r: u64) -> Vec<(u64, u64)> {
        let goal_of = |run: &mut Run, l: u64, r: u64| self.host.as_type_request(run, &RExpr::Equation(Box::new(RExpr::Hd(l)), Box::new(RExpr::Hd(r)))).ok();
        let mut out: Vec<(u64, u64)> = Vec::new();
        let mut seen: Vec<Rc<Term>> = Vec::new();
        let mut push = |run: &mut Run, out: &mut Vec<(u64, u64)>, goal: u64, s: u64| {
            let Some(t) = self.term_at(run, s, at) else { return };
            if !seen.contains(&t) {
                seen.push(t);
                out.push((goal, s));
            }
        };
        let undecided = |run: &mut Run, g: &mut Graph, s: u64| match self.node(run, g, s, 0) {
            Some(n) => g.ctor_of[g.find(n)].is_none(),
            None => true,
        };
        // Each side as written and one unfolding on.
        let readings = |run: &mut Run, side: u64| -> Vec<Type> {
            let mut out = Vec::new();
            let step = self.host.unfold_request(run, side).ok().or_else(|| self.host.spell_request(run, &RExpr::Hd(side)).ok());
            for h in std::iter::once(side).chain(step) {
                if let Some(t) = self.term_at(run, h, at)
                    && let Some((_, level)) = self.host.kernel_type(run, at, &t)
                {
                    out.push(Type::El { level, tm: t });
                }
            }
            out
        };
        let (lr, rr) = (readings(run, l), readings(run, r));
        for site in sites {
            for &s in &site.chain {
                let Some(t) = self.term_at(run, s, at) else { continue };
                if lr.iter().any(|x| x.mentions_local(&t)) && rr.iter().any(|x| x.mentions_local(&t)) && undecided(run, g, s) {
                    trace!("shared scrutinee {}", self.shown(run, s));
                    push(run, &mut out, site.goal, s);
                    break;
                }
            }
        }
        // Or one class: a scrutinee of each side's chain that the graph
        // (a lemma instance, a hypothesis) makes equal. A split of one
        // decides the other by its class.
        let nodes_of = |run: &mut Run, g: &mut Graph, left: bool| -> Vec<(u64, u64, NodeId)> {
            let mut out = Vec::new();
            for site in sites.iter().filter(|s| s.left == left) {
                for &s in &site.chain {
                    if let Some(n) = self.node(run, g, s, 0) {
                        out.push((site.goal, s, n));
                    }
                }
            }
            out
        };
        let (ls, rs) = (nodes_of(run, g, true), nodes_of(run, g, false));
        for &(goal2, s, n) in &ls {
            if g.ctor_of[g.find(n)].is_none() && rs.iter().any(|&(_, _, m)| g.same(n, m)) {
                trace!("scrutinee shared by its class {}", self.shown(run, s));
                push(run, &mut out, goal2, s);
                break;
            }
        }
        // Or one side's scrutinee is in a class with a term that spells the
        // other side's (`renamed.take(…)`, rewritten by a registered law to
        // `m.take(…).map(…)`, beside `m.load_ref(…)` stuck on `m.take(…)`):
        // that one split, both sides decide.
        let classes = g.classes();
        'sides: for (mine, theirs) in [(&ls, &rs), (&rs, &ls)] {
            for &(_, _, n) in mine.iter() {
                let Some(members) = classes.get(&g.find(n)) else { continue };
                for &(goal2, t, k) in theirs.iter() {
                    if g.ctor_of[g.find(k)].is_some() || g.same(n, k) {
                        continue;
                    }
                    let pat = Rc::clone(&g.nodes[k].term);
                    if members.iter().any(|&m| m != n && (Type::El { level: Level::constant(0), tm: Rc::clone(&g.nodes[m].term) }).mentions_local(&pat)) {
                        trace!("scrutinee spelled by the other side's class {}", self.shown(run, t));
                        push(run, &mut out, goal2, t);
                        break 'sides;
                    }
                }
            }
        }
        let mut decisions = Vec::new();
        self.find_decisions(run, l, 20, &mut decisions);
        self.find_decisions(run, r, 20, &mut decisions);
        for site in sites {
            if let Some(&last) = site.chain.last()
                && matches!(self.host.view_request(run, last), Ok(HeadView::Global(gr, _, _)) if self.is_decision(gr))
            {
                decisions.push(last);
            }
        }
        if !decisions.is_empty()
            && let Some(goal) = goal_of(run, l, r)
        {
            for d in decisions {
                if undecided(run, g, d) {
                    push(run, &mut out, goal, d);
                }
            }
        }
        // Then the local each chain ends at, in the old order: what the
        // sides' reduction is stuck on first.
        for blockers in [true, false] {
            for site in sites.iter().filter(|s| s.blocker == blockers) {
                if let Some(&last) = site.chain.last()
                    && matches!(self.host.view_request(run, last), Ok(HeadView::Local(_, args)) if args.is_empty())
                {
                    push(run, &mut out, site.goal, last);
                }
            }
        }
        out
    }

    /// The undecided-looking `Nat::leb` / `Nat::same` calls `h` spells,
    /// read without unfolding anything (as `bool_reflect` finds them).
    fn find_decisions(&self, run: &mut Run, h: u64, fuel: u32, out: &mut Vec<u64>) {
        if fuel == 0 || out.len() >= 8 {
            return;
        }
        let Ok(v) = self.host.view_request(run, h) else { return };
        let mut go = |run: &mut Run, hs: &[u64]| {
            for &x in hs {
                self.find_decisions(run, x, fuel - 1, out);
            }
        };
        match v {
            HeadView::Global(gr, _, args) => {
                if self.is_decision(gr) {
                    out.push(h);
                } else {
                    go(run, &args);
                }
            }
            HeadView::Eq(a, b) => go(run, &[a, b]),
            HeadView::Match(s) => go(run, &[s]),
            HeadView::Ctor(_, _, _, fs) => go(run, &fs),
            HeadView::Local(_, args) => go(run, &args),
            HeadView::Field(of, _, args) => {
                go(run, &[of]);
                go(run, &args);
            }
            _ => {}
        }
    }

    /// Split `goal` on `scrut`: a local with the hypotheses about it
    /// reverted first, anything else by `Cases` with its equation.
    fn split_on(&self, run: &mut Run, g: &mut Graph, goal: u64, scrut: u64, splits: u32, rewrites: u32) -> Result<RExpr, Fault> {
        let Some(n) = self.node(run, g, scrut, 0) else { return Err(ill("congruence: graph full")) };
        let e = RExpr::Hd(g.nodes[n].h);
        let is_local = matches!(&*g.nodes[n].term, Term::Var(_));
        // The hypotheses about a local go into the goal first, so each
        // branch reads them at its constructor.
        let reverted = if is_local { self.dependents(run, g, n) } else { Vec::new() };
        let mut target = goal;
        for &x in reverted.iter().rev() {
            target = self.host.revert_request(run, target, &RExpr::Local(x))?;
        }
        trace!("split {} reverting {} hypotheses", self.shown(run, scrut), reverted.len());
        let mark = run.trail.len();
        let split = self.host.cases_request(run, &e, target, false, false)?;
        // A record's one branch is the goal again: its fields were already
        // the record's projections.
        if split.branches.len() < 2 {
            run.restore(mark);
            return Err(ill("congruence: the blocking term is a record, which a split does not unblock"));
        }
        let mut proofs = Vec::with_capacity(split.branches.len());
        for b in &split.branches {
            if self.deadline_exceeded() {
                run.restore(mark);
                return Err(ill("congruence: exceeded the probe time limit"));
            }
            proofs.push(self.solve(run, b.goal, splits - 1, rewrites)?);
        }
        let closed = self.host.close_request(run, split.id, &proofs)?;
        Ok(reverted.iter().fold(RExpr::Hd(closed), |f, &x| RExpr::App(Box::new(f), Box::new(RExpr::Local(x)))))
    }

    /// `side` unfolded at its head until it spells the term `scrut` stands
    /// for (it may already).
    fn expose_to(&self, run: &mut Run, at: usize, side: u64, scrut: u64) -> Option<u64> {
        let pat = self.term_at(run, scrut, at)?;
        let mut h = side;
        for _ in 0..UNFOLD_FUEL {
            let t = self.term_at(run, h, at)?;
            let (_, level) = self.host.kernel_type(run, at, &t)?;
            if (Type::El { level, tm: t }).mentions_local(&pat) {
                return Some(h);
            }
            if self.host.is_unspellable_handle(run, h) {
                return None;
            }
            h = self.host.unfold_request(run, h).ok().or_else(|| self.host.spell_request(run, &RExpr::Hd(h)).ok())?;
        }
        None
    }

    /// Does the λ `h` stands for use its parameter?
    fn binds(&self, run: &Run, h: u64) -> bool {
        match run.held(h) {
            Ok((_, Held::Term(t, ..))) => match run.committed_tm(&t) {
                Some(Term::Lam { body, cod_level, .. }) => (Type::El { level: cod_level, tm: body }).mentions_local(&Term::Var(LocalVar(0))),
                _ => true,
            },
            _ => true,
        }
    }

    /// A handle to what the term `h` stands for is stuck on, at scope `at`.
    fn blocker(&self, run: &mut Run, at: usize, h: u64) -> Option<u64> {
        let t = self.term_at(run, h, at)?;
        let cx = run.cx(at).ok()?;
        let s = crate::goal_combinators::blocking_scrutinee(self.host, &cx, &t)?;
        let (ty, level) = self.host.kernel_type(run, at, &s)?;
        Some(run.issue(at, Held::Term((*s).clone(), ty, level)))
    }

    /// Is the type `ty` stands for opaque to `View`, or a negation spelled
    /// through `Not`? Either is read by its weak head normal form.
    fn negation_or_other(&self, run: &mut Run, ty: u64) -> bool {
        match self.host.view_request(run, ty) {
            Ok(HeadView::Other) => true,
            Ok(HeadView::Global(_, name, args)) => name == "Not" && args.len() == 1,
            _ => false,
        }
    }

    /// A handle, spelled for the trace.
    fn shown(&self, run: &Run, h: u64) -> String {
        match run.held(h) {
            Ok((at, Held::Term(t, ..))) => self.host.shown_tm(run, at, &t),
            Ok((at, Held::Type(t, _))) => self.host.shown_ty(run, at, &t),
            Err(_) => format!("#{h}"),
        }
    }

    /// The locals after the local `n` stands for whose types mention it, in
    /// context order (`let`s skipped).
    fn dependents(&self, run: &Run, g: &Graph, n: NodeId) -> Vec<u64> {
        let Term::Var(LocalVar(ix)) = &*g.nodes[n].term else { return Vec::new() };
        let len = run.len(g.at);
        let pos = len - 1 - *ix as usize;
        let mut out = Vec::new();
        for p in pos + 1..len {
            let Some(id) = run.local_at(g.at, p) else { continue };
            if run.let_local(id).is_some() {
                continue;
            }
            let (ty, _) = run.local_ty(g.at, p);
            if ty.mentions_local(&g.nodes[n].term) {
                out.push(id);
            }
        }
        out
    }

    /// Is `h`'s head a well-founded recursion's eliminator?
    fn wf_head(&self, run: &Run, h: u64) -> bool {
        let Ok((_, Held::Term(t, ..))) = run.held(h) else { return false };
        let Some(t) = run.committed_tm(&t) else { return false };
        let (head, _) = crate::spelling::app_spine(&t);
        matches!(head, Term::ElimWf { .. })
    }

    /// `h` past each `match` at its head whose scrutinee is a constructor
    /// or a literal.
    fn settle(&self, run: &mut Run, h: u64) -> u64 {
        let mut h = h;
        for _ in 0..UNFOLD_FUEL {
            if !self.redex(run, h, 4) {
                break;
            }
            let mark = run.trail.len();
            match self.iota(run, h).or_else(|| self.host.unfold_request(run, h).ok()).or_else(|| self.host.spell_request(run, &RExpr::Hd(h)).ok()) {
                Some(h2) if !self.wf_head(run, h2) => h = self.contracted(run, h2),
                Some(_) => {
                    run.restore(mark);
                    break;
                }
                None => {
                    run.restore(mark);
                    break;
                }
            }
        }
        h
    }

    /// The `match` `h` stands for at the constructor it is on (its
    /// scrutinee settled first where that is a `match` on one): the arm
    /// that constructor selects, applied to its fields as `View` reads them
    /// and β-contracted, so the payload reads as the source spells it (a
    /// spelling would leave it as the encoding's projections).
    fn iota(&self, run: &mut Run, h: u64) -> Option<u64> {
        let HeadView::Match(s) = self.host.view_request(run, h).ok()? else { return None };
        let s = match self.host.view_request(run, s).ok()? {
            HeadView::Match(_) => self.settle(run, s),
            _ => s,
        };
        // A constructor without fields has no payload to read: its arm is
        // what the spelling reaches anyway.
        let HeadView::Ctor(_, _, name, fields) = self.host.view_request(run, s).ok()? else { return None };
        if fields.is_empty() {
            return None;
        }
        let arms = self.host.arms_request(run, h).ok()?;
        if !arms.path.is_empty() {
            return None;
        }
        let &(_, arm) = arms.arms.iter().find(|(n, _)| *n == name)?;
        let e = apps(RExpr::Hd(arm), fields.iter().chain(&arms.args).map(|&f| RExpr::Hd(f)).collect());
        let (at, _) = run.held(h).ok()?;
        let mark = run.trail.len();
        let Ok(r) = self.host.reify(run, &e, at) else {
            run.restore(mark);
            return None;
        };
        let (Some(mut t), Some(ty)) = (run.committed_tm(&r.term), run.committed_ty(&r.ty)) else {
            run.restore(mark);
            return None;
        };
        while let Some(b) = crate::spelling::beta_head(&t) {
            t = b;
        }
        // The arm read as something other than a function of the payload:
        // the result is still a function where the `match` is none.
        let was_fn = matches!(run.held(h), Ok((_, Held::Term(_, hty, _))) if matches!(run.committed_ty(&hty), Some(Type::Pi { .. })));
        if matches!(ty, Type::Pi { .. }) != was_fn {
            run.restore(mark);
            return None;
        }
        Some(run.issue(at, Held::Term(t, ty, r.level)))
    }

    /// `h` with an arm's reads of a constructor's literal payload
    /// (`fst(snd(pair(…, pair(v, ⟨⟩))))`) contracted to the payload (`v`),
    /// so it meets the nodes the source spells.
    fn contracted(&self, run: &mut Run, h: u64) -> u64 {
        let Ok((at, Held::Term(t, ty, level))) = run.held(h) else { return h };
        let Some(t) = run.committed_tm(&t) else { return h };
        let t = Rc::new(t);
        let c = crate::spelling::contract_projections(&t);
        if Rc::ptr_eq(&c, &t) || *c == *t {
            return h;
        }
        run.issue(at, Held::Term((*c).clone(), ty, level))
    }

    /// Is `h` a `match` on a constructor or a literal, or on such a `match`
    /// (`depth` deep)?
    fn redex(&self, run: &mut Run, h: u64, depth: u32) -> bool {
        let Ok(HeadView::Match(s)) = self.host.view_request(run, h) else { return false };
        match self.host.view_request(run, s) {
            Ok(HeadView::Ctor(..) | HeadView::Lit(_)) => true,
            Ok(HeadView::Match(_)) if depth > 0 => self.redex(run, s, depth - 1),
            _ => false,
        }
    }

    /// Unfold `h`'s head (not its arguments) until a `match` stuck on a
    /// non-constructor shows: the term as unfolded and the scrutinee.
    fn expose_match(&self, run: &mut Run, h: u64) -> Option<(u64, u64)> {
        let mut h = h;
        for _ in 0..UNFOLD_FUEL {
            // A well-founded recursion's eliminator is the encoding, not a
            // `match` the source wrote: nothing past it reads as the goal.
            if self.wf_head(run, h) || self.host.is_unspellable_handle(run, h) {
                return None;
            }
            let step = |run: &mut Run, h: u64| {
                self.host.unfold_request(run, h).ok().or_else(|| self.host.spell_request(run, &RExpr::Hd(h)).ok())
            };
            match self.host.view_request(run, h).ok()? {
                HeadView::Match(s) => match self.host.view_request(run, s).ok()? {
                    HeadView::Ctor(..) | HeadView::Lit(_) => h = step(run, h)?,
                    _ => return Some((h, s)),
                },
                HeadView::Global(..) | HeadView::Field(..) | HeadView::Other => h = step(run, h)?,
                _ => return None,
            }
        }
        None
    }

    /// Facts passed to `omega`: caller hints, reflected arithmetic facts, and
    /// equations between distinct members of graph classes (capped at 48).
    fn arith_facts(&self, run: &mut Run, g: &Graph) -> Vec<RExpr> {
        let mut facts = self.facts.clone();
        facts.extend(g.arith.iter().cloned());
        for (_, members) in g.classes() {
            if members.len() < 2 || facts.len() > 48 {
                continue;
            }
            let first = members[0];
            for &m in &members[1..] {
                if let Ok(p) = self.explain_expr(run, g, first, m) {
                    facts.push(p);
                }
            }
        }
        facts
    }

    /// `omega` at a goal it may read: an order, or an equation at `Nat` or
    /// `Int`, with the graph's equations between such terms beside.
    fn arith(&self, run: &mut Run, g: &Graph, goal: u64, form: &GoalForm) -> Option<RExpr> {
        match form {
            GoalForm::Eq(l, _) => {
                let ty = self.host.infer_request(run, &RExpr::Hd(*l)).ok()?;
                match self.host.view_request(run, ty).ok()? {
                    HeadView::Global(_, name, _) if name == "Nat" || name == "Int" => {}
                    _ => return None,
                }
            }
            GoalForm::Other => {}
            _ => return None,
        }
        let facts = self.arith_facts(run, g);
        let mark = run.trail.len();
        match self.host.arith_request(run, goal, &facts, Decider::Omega, self.span) {
            Ok(h) => Some(RExpr::Hd(h)),
            Err(_) => {
                run.restore(mark);
                None
            }
        }
    }

    /// Goal-directed Nelson-Oppen bridge between congruence closure and `omega`:
    /// walk down matching-head applications/constructors/fields from `(l, r)`
    /// and ask `omega` to equate differing `Nat`/`Int` argument pairs.
    fn arith_bridge(&self, run: &mut Run, g: &mut Graph, l: NodeId, r: NodeId) -> bool {
        let mut visited = std::collections::HashSet::new();
        let mut facts: Option<Vec<RExpr>> = None;
        let mut budget = 4usize;
        self.arith_bridge_pair(run, g, l, r, 0, &mut visited, &mut facts, &mut budget)
    }

    fn arith_bridge_pair(
        &self,
        run: &mut Run,
        g: &mut Graph,
        a: NodeId,
        b: NodeId,
        depth: usize,
        visited: &mut std::collections::HashSet<(NodeId, NodeId)>,
        facts: &mut Option<Vec<RExpr>>,
        budget: &mut usize,
    ) -> bool {
        let (ra, rb) = (g.find(a), g.find(b));
        if ra == rb {
            return true;
        }
        if depth > 6 {
            return false;
        }
        let key = if ra < rb { (ra, rb) } else { (rb, ra) };
        if !visited.insert(key) {
            return false;
        }
        if depth > 0 {
            let is_arith = self
                .host
                .infer_request(run, &RExpr::Hd(g.nodes[a].h))
                .ok()
                .and_then(|ty| self.host.view_request(run, ty).ok())
                .is_some_and(|v| matches!(v, HeadView::Global(_, name, _) if name == "Nat" || name == "Int"));
            if is_arith {
                if *budget == 0 {
                    return false;
                }
                *budget -= 1;
                let Ok(eq_goal) = self.host.as_type_request(
                    run,
                    &RExpr::Equation(Box::new(RExpr::Hd(g.nodes[a].h)), Box::new(RExpr::Hd(g.nodes[b].h))),
                ) else {
                    return false;
                };
                let arith_facts = facts.get_or_insert_with(|| self.arith_facts(run, g));
                let mark = run.trail.len();
                return match self.host.arith_request(run, eq_goal, arith_facts, Decider::Omega, self.span) {
                    Ok(pf_h) => {
                        trace!("arith_bridge: proved {} = {}", self.shown(run, g.nodes[a].h), self.shown(run, g.nodes[b].h));
                        self.union(g, a, b, Just::Given(RExpr::Hd(pf_h)));
                        true
                    }
                    Err(e) => {
                        trace!("arith_bridge: failed {} = {}: {}", self.shown(run, g.nodes[a].h), self.shown(run, g.nodes[b].h), e.msg());
                        run.restore(mark);
                        false
                    }
                };
            }
        }
        let mut ma = Vec::new();
        let mut mb = Vec::new();
        for n in 0..g.nodes.len() {
            let r = g.find(n);
            if r == ra {
                ma.push(n);
            } else if r == rb {
                mb.push(n);
            }
        }
        for &na in &ma {
            for &nb in &mb {
                let mut diffs: Vec<(NodeId, NodeId)> = Vec::new();
                let mut compat = false;
                if let (Some((ha, aa)), Some((hb, ab))) = (g.nodes[na].app.clone(), g.nodes[nb].app.clone())
                    && g.same(ha, hb)
                    && aa.len() == ab.len()
                {
                    let kinds = g.nodes[na].squash_args.clone();
                    compat = true;
                    for (idx, (&(xa, da), &(xb, db))) in aa.iter().zip(ab.iter()).enumerate() {
                        if g.same(xa, xb) {
                            continue;
                        }
                        if da || db {
                            match kinds.as_ref().and_then(|ks| ks.get(idx)) {
                                Some(crate::rewrite::SpineArgKind::Squash) => continue,
                                Some(crate::rewrite::SpineArgKind::SquashDep) => diffs.push((xa, xb)),
                                _ => {
                                    compat = false;
                                    break;
                                }
                            }
                        } else {
                            diffs.push((xa, xb));
                        }
                    }
                } else if let (Some((ta, ia, fa)), Some((tb, ib, fb))) =
                    (g.nodes[na].ctor.clone(), g.nodes[nb].ctor.clone())
                    && ta == tb
                    && ia == ib
                    && fa.len() == fb.len()
                {
                    compat = true;
                    for (&xa, &xb) in fa.iter().zip(fb.iter()) {
                        if !g.same(xa, xb) {
                            diffs.push((xa, xb));
                        }
                    }
                } else if let (Some((fa, oa, _)), Some((fb, ob, _))) =
                    (g.nodes[na].field.clone(), g.nodes[nb].field.clone())
                    && fa == fb
                    && !g.same(oa, ob)
                {
                    compat = true;
                    diffs.push((oa, ob));
                }
                if compat
                    && !diffs.is_empty()
                    && diffs.into_iter().all(|(xa, xb)| {
                        self.arith_bridge_pair(run, g, xa, xb, depth + 1, visited, facts, budget)
                    })
                {
                    return true;
                }
            }
        }
        false
    }

    // -----------------------------------------------------------------
    // Loading hypotheses

    /// Load the graph's scope's locals and the handed facts; with `lemmas`,
    /// instances of the handed lemmas come later ([`Self::close_graph`]).
    fn load(&self, run: &mut Run, g: &mut Graph, _lemmas: bool) {
        let n = run.len(g.at);
        for p in 0..n {
            let Some(id) = run.local_at(g.at, p) else { continue };
            self.hyp(run, g, &RExpr::Local(id), 2);
        }
        // `let` aliases live in `run.lets` (ids `root..root + run.lets.len()`),
        // not in `gamma`; load their equations, negations, `False` and direct
        // assumptions at depth 0 without unpacking `let`-bound records.
        let root = run.len(0);
        for k in 0..run.lets.len() {
            let id = (root + k) as u64;
            self.hyp(run, g, &RExpr::Local(id), 0);
        }
        for f in self.facts.clone() {
            let Ok(s) = run.scope_of(&f) else { continue };
            if run.encloses(s, g.at) {
                self.hyp(run, g, &f, 2);
            }
        }
    }

    /// Read a proof `e` as a hypothesis: an equation, a disequality, `False`,
    /// or a record of them.
    fn hyp(&self, run: &mut Run, g: &mut Graph, e: &RExpr, depth: u32) {
        let mark = run.trail.len();
        let Ok(ty) = self.host.infer_request(run, e) else {
            run.restore(mark);
            return;
        };
        let ty_is_order = self.is_order_prop(run, ty);
        let view = match self.host.view_request(run, ty) {
            // `Other`, or `¬P` (a definition whose body is the arrow).
            Ok(HeadView::Other) | Ok(HeadView::Global(_, _, _)) if !ty_is_order && self.negation_or_other(run, ty) => match self.host.whnf_request(run, ty).and_then(|w| self.host.view_request(run, w)) {
                Ok(v) => v,
                Err(_) => return,
            },
            // A transparent alias of an equation (`SlotEmpty(ctrl, g, l)`,
            // `ctrl_byte_at(…) = 0x80`) is read as the equation, as `solve`
            // reads such a goal; any other definition stays a fact. Never WHNF
            // order predicates (`Nat::Lt(x, Nat::pow(2, 64))` forces unary 2^64).
            Ok(HeadView::Global(r, name, args)) if ty_is_order => HeadView::Global(r, name, args),
            Ok(HeadView::Global(r, name, args)) => match self.host.whnf_request(run, ty).and_then(|w| self.host.view_request(run, w)) {
                Ok(HeadView::Eq(l, r)) => HeadView::Eq(l, r),
                _ => HeadView::Global(r, name, args),
            },
            Ok(v) => v,
            Err(_) => return,
        };
        // Check whether this hypothesis satisfies any negation `¬P` already
        // in scope (`fails(e) : False`), before dispatching on its shape.
        // Never feed `Nat::fits`/`BitVec::fits` or unrelated order predicates
        // into full `defeq` (which unfolds `Nat::Le` / `2^64` into unary!).
        if g.clash.is_none() {
            let ty_is_fits = self.host.is_fits_handle(run, ty);
            for (neg_dom, neg_e) in &g.negs {
                if ty_is_order != self.is_order_prop(run, *neg_dom) {
                    continue;
                }
                if ty_is_fits || self.host.is_fits_handle(run, *neg_dom) {
                    continue;
                }
                if ty_is_order && !self.same_type_syntax(run, ty, *neg_dom) {
                    continue;
                }
                if self.host.defeq(run, &RExpr::Hd(ty), &RExpr::Hd(*neg_dom)).unwrap_or(false) {
                    g.clash = Some(Clash::False(RExpr::App(Box::new(neg_e.clone()), Box::new(e.clone()))));
                    return;
                }
            }
        }
        g.hyps.push((ty, e.clone()));
        match view {
            HeadView::Eq(l, r) => {
                if let (Some(a), Some(b)) = (self.node(run, g, l, READ_DEPTH), self.node(run, g, r, READ_DEPTH)) {
                    self.union(g, a, b, Just::Given(e.clone()));
                }
            }
            _ if self.is_false(run, ty) => {
                g.clash.get_or_insert(Clash::False(e.clone()));
            }
            HeadView::Pi(dom) => {
                // `¬(a = b)`: a non-dependent function from an equation to
                // `False`.
                let Ok((s, Held::Type(t, _))) = run.held(ty) else { return };
                let Ok(cx) = run.cx(s) else { return };
                let Ok(w) = self.host.goal_oracle().whnf_type(&cx.gamma, &t) else { return };
                let Type::Pi { cod, cod_level, .. } = w else { return };
                let Some(cod) = crate::unification::strengthen_ty(&cx.gamma, &cod, 1) else {
                    // A dependent `Π`: a left-inverse law, perhaps.
                    if let Some(law) = self.cancel_law(run, g, e, s, &cod) {
                        trace!("cancel law {}", self.shown(run, ty));
                        g.cancel_laws.push(law);
                    }
                    return;
                };
                let cod_h = run.issue(s, Held::Type(cod, cod_level));
                let is_false = self.is_false(run, cod_h);
                if !is_false {
                    return;
                }
                match self.host.view_request(run, dom) {
                    Ok(HeadView::Eq(l, r)) => {
                        if let (Some(a), Some(b)) = (self.node(run, g, l, READ_DEPTH), self.node(run, g, r, READ_DEPTH)) {
                            g.diseqs.push(Diseq { a, b, proof: e.clone() });
                        }
                    }
                    Ok(HeadView::Global(_, ref name, ref args)) if name == "And" && args.len() == 2 => {
                        self.register_neg_terms(run, g, dom, 4);
                    }
                    _ => {}
                }
                if g.clash.is_none() {
                    let dom_is_order = self.is_order_prop(run, dom);
                    let dom_is_fits = self.host.is_fits_handle(run, dom);
                    for (hyp_ty, hyp_e) in &g.hyps {
                        if dom_is_order != self.is_order_prop(run, *hyp_ty) {
                            continue;
                        }
                        if dom_is_fits || self.host.is_fits_handle(run, *hyp_ty) {
                            continue;
                        }
                        if dom_is_order && !self.same_type_syntax(run, *hyp_ty, dom) {
                            continue;
                        }
                        if self.host.defeq(run, &RExpr::Hd(*hyp_ty), &RExpr::Hd(dom)).unwrap_or(false) {
                            g.clash = Some(Clash::False(RExpr::App(Box::new(e.clone()), Box::new(hyp_e.clone()))));
                            return;
                        }
                    }
                }
                g.negs.push((dom, e.clone()));
            }
            HeadView::Global(..) if depth > 0 && !ty_is_order => {
                let mark = run.trail.len();
                match self.host.fields_request(run, e) {
                    Ok((_, fields)) => {
                        for (_, f) in fields {
                            self.hyp(run, g, &RExpr::Hd(f), depth - 1);
                        }
                    }
                    Err(_) => run.restore(mark),
                }
            }
            _ => {}
        }
    }

    // -----------------------------------------------------------------
    // Reading terms into nodes

    /// Fast syntactic equality on committed types, used before calling `defeq`
    /// on order predicates so `defeq` never unfolds `Nat::Le` / `2^64` into unary.
    fn same_type_syntax(&self, run: &Run, a: u64, b: u64) -> bool {
        let Ok((_, Held::Type(ta, _))) = run.held(a) else { return false };
        let Ok((_, Held::Type(tb, _))) = run.held(b) else { return false };
        match (run.committed_ty(&ta), run.committed_ty(&tb)) {
            (Some(ta), Some(tb)) => ta == tb,
            _ => false,
        }
    }

    /// The committed term `h` stands for, at scope `at`.
    fn term_at(&self, run: &Run, h: u64, at: usize) -> Option<Rc<Term>> {
        let (s, held) = run.held(h).ok()?;
        let Held::Term(t, ..) = held else { return None };
        let t = run.committed_tm(&t)?;
        if s == at {
            return Some(Rc::new(t));
        }
        if !run.encloses(s, at) {
            return None;
        }
        run.lift(s, at, |k| t.shift_local(k)).ok().map(Rc::new)
    }

    /// The node of the term `h` stands for, read into its parts up to
    /// `depth` levels; `None` past the budget or for a term outside the
    /// graph's scope.
    fn node(&self, run: &mut Run, g: &mut Graph, h: u64, depth: u32) -> Option<NodeId> {
        let t = self.term_at(run, h, g.at)?;
        let id = match g.lookup(&t) {
            Some(n) => n,
            None => {
                if g.nodes.len() >= NODE_BUDGET {
                    return None;
                }
                // Canonicalize convertible type-code nodes (`Type::Ty(_)`) on
                // interning so e.g. `CVar` and its unfolded `Sigma` share a
                // node id as dependent type arguments to polymorphic functions.
                let is_type_code = if let Ok((_, Held::Term(_, ty @ Type::Ty(_), lvl))) = run.held(h) {
                    let oracle = self.host.goal_oracle().bounded(64);
                    let gamma = &run.scopes[g.at].cx.gamma;
                    for &prev_id in &g.type_reps {
                        if let Ok((_, Held::Term(_, ref prev_ty, _))) = run.held(g.nodes[prev_id].h)
                            && *prev_ty == ty
                            && oracle
                                .convert_term(gamma, Layer::Prog, &t, &g.nodes[prev_id].term, &ty, &lvl)
                                .is_ok()
                        {
                            return Some(prev_id);
                        }
                    }
                    true
                } else {
                    false
                };
                // A handle of an enclosing scope is issued again at the
                // graph's, so every node's handle reads in one place.
                let h = if run.held(h).ok()?.0 == g.at {
                    h
                } else {
                    let (ty, level) = self.host.kernel_type(run, g.at, &t)?;
                    run.issue(g.at, Held::Term((*t).clone(), ty, level))
                };
                let id = g.nodes.len();
                g.nodes.push(Node { term: Rc::clone(&t), h, app: None, squash_args: None, ctor: None, field: None, global: None, global_ref: None, spelled: false, read: false });
                g.index.entry(shape(&t, 3)).or_default().push(id);
                g.parent.push(id);
                g.size.push(1);
                g.edge.push(None);
                g.ctor_of.push(None);
                if is_type_code && g.type_reps.len() < 32 {
                    g.type_reps.push(id);
                }
                // Any two terms of convertible `∥P∥` (`Type::Squash`) types are
                // definitionally equal (`TyView::Squash => Ok(())`); unify them
                // on interning via `Just::Defn` (`refl`) so congruence ignores
                // squashed proof arguments (`When::val`, `Vec::at`, ...).
                if matches!(run.held(h), Ok((_, Held::Term(_, Type::Squash { .. }, _)))) {
                    let mut merged = false;
                    for &prev_id in &g.squash_reps {
                        if self.host.defeq(run, &RExpr::Hd(h), &RExpr::Hd(g.nodes[prev_id].h)).unwrap_or(false) {
                            self.union(g, id, prev_id, Just::Defn);
                            merged = true;
                            break;
                        }
                    }
                    if !merged {
                        g.squash_reps.push(id);
                    }
                }
                id
            }
        };
        if depth == 0 || g.nodes[id].read {
            return Some(id);
        }
        g.nodes[id].read = true;
        let h = g.nodes[id].h;
        match self.host.view_request(run, h).ok() {
            Some(HeadView::Ctor(ty, idx, _, fields)) => {
                let n = fields.len();
                let fs: Vec<NodeId> = fields.iter().filter_map(|&f| self.node(run, g, f, depth - 1)).collect();
                if fs.len() == n {
                    g.nodes[id].ctor = Some((ty, idx, fs));
                    let root = g.find(id);
                    match g.ctor_of[root] {
                        None => g.ctor_of[root] = Some(id),
                        Some(c) if c != id => self.meet_ctors(g, c, id),
                        Some(_) => {}
                    }
                }
            }
            Some(HeadView::Global(gr, name, _)) => {
                g.nodes[id].global = Some(name);
                g.nodes[id].global_ref = Some(gr);
            }
            // A field read with no projection definition: its trigger is the
            // field's name (`Engine::pattern_head_opened`), so a local
            // `∀ idx, slot_at(slots2, idx).key = …` meets `slot_at(…).key`.
            // The record is read into a node of its own, so a lemma about it
            // (`slot_at(xs.put(i, e), j) = …`) meets it and equal records'
            // reads of one field are one class (`Just::FieldCong`).
            Some(HeadView::Field(o, name, args)) => {
                g.nodes[id].global = Some(format!(".{name}"));
                if args.is_empty()
                    && let Some(on) = self.node(run, g, o, depth - 1)
                {
                    let info = self.host.field_read_record(&run.scopes[g.at].cx, &t).map(|(_, rec, idx)| {
                        (run.global_ref(GlobalKey::Type(rec.tag)), idx)
                    });
                    g.nodes[id].field = Some((name, on, info));
                }
            }
            _ => {}
        }
        if let Ok(sp) = self.host.spine_request(run, h)
            && !sp.args.is_empty()
        {
            let head = self.node(run, g, sp.head, 0)?;
            let squash_args = self.host.squash_spine_kinds(run, h, &sp);
            let mut args = Vec::with_capacity(sp.args.len());
            for (idx, (a, dependent)) in sp.args.into_iter().enumerate() {
                let expand = !dependent
                    || squash_args
                        .as_ref()
                        .is_some_and(|ks| ks[idx] == crate::rewrite::SpineArgKind::SquashDep);
                let n = if expand { self.node(run, g, a, depth - 1) } else { self.node(run, g, a, 0) };
                args.push((n?, dependent));
            }
            g.nodes[id].app = Some((head, args));
            g.nodes[id].squash_args = squash_args;
        }
        Some(id)
    }

    // -----------------------------------------------------------------
    // Union, congruence and the constructors' laws

    fn union(&self, g: &mut Graph, a: NodeId, b: NodeId, why: Just) {
        g.pending.push((a, b, why));
    }

    /// Close the graph: merge, spell, instantiate lemmas, merge again.
    /// Stops as soon as a clash appears or `target` `(l, r)` joins one class.
    fn close_graph(&self, run: &mut Run, g: &mut Graph, lemmas: bool, target: Option<(NodeId, NodeId)>) {
        let done = |g: &mut Graph| g.clash.is_some() || target.is_some_and(|(a, b)| g.same(a, b));
        self.saturate(g);
        self.check_negs(run, g);
        if done(g) {
            return;
        }
        for _ in 0..SPELL_ROUNDS {
            if done(g) {
                return;
            }
            let spelled = self.spell_round(run, g);
            let reflected = self.reflect_round(run, g);
            let cancelled = self.cancel_round(run, g);
            self.saturate(g);
            self.check_negs(run, g);
            if done(g) || !(spelled || reflected || cancelled) {
                break;
            }
        }
        if lemmas && !done(g) && !self.lemmas.is_empty() {
            for _ in 0..2 {
                if !self.instantiate(run, g, target) {
                    break;
                }
                self.saturate(g);
                self.check_negs(run, g);
                if done(g) {
                    return;
                }
                // An instance may decide a connective or meet a law.
                if self.reflect_round(run, g) | self.cancel_round(run, g) {
                    self.saturate(g);
                    self.check_negs(run, g);
                    if done(g) {
                        return;
                    }
                }
            }
        }
    }

    /// Merge the pending pairs, closing under congruence and the
    /// constructors' laws, until nothing changes or a clash is found.
    fn saturate(&self, g: &mut Graph) {
        loop {
            while let Some((a, b, why)) = g.pending.pop() {
                let (ra, rb) = (g.find(a), g.find(b));
                if ra == rb {
                    continue;
                }
                // The smaller class goes under the larger; its proof tree
                // is rerooted at its node, which then hangs on the other.
                let (a, b, ra, rb, turned) = if g.size[ra] > g.size[rb] { (b, a, rb, ra, true) } else { (a, b, ra, rb, false) };
                g.reroot(a);
                g.edge[a] = Some(Edge { to: b, why, turned });
                g.parent[ra] = rb;
                g.size[rb] += g.size[ra];
                match (g.ctor_of[ra], g.ctor_of[rb]) {
                    (Some(ca), Some(cb)) => self.meet_ctors(g, ca, cb),
                    (Some(ca), None) => g.ctor_of[rb] = Some(ca),
                    _ => {}
                }
                if g.clash.is_some() {
                    return;
                }
            }
            if !self.congruences(g) {
                break;
            }
        }
        for d in &g.diseqs {
            if g.same(d.a, d.b) {
                g.clash = Some(Clash::Diseq(d.proof.clone(), d.a, d.b));
                return;
            }
        }
    }

    /// Add equality terms occurring inside a negated conjunction `(A ∧ B) → False`
    /// to the graph so congruence closure can join them.
    fn register_neg_terms(&self, run: &mut Run, g: &mut Graph, dom: u64, depth: usize) {
        if depth == 0 {
            return;
        }
        match self.host.view_request(run, dom) {
            Ok(HeadView::Eq(l, r)) => {
                let _ = self.node(run, g, l, READ_DEPTH);
                let _ = self.node(run, g, r, READ_DEPTH);
            }
            Ok(HeadView::Global(_, ref name, ref args)) if name == "And" && args.len() == 2 => {
                let (a, b) = (args[0], args[1]);
                self.register_neg_terms(run, g, a, depth - 1);
                self.register_neg_terms(run, g, b, depth - 1);
            }
            _ => {}
        }
    }

    /// Discharge any negated conjunction `ne : (A ∧ B) → False` in `g.negs`
    /// whose conjuncts are all proved in `g` (via congruence closure, `refl`,
    /// or hypotheses in `g.hyps`).
    fn check_negs(&self, run: &mut Run, g: &mut Graph) {
        if g.clash.is_some() || g.negs.is_empty() || self.laws.and_curry.is_none() {
            return;
        }
        for (dom, neg_e) in g.negs.clone() {
            if let Ok(HeadView::Global(_, ref name, ref args)) = self.host.view_request(run, dom)
                && name == "And"
                && args.len() == 2
                && let Some(falsum) = self.discharge_neg(run, g, dom, neg_e, 4)
            {
                g.clash = Some(Clash::False(falsum));
                return;
            }
        }
    }

    /// Given `f : dom → R`, discharge `dom` (either a conjunction tree via
    /// `logic::and_curry` or a single provable conjunct) to obtain a proof of `R`.
    fn discharge_neg(&self, run: &mut Run, g: &Graph, dom: u64, f: RExpr, depth: usize) -> Option<RExpr> {
        if depth > 0
            && let Ok(HeadView::Global(_, ref name, ref args)) = self.host.view_request(run, dom)
            && name == "And"
            && args.len() == 2
        {
            let and_curry = self.laws.and_curry?;
            let (p, q) = (args[0], args[1]);
            let curried = apps(RExpr::Global(and_curry), vec![RExpr::Hd(p), RExpr::Hd(q), RExpr::Blank, f]);
            let q_to_r = self.discharge_neg(run, g, p, curried, depth - 1)?;
            return self.discharge_neg(run, g, q, q_to_r, depth - 1);
        }
        let arg = self.prove_conj_atom(run, g, dom)?;
        Some(RExpr::App(Box::new(f), Box::new(arg)))
    }

    /// Prove a single conjunct inside a negated conjunction from `g`: an
    /// equation by congruence closure or `refl`, or any proposition by a
    /// matching hypothesis in `g.hyps`.
    fn prove_conj_atom(&self, run: &mut Run, g: &Graph, dom: u64) -> Option<RExpr> {
        if let Ok(HeadView::Eq(l, r)) = self.host.view_request(run, dom) {
            if let Some(a) = self.term_at(run, l, g.at).and_then(|t| g.lookup(&t))
                && let Some(b) = self.term_at(run, r, g.at).and_then(|t| g.lookup(&t))
                && g.same(a, b)
            {
                return self.explain_expr(run, g, a, b).ok();
            }
            if self.host.defeq_at(run, g.at, &RExpr::Hd(l), &RExpr::Hd(r)).unwrap_or(false) {
                return Some(apps(RExpr::Global(self.laws.rfl), vec![RExpr::Blank, RExpr::Hd(l)]));
            }
            return None;
        }
        let dom_is_order = self.is_order_prop(run, dom);
        let dom_is_fits = self.host.is_fits_handle(run, dom);
        for (hyp_ty, hyp_e) in &g.hyps {
            if dom_is_order != self.is_order_prop(run, *hyp_ty) {
                continue;
            }
            if dom_is_fits || self.host.is_fits_handle(run, *hyp_ty) {
                continue;
            }
            if dom_is_order && !self.same_type_syntax(run, *hyp_ty, dom) {
                continue;
            }
            if self.host.defeq(run, &RExpr::Hd(*hyp_ty), &RExpr::Hd(dom)).unwrap_or(false) {
                return Some(hyp_e.clone());
            }
        }
        None
    }

    /// Two constructor values in one class: their fields' classes one, or a
    /// clash for two different constructors of one type.
    fn meet_ctors(&self, g: &mut Graph, ca: NodeId, cb: NodeId) {
        let (Some((ta, ia, fa)), Some((tb, ib, fb))) = (g.nodes[ca].ctor.clone(), g.nodes[cb].ctor.clone()) else { return };
        if ta != tb {
            return;
        }
        if ia != ib {
            g.clash = Some(Clash::Ctors(ca, cb));
            return;
        }
        for (k, (x, y)) in fa.iter().zip(fb.iter()).enumerate() {
            if !g.same(*x, *y) {
                g.pending.push((*x, *y, Just::Inj { lhs: ca, rhs: cb, k: k as u64 }));
            }
        }
    }

    /// One pass of congruence: applications with one head class and their
    /// non-dependent arguments one class pairwise (dependent ones one node)
    /// are queued. Whether any was.
    fn congruences(&self, g: &mut Graph) -> bool {
        #[derive(Hash, PartialEq, Eq)]
        enum SquashSigArg {
            Class(NodeId),
            Rigid(NodeId),
            Squash,
        }
        let mut sigs: HashMap<(NodeId, Vec<usize>), NodeId> = HashMap::new();
        let mut squash_sigs: HashMap<(NodeId, Vec<SquashSigArg>), NodeId> = HashMap::new();
        let mut ctors: HashMap<(u64, u64, Vec<NodeId>), NodeId> = HashMap::new();
        let mut reads: HashMap<(String, NodeId), NodeId> = HashMap::new();
        let mut found = false;
        for n in 0..g.nodes.len() {
            if g.nodes[n].app.is_none()
                && let Some((name, o, info)) = &g.nodes[n].field
            {
                let root = g.find(*o);
                let key = (name.clone(), root);
                match reads.get(&key) {
                    Some(&m) => {
                        if !g.same(m, n) {
                            g.pending.push((m, n, Just::FieldCong));
                            found = true;
                        }
                    }
                    None => {
                        reads.insert(key, n);
                    }
                }
                if let Some((fty, fidx)) = *info
                    && let Some(c) = g.ctor_of[root]
                    && let Some((cty, 0, fs)) = &g.nodes[c].ctor
                    && *cty == fty
                    && let Some(&fval) = fs.get(fidx)
                    && !g.same(n, fval)
                {
                    g.pending.push((n, fval, Just::FieldBeta { ctor: c }));
                    found = true;
                }
                continue;
            }
            // A constructor value is no application (its encoding has no
            // spine): congruent by its fields.
            if g.nodes[n].app.is_none()
                && let Some((ty, idx, fs)) = &g.nodes[n].ctor
                && !fs.is_empty()
            {
                let key = (*ty, *idx, fs.iter().map(|&f| g.find(f)).collect());
                match ctors.get(&key) {
                    Some(&m) => {
                        if !g.same(m, n) {
                            g.pending.push((m, n, Just::CtorCong));
                            found = true;
                        }
                    }
                    None => {
                        ctors.insert(key, n);
                    }
                }
                continue;
            }
            let Some((head, args)) = &g.nodes[n].app else { continue };
            if let Some(kinds) = &g.nodes[n].squash_args {
                let skey = (
                    *head,
                    args.iter()
                        .zip(kinds.iter())
                        .map(|(&(a, _), &k)| match k {
                            crate::rewrite::SpineArgKind::Plain | crate::rewrite::SpineArgKind::SquashDep => {
                                SquashSigArg::Class(g.find(a))
                            }
                            crate::rewrite::SpineArgKind::Rigid => SquashSigArg::Rigid(a),
                            crate::rewrite::SpineArgKind::Squash => SquashSigArg::Squash,
                        })
                        .collect(),
                );
                match squash_sigs.get(&skey) {
                    Some(&m) => {
                        if !g.same(m, n) {
                            g.pending.push((m, n, Just::SquashCong));
                            found = true;
                        }
                    }
                    None => {
                        squash_sigs.insert(skey, n);
                    }
                }
            }
            let key = (g.find(*head), args.iter().map(|&(a, dep)| if dep { usize::MAX - a } else { g.find(a) }).collect());
            match sigs.get(&key) {
                Some(&m) => {
                    if !g.same(m, n) {
                        g.pending.push((m, n, Just::Cong));
                        found = true;
                    }
                }
                None => {
                    sigs.insert(key, n);
                }
            }
        }
        found
    }

    /// Spell each call and field read once: where the spelling is a call,
    /// a local or a value (not a stuck `match`), it joins the node's class.
    /// Whether any node was added.
    fn spell_round(&self, run: &mut Run, g: &mut Graph) -> bool {
        let before = g.nodes.len();
        for n in 0..before {
            if g.nodes[n].spelled || g.nodes[n].ctor.is_some() || !g.nodes[n].read {
                continue;
            }
            g.nodes[n].spelled = true;
            let h = g.nodes[n].h;
            let spellable = !self.host.is_unspellable_handle(run, h)
                && (matches!(self.host.view_request(run, h), Ok(HeadView::Global(..) | HeadView::Field(..)))
                    || crate::spelling::proj_of(&g.nodes[n].term).is_some());
            if !spellable {
                continue;
            }
            let mark = run.trail.len();
            let Ok(s) = self.host.spell_request(run, &RExpr::Hd(h)) else {
                run.restore(mark);
                continue;
            };
            let keep = match self.host.view_request(run, s) {
                Ok(HeadView::Global(..) | HeadView::Ctor(..) | HeadView::Local(..) | HeadView::Lit(_) | HeadView::Field(..)) => true,
                // A call `View` reads as nothing more (`r.there(b)`, a
                // `Renaming`'s method): applied to arguments, a global or a
                // record's field at its head.
                Ok(HeadView::Other) => self.term_at(run, s, g.at).is_some_and(|t| {
                    let (head, args) = crate::spelling::app_spine(&t);
                    !args.is_empty() && (matches!(head, Term::GlobalTm { .. }) || crate::spelling::proj_of(head).is_some())
                }),
                _ => false,
            };
            if !keep {
                continue;
            }
            if let Some(m) = self.node(run, g, s, READ_DEPTH / 2) {
                self.union(g, n, m, Just::Defn);
            }
        }
        g.nodes.len() > before
    }

    // -----------------------------------------------------------------
    // Reflection and cancellation

    /// Read each connective or comparison whose class has a `Bool`
    /// constructor (as `bool_reflect` did on the coordinator's side):
    /// `!b = True` is `b = False`, `(a && b) = True` both `True`,
    /// `(a || b) = False` both `False`, `a.same(b)` an equation or a
    /// disequality, `a.leb(b)` an order for `omega`. Every derived fact is a
    /// law applied to the class's explanation. Whether any was derived.
    fn reflect_round(&self, run: &mut Run, g: &mut Graph) -> bool {
        let Some(bool_ty) = self.laws.bool_ty else { return false };
        let mut todo = Vec::new();
        for n in 0..g.nodes.len() {
            let Some(op) = g.nodes[n].global_ref.and_then(|r| self.op(r)) else { continue };
            if g.reflected.contains(&n) {
                continue;
            }
            let Some(c) = g.ctor_of[g.find(n)] else { continue };
            match &g.nodes[c].ctor {
                Some((ty, idx, fs)) if *ty == bool_ty && fs.is_empty() => todo.push((n, c, op, *idx == 1)),
                _ => {}
            }
        }
        let mut derived = false;
        for (n, c, op, val) in todo {
            g.reflected.push(n);
            let Some((_, args)) = g.nodes[n].app.clone() else { continue };
            let xs: Vec<RExpr> = args.iter().filter(|(_, dep)| !dep).map(|&(a, _)| RExpr::Hd(g.nodes[a].h)).collect();
            let laws: Vec<(Option<u64>, bool)> = match (op, val, xs.len()) {
                (Op::Not, true, 1) => vec![(self.laws.not_true, false)],
                (Op::Not, false, 1) => vec![(self.laws.not_false, false)],
                (Op::And, true, 2) => vec![(self.laws.and_left, false), (self.laws.and_right, false)],
                (Op::Or, false, 2) => vec![(self.laws.or_left, false), (self.laws.or_right, false)],
                (Op::Leb, true, 2) => vec![(self.laws.le_of_leb, true)],
                (Op::Leb, false, 2) => vec![(self.laws.not_le_of_leb, true)],
                (Op::Same, true, 2) => vec![(self.laws.same_sound, false)],
                (Op::Same, false, 2) => vec![(self.laws.ne_of_same, true)],
                _ => continue,
            };
            let mark = run.trail.len();
            let Ok(p) = self.explain_expr(run, g, n, c) else {
                run.restore(mark);
                continue;
            };
            trace!("reflect {} = {val}", self.shown(run, g.nodes[n].h));
            for (law, arith) in laws {
                let Some(law) = law else { continue };
                let fact = apps(RExpr::Global(law), xs.iter().cloned().chain([p.clone()]).collect());
                if arith {
                    g.arith.push(fact.clone());
                }
                // An equation joins its sides, a disequality is read as one;
                // an order is `omega`'s alone.
                self.hyp(run, g, &fact, 0);
                derived = true;
            }
        }
        derived
    }

    /// A left-inverse law `∀x, G(F(x)) = x` (either way round) read off the
    /// proof `e` at scope `s`, whose type is a `Π` with codomain `cod` (under
    /// its binder): `F`'s head and leading arguments, at the graph's scope.
    fn cancel_law(&self, run: &mut Run, g: &Graph, e: &RExpr, s: usize, cod: &Type) -> Option<CancelLaw> {
        let cod = if s == g.at { cod.clone() } else { run.lift(s, g.at, |k| cod.shift_local_above(k, 1)).ok()? };
        let Type::Id { lhs, rhs, .. } = cod else { return None };
        let x = Term::Var(LocalVar(0));
        let outer = if *rhs == x {
            lhs
        } else if *lhs == x {
            rhs
        } else {
            return None;
        };
        let (ghead, gargs) = crate::spelling::app_spine(&outer);
        let ghead = ghead.clone();
        let inner = gargs.last()?;
        let (head, fargs) = crate::spelling::app_spine(inner);
        let (last, prefix) = fargs.split_last()?;
        if ***last != x {
            return None;
        }
        let head = head.clone();
        let prefix: Vec<Term> = prefix.iter().map(|t| (***t).clone()).collect();
        // `F` itself must not mention the bound variable.
        let probe = |t: &Term| (Type::El { level: Level::constant(0), tm: Rc::new(t.clone()) }).mentions_local(&x);
        if probe(&head) || prefix.iter().any(probe) || probe(&ghead) {
            return None;
        }
        Some(CancelLaw { proof: e.clone(), head, prefix, outer: ghead })
    }

    /// Apply each left-inverse law at every call `F(a)` whose class holds
    /// another call `F(b)` of the same head, so `G(F(a)) = a` and
    /// `G(F(b)) = b` make `a` and `b` one class by congruence (as
    /// `inj_cancel` did on the coordinator's side). Whether any was.
    fn cancel_round(&self, run: &mut Run, g: &mut Graph) -> bool {
        if g.cancel_laws.is_empty() {
            return false;
        }
        let mut added = false;
        let classes = g.classes();
        for li in 0..g.cancel_laws.len() {
            let law = g.cancel_laws[li].clone();
            let matching: Vec<(NodeId, NodeId)> = (0..g.nodes.len())
                .filter_map(|n| {
                    let (h, args) = g.nodes[n].app.as_ref()?;
                    let (&(a, dep), prefix) = args.split_last()?;
                    if dep || prefix.len() != law.prefix.len() || g.nodes[*h].term.shift_local(1) != law.head {
                        return None;
                    }
                    prefix.iter().zip(&law.prefix).all(|(&(p, _), q)| g.nodes[p].term.shift_local(1) == *q).then_some((n, a))
                })
                .collect();
            for &(n, a) in &matching {
                if g.cancel_made.contains(&n) || g.cancelled.contains(&(li, n)) || g.instances >= INSTANCE_BUDGET {
                    continue;
                }
                // Only an injectivity question (another `F(b)` in the class)
                // or a cancellation the graph spells (`G` applied to a
                // member of the class): not every call of `F`.
                let root = g.find(n);
                let paired = classes.get(&root).is_some_and(|ms| ms.iter().any(|&m| m != n && matching.iter().any(|&(k, _)| k == m)));
                let spelled = !paired
                    && (0..g.nodes.len()).any(|p| {
                        g.nodes[p].app.as_ref().is_some_and(|(h, args)| {
                            args.last().is_some_and(|&(x, _)| g.find(x) == root) && g.nodes[*h].term.shift_local(1) == law.outer
                        })
                    });
                if !paired && !spelled {
                    continue;
                }
                g.cancelled.push((li, n));
                g.instances += 1;
                let inst = RExpr::App(Box::new(law.proof.clone()), Box::new(RExpr::Hd(g.nodes[a].h)));
                trace!("cancel at {}", self.shown(run, g.nodes[n].h));
                let before = g.nodes.len();
                self.hyp(run, g, &inst, 0);
                g.cancel_made.extend(before..g.nodes.len());
                added = true;
            }
        }
        added
    }

    // -----------------------------------------------------------------
    // Lemma instances

    /// Instantiate each handed lemma `∀ x…, P… → l = r` at every node whose
    /// call `l` matches, proving its premises by refutation or `omega`.
    /// Whether an instance was added.
    fn instantiate(&self, run: &mut Run, g: &mut Graph, target: Option<(NodeId, NodeId)>) -> bool {
        let mut added = false;
        for (li, (lemma, n)) in self.lemmas.clone().into_iter().enumerate() {
            if self.deadline_exceeded() {
                return added;
            }
            // The pattern's head: the lemma at fresh holes, its conclusion's
            // left side.
            let cached = self.heads.borrow().get(&li).cloned();
            let head = match cached {
                Some(h) => h,
                None => {
                    let mark = run.trail.len();
                    let h = self.pattern_head(run, g, &lemma, n);
                    run.restore(mark);
                    self.heads.borrow_mut().insert(li, h.clone());
                    h
                }
            };
            let Some(head) = head else { continue };
            let candidates: Vec<NodeId> = (0..g.nodes.len()).filter(|&k| g.nodes[k].global.as_deref() == Some(head.as_str())).collect();
            trace!("  lemma {li} head {head}: {} candidates of {} nodes", candidates.len(), g.nodes.len());
            for k in candidates {
                if g.instances >= INSTANCE_BUDGET || self.deadline_exceeded() {
                    return added;
                }
                if g.instanced.contains(&(li, k)) {
                    continue;
                }
                g.instanced.push((li, k));
                // The call as it stands, then with its arguments read as
                // other members of their classes: matching modulo the
                // graph, as E-matching does (`nth(set(…).args, k)` meets
                // `nth(update(xs, i, f), k)` through `set(…).args`'s class).
                for target_h in self.variants(run, g, k) {
                    let mark = run.trail.len();
                    match self.instance_at(run, g, &lemma, n, target_h) {
                        Some((proof, l, r)) => {
                            let at_k = if target_h == g.nodes[k].h { Some(k) } else { self.node(run, g, target_h, READ_DEPTH) };
                            if let (Some(t), Some(a), Some(b)) = (at_k, self.node(run, g, l, READ_DEPTH), self.node(run, g, r, READ_DEPTH)) {
                                trace!("    instance at {}", self.shown(run, target_h));
                                g.instances += 1;
                                if t != a {
                                    self.union(g, t, a, Just::Defn);
                                }
                                self.union(g, a, b, Just::Given(proof));
                                added = true;
                                self.saturate(g);
                                if g.clash.is_some() || target.is_some_and(|(x, y)| g.same(x, y)) {
                                    return true;
                                }
                                break;
                            }
                        }
                        None => run.restore(mark),
                    }
                }
            }
        }
        added
    }

    /// Handles to node `k`'s call and to the calls its arguments' other
    /// class members make of it (a bounded product, the node's own
    /// arguments first). The others are congruent to `k`, so an instance
    /// at one closes over `k` too.
    fn variants(&self, run: &mut Run, g: &Graph, k: NodeId) -> Vec<u64> {
        const VARIANTS: usize = 12;
        let mut out = vec![g.nodes[k].h];
        let Some((head, args)) = g.nodes[k].app.clone() else { return out };
        let classes = g.classes();
        let choices: Vec<Vec<NodeId>> = args
            .iter()
            .map(|&(a, dependent)| {
                let mut c = vec![a];
                if !dependent && let Some(ms) = classes.get(&g.find(a)) {
                    // Prefer compound/constructor members first (e.g. `update(xs, i, f)`),
                    // then atomic/local members so non-linear patterns like
                    // `ctrl_at(ctrl.put(g0, w), g0)` match `ctrl_at(ctrl.put(g0, w), g)`
                    // when `g = g0` is in the graph.
                    c.extend(ms.iter().copied().filter(|&m| {
                        m != a && (g.nodes[m].app.is_some() || g.nodes[m].ctor.is_some()) && !g.cancel_made.contains(&m)
                    }));
                    let is_bare_local = |id: NodeId| {
                        g.nodes[id].app.is_none()
                            && g.nodes[id].ctor.is_none()
                            && matches!(run.held(g.nodes[id].h), Ok((_, Held::Term(Term::Var(_), _, _))))
                    };
                    if is_bare_local(a) {
                        c.extend(ms.iter().copied().filter(|&m| {
                            m != a && is_bare_local(m) && !g.cancel_made.contains(&m)
                        }));
                    }
                }
                c
            })
            .collect();
        let mut picks = vec![0usize; choices.len()];
        'next: loop {
            // Advance the odometer, the last argument fastest.
            let mut i = choices.len();
            loop {
                if i == 0 {
                    break 'next;
                }
                i -= 1;
                picks[i] += 1;
                if picks[i] < choices[i].len() {
                    break;
                }
                picks[i] = 0;
            }
            let e = apps(RExpr::Hd(g.nodes[head].h), picks.iter().zip(&choices).map(|(&p, c)| RExpr::Hd(g.nodes[c[p]].h)).collect());
            let mark = run.trail.len();
            match self.host.reify(run, &e, g.at) {
                Ok(r) => match (run.committed_tm(&r.term), run.committed_ty(&r.ty)) {
                    (Some(t), Some(ty)) => out.push(run.issue(g.at, Held::Term(t, ty, r.level))),
                    _ => run.restore(mark),
                },
                Err(_) => run.restore(mark),
            }
            if out.len() >= VARIANTS {
                break;
            }
        }
        out
    }

    /// The name of the global the left side of `lemma`'s conclusion calls.
    ///
    /// Read off the lemma's type itself: `View` answers nothing about a
    /// term that still mentions the holes an instance would be made of.
    fn pattern_head(&self, run: &mut Run, g: &Graph, lemma: &RExpr, n: usize) -> Option<String> {
        let mark = run.trail.len();
        if let Some(h) = self.pattern_head_spine(run, g, lemma, n) {
            return Some(h);
        }
        run.restore(mark);
        self.pattern_head_opened(run, lemma, n)
    }

    /// [`Self::pattern_head`] for a left side whose kernel head is not a
    /// constant — a field read, `slot_at(slots2, idx).key` in a local
    /// `∀ idx, slot_at(slots2, idx).key = slot_at(slots, idx).key`: the
    /// lemma's binders opened as locals, and the left side's head read by
    /// `View`, which names a field read by its projection the way
    /// [`Self::node`] names a node's.
    fn pattern_head_opened(&self, run: &mut Run, lemma: &RExpr, n: usize) -> Option<String> {
        let mut ty = self.host.infer_request(run, lemma).ok()?;
        for _ in 0..n {
            ty = self.host.open_request(run, ty, "x".into()).ok()?.body;
        }
        let HeadView::Eq(l, _) = self.host.view_request(run, ty).ok()? else {
            trace!("  pattern: not an equation {}", self.shown(run, ty));
            return None;
        };
        match self.host.view_request(run, l).ok()? {
            HeadView::Global(_, name, _) => Some(name),
            HeadView::Field(_, name, _) => Some(format!(".{name}")),
            v => {
                trace!("  pattern: no global head {} ({v:?})", self.shown(run, l));
                None
            }
        }
    }

    fn pattern_head_spine(&self, run: &mut Run, g: &Graph, lemma: &RExpr, n: usize) -> Option<String> {
        let r = self.host.reify(run, lemma, g.at).ok()?;
        let mut ty = run.committed_ty(&run.partial_ty(&r.ty))?;
        for _ in 0..n {
            let Type::Pi { cod, .. } = ty else { return None };
            ty = (*cod).clone();
        }
        let Type::Id { lhs, .. } = ty else { return None };
        let (head, _) = crate::spelling::app_spine(&lhs);
        // The head is a constant: closed, so it reads at the graph's scope
        // whatever binders the conclusion sat under.
        let head = head.clone();
        let (hty, level) = self.host.kernel_type(run, g.at, &head)?;
        let h = run.issue(g.at, Held::Term(head, hty, level));
        match self.host.view_request(run, h).ok()? {
            HeadView::Global(_, name, _) => Some(name),
            _ => None,
        }
    }

    /// `lemma` instantiated so its conclusion's left side is node `k`: the
    /// instance's proof (committed) and handles to its sides.
    fn instance_at(&self, run: &mut Run, g: &Graph, lemma: &RExpr, n: usize, target: u64) -> Option<(RExpr, u64, u64)> {
        let holes = self.host.holes_at(run, lemma, n as u64, g.at).ok()?;
        let inst = apps(lemma.clone(), holes.iter().map(|&h| RExpr::Hd(h)).collect());
        let ty = self.host.infer_request(run, &inst).ok()?;
        let HeadView::Eq(l, _) = self.host.view_request(run, ty).ok()? else { return None };
        if !self.host.defeq_at(run, g.at, &RExpr::Hd(l), &RExpr::Hd(target)).ok()? {
            trace!("    no match at {}", self.shown(run, target));
            return None;
        }
        // The holes the match left: premises, proved here, the last first,
        // so a premise such as `rel: HeapRenamed(r, m, renamed)` met by a
        // local solves the holes its type mentions (`m`) before they are
        // reached.
        for &hole in holes.iter().rev() {
            let solved = |run: &Run, hole: u64| match run.held(hole) {
                Ok((_, Held::Term(t, ..))) => run.committed_tm(&t).is_some(),
                _ => false,
            };
            if solved(run, hole) {
                continue;
            }
            let pty = self.host.infer_request(run, &RExpr::Hd(hole)).ok()?;
            let ground = match run.held(pty) {
                Ok((_, Held::Type(t, _))) => run.committed_ty(&t).is_some(),
                _ => false,
            };
            // A premise whose type still has holes, or a hole only a later
            // premise's type mentions: met by a local or a fact, whose type
            // then solves the holes.
            if !ground {
                if !self.assumption(run, g, hole, pty) {
                    trace!("    premise unproved by assumption");
                    return None;
                }
                continue;
            }
            if self.assumption(run, g, hole, pty) {
                continue;
            }
            let Some(proof) = self.premise(run, g, pty) else {
                trace!("    premise unproved");
                return None;
            };
            if !self.host.defeq_at(run, g.at, &RExpr::Hd(hole), &proof).ok()? {
                trace!("    premise proof rejected");
                return None;
            }
        }
        if holes.iter().any(|&h| !matches!(run.held(h), Ok((_, Held::Term(t, ..))) if run.committed_tm(&t).is_some())) {
            trace!("    a hole is left");
            return None;
        }
        let r = self.host.reify(run, &inst, g.at).ok()?;
        let t = run.committed_tm(&r.term)?;
        let ty = run.committed_ty(&r.ty)?;
        let proof = run.issue(g.at, Held::Term(t, ty, r.level));
        let ty = self.host.infer_request(run, &RExpr::Hd(proof)).ok()?;
        let HeadView::Eq(l, r) = self.host.view_request(run, ty).ok()? else { return None };
        Some((RExpr::Hd(proof), l, r))
    }

    /// Solve `hole` (of type `ty`) by a local of the graph's scope or a
    /// handed fact whose type unifies with `ty`. Whether one did.
    fn assumption(&self, run: &mut Run, g: &Graph, hole: u64, ty: u64) -> bool {
        let mut cands: Vec<RExpr> = Vec::new();
        for p in (0..run.len(g.at)).rev() {
            let Some(id) = run.local_at(g.at, p) else { continue };
            cands.push(RExpr::Local(id));
        }
        let root = run.len(0);
        for k in (0..run.lets.len()).rev() {
            cands.push(RExpr::Local((root + k) as u64));
        }
        cands.extend(self.facts.iter().cloned());
        for c in cands {
            let mark = run.trail.len();
            let ok = self
                .host
                .infer_request(run, &c)
                .and_then(|cty| self.host.defeq_at(run, g.at, &RExpr::Hd(ty), &RExpr::Hd(cty)))
                .unwrap_or(false)
                && self.host.defeq_at(run, g.at, &RExpr::Hd(hole), &c).unwrap_or(false);
            if ok {
                return true;
            }
            run.restore(mark);
        }
        false
    }

    /// A proof of a lemma's premise `ty`: `¬(a = b)` by opening it and
    /// finding a clash; an equation by the graph; anything else by `omega`.
    fn premise(&self, run: &mut Run, g: &Graph, ty: u64) -> Option<RExpr> {
        let mark = run.trail.len();
        let mut ty = ty;
        if let GoalForm::Other = self.form(run, ty).ok()?
            && let Ok(w) = self.host.whnf_request(run, ty)
            && !matches!(self.form(run, w).ok()?, GoalForm::Other)
        {
            ty = w;
        }
        trace!("    premise {}", self.shown(run, ty));
        match self.form(run, ty).ok()? {
            GoalForm::Pi => {
                let op = self.host.open_request(run, ty, "eq".into()).ok()?;
                if !matches!(self.form(run, op.body).ok()?, GoalForm::False) {
                    return None;
                }
                // `a = a -> False` (or two sides already equal in `g`) cannot
                // be refuted; skip building an inner graph.
                let eq_premise = matches!(self.host.view_request(run, op.local.ty), Ok(HeadView::Eq(..)));
                if let Ok(HeadView::Eq(l, r)) = self.host.view_request(run, op.local.ty) {
                    let same_in_g = self
                        .term_at(run, l, g.at)
                        .and_then(|lt| g.lookup(&lt))
                        .zip(self.term_at(run, r, g.at).and_then(|rt| g.lookup(&rt)))
                        .is_some_and(|(a, b)| g.same(a, b));
                    if same_in_g || self.host.defeq_at(run, g.at, &RExpr::Hd(l), &RExpr::Hd(r)).unwrap_or(false) {
                        return None;
                    }
                }
                let mut inner = Graph::new(run.held(op.body).ok()?.0);
                self.load(run, &mut inner, false);
                self.saturate(&mut inner);
                self.check_negs(run, &mut inner);
                if inner.clash.is_none() && (self.reflect_round(run, &mut inner) | self.cancel_round(run, &mut inner)) {
                    self.saturate(&mut inner);
                    self.check_negs(run, &mut inner);
                }
                trace!("    refuting: {} nodes, {} diseqs, clash {}", inner.nodes.len(), inner.diseqs.len(), inner.clash.is_some());
                let p = if let Some(clash) = inner.clash.clone() {
                    match self.clash_proof(run, &inner, &clash, op.body) {
                        Ok(p) => p,
                        Err(e) => {
                            trace!("    clash proof failed: {}", e.msg());
                            return None;
                        }
                    }
                } else if eq_premise {
                    let amark = run.trail.len();
                    match self.host.arith_request(run, op.body, &[&self.facts[..], &inner.arith[..]].concat(), Decider::Omega, self.span) {
                        Ok(h) => RExpr::Hd(h),
                        Err(_) => {
                            run.restore(amark);
                            return None;
                        }
                    }
                } else {
                    return None;
                };
                Some(RExpr::Lam(op.local.id, Box::new(p)))
            }
            GoalForm::Eq(l, r) => {
                let a = g.lookup(&*self.term_at(run, l, g.at)?)?;
                let b = g.lookup(&*self.term_at(run, r, g.at)?)?;
                if g.same(a, b) {
                    return self.explain_expr(run, g, a, b).ok();
                }
                None
            }
            _ => match self.host.arith_request(run, ty, &[&self.facts[..], &g.arith[..]].concat(), Decider::Omega, self.span) {
                Ok(h) => Some(RExpr::Hd(h)),
                Err(_) => {
                    run.restore(mark);
                    None
                }
            },
        }
    }

    // -----------------------------------------------------------------
    // Proofs

    /// A proof of `goal` from a contradiction.
    fn clash_proof(&self, run: &mut Run, g: &Graph, c: &Clash, goal: u64) -> Result<RExpr, Fault> {
        let falsum = match c {
            Clash::Ctors(a, b) => {
                let e = self.explain_expr(run, g, *a, *b)?;
                return Ok(RExpr::Hd(self.host.absurd_request(run, &e, goal, self.span)?));
            }
            Clash::Diseq(neg, a, b) => {
                let e = self.explain_expr(run, g, *a, *b)?;
                RExpr::App(Box::new(neg.clone()), Box::new(e))
            }
            Clash::False(p) => p.clone(),
        };
        if let GoalForm::False = self.form(run, goal)? {
            return Ok(falsum);
        }
        Ok(apps(RExpr::Global(self.laws.elim_false), vec![RExpr::Hd(goal), falsum]))
    }

    fn rfl(&self, g: &Graph, a: NodeId) -> RExpr {
        apps(RExpr::Global(self.laws.rfl), vec![RExpr::Blank, RExpr::Hd(g.nodes[a].h)])
    }

    fn trans(&self, p: Pf, q: Pf) -> Pf {
        match (p, q) {
            (Pf::Refl, q) => q,
            (p, Pf::Refl) => p,
            (Pf::Of(p), Pf::Of(q)) => Pf::Of(apps(RExpr::Global(self.laws.trans), vec![RExpr::Blank, RExpr::Blank, RExpr::Blank, RExpr::Blank, p, q])),
        }
    }

    fn sym(&self, p: Pf) -> Pf {
        match p {
            Pf::Refl => Pf::Refl,
            Pf::Of(p) => Pf::Of(apps(RExpr::Global(self.laws.sym), vec![RExpr::Blank, RExpr::Blank, RExpr::Blank, p])),
        }
    }

    /// A proof of `a = b` for two nodes of one class, as an `Expr`.
    fn explain_expr(&self, run: &mut Run, g: &Graph, a: NodeId, b: NodeId) -> Result<RExpr, Fault> {
        let mut fuel = 4096;
        Ok(match self.explain(run, g, a, b, &mut fuel)? {
            Pf::Refl => self.rfl(g, a),
            Pf::Of(e) => e,
        })
    }

    fn explain(&self, run: &mut Run, g: &Graph, a: NodeId, b: NodeId, fuel: &mut u32) -> Result<Pf, Fault> {
        if a == b {
            return Ok(Pf::Refl);
        }
        if *fuel == 0 {
            return Err(ill("congruence: an explanation ran out of fuel"));
        }
        *fuel -= 1;
        let pa = g.path(a);
        let pb = g.path(b);
        let Some(&meet) = pa.iter().find(|n| pb.contains(n)) else {
            return Err(ill("congruence: two nodes explained are in different classes"));
        };
        let mut there = Pf::Refl;
        for &n in pa.iter().take_while(|&&n| n != meet) {
            let step = self.edge_proof(run, g, n, fuel)?;
            there = self.trans(there, step);
        }
        let mut back = Pf::Refl;
        for &n in pb.iter().take_while(|&&n| n != meet) {
            let step = self.edge_proof(run, g, n, fuel)?;
            back = self.trans(back, step);
        }
        Ok(self.trans(there, self.sym(back)))
    }

    /// A proof of `n = to` for `n`'s proof-forest edge.
    fn edge_proof(&self, run: &mut Run, g: &Graph, n: NodeId, fuel: &mut u32) -> Result<Pf, Fault> {
        let Some(e) = g.edge[n].clone() else { return Ok(Pf::Refl) };
        let (from, to) = if e.turned { (e.to, n) } else { (n, e.to) };
        let p = self.just_proof(run, g, from, to, &e.why, fuel)?;
        Ok(if e.turned { self.sym(p) } else { p })
    }

    /// A proof of `from = to` by `why`.
    fn just_proof(&self, run: &mut Run, g: &Graph, from: NodeId, to: NodeId, why: &Just, fuel: &mut u32) -> Result<Pf, Fault> {
        Ok(match why {
            Just::Given(p) => Pf::Of(p.clone()),
            // `defn(x, y, rfl(x))`: `rfl(x)` is checked at `x = y`, which
            // conversion grants.
            Just::Defn => Pf::Of(apps(RExpr::Global(self.laws.defn), vec![
                RExpr::Blank,
                RExpr::Hd(g.nodes[from].h),
                RExpr::Hd(g.nodes[to].h),
                self.rfl(g, from),
            ])),
            Just::Cong => self.cong_proof(run, g, from, to, fuel)?,
            Just::SquashCong => self.squash_cong_proof(run, g, from, to, fuel)?,
            Just::CtorCong => self.ctor_cong_proof(run, g, from, to, fuel)?,
            // `cong(λ r => r.f, p)`, the λ the read abstracted over its
            // record; its two instances are the reads up to β.
            Just::FieldCong => {
                let (Some((_, oa, _)), Some((_, ob, _))) = (g.nodes[from].field.clone(), g.nodes[to].field.clone()) else {
                    return Err(ill("congruence: a field congruence at a non-read"));
                };
                match self.explain(run, g, oa, ob, fuel)? {
                    Pf::Refl => Pf::Refl,
                    Pf::Of(p) => {
                        let motive = self.host.abstract_request(run, g.nodes[from].h, &RExpr::Hd(g.nodes[oa].h))?;
                        Pf::Of(apps(RExpr::Global(self.laws.cong), vec![
                            RExpr::Blank,
                            RExpr::Blank,
                            RExpr::Hd(motive),
                            RExpr::Hd(g.nodes[oa].h),
                            RExpr::Hd(g.nodes[ob].h),
                            p,
                        ]))
                    }
                }
            }
            Just::FieldBeta { ctor } => {
                let Some((_, oa, _)) = g.nodes[from].field.clone() else {
                    return Err(ill("congruence: a field beta at a non-read"));
                };
                let step = match self.explain(run, g, oa, *ctor, fuel)? {
                    Pf::Refl => self.rfl(g, from),
                    Pf::Of(p) => {
                        let motive = self.host.abstract_request(run, g.nodes[from].h, &RExpr::Hd(g.nodes[oa].h))?;
                        apps(RExpr::Global(self.laws.cong), vec![
                            RExpr::Blank,
                            RExpr::Blank,
                            RExpr::Hd(motive),
                            RExpr::Hd(g.nodes[oa].h),
                            RExpr::Hd(g.nodes[*ctor].h),
                            p,
                        ])
                    }
                };
                Pf::Of(apps(RExpr::Global(self.laws.defn), vec![
                    RExpr::Blank,
                    RExpr::Hd(g.nodes[from].h),
                    RExpr::Hd(g.nodes[to].h),
                    step,
                ]))
            }
            Just::Inj { lhs, rhs, k } => {
                let e = match self.explain(run, g, *lhs, *rhs, fuel)? {
                    Pf::Refl => return Ok(Pf::Refl),
                    Pf::Of(e) => e,
                };
                let h = self.host.inj_request(run, &e, *k, self.span)?;
                // `inj` states `lhs`'s field `k` against `rhs`'s.
                let lhs_field = g.nodes[*lhs].ctor.as_ref().map(|c| c.2[*k as usize]);
                if lhs_field == Some(from) { Pf::Of(RExpr::Hd(h)) } else { self.sym(Pf::Of(RExpr::Hd(h))) }
            }
        })
    }

    /// `C(a…) = C(b…)`: the constructor as the function of its fields
    /// (`Ctors`), applied to each side's fields, a field at a time (`cong`
    /// while the earlier fields agree, `congr_fun` where this one does,
    /// `congr` otherwise). The applications are the values up to β and the
    /// encoding's η, which conversion grants.
    fn ctor_cong_proof(&self, run: &mut Run, g: &Graph, a: NodeId, b: NodeId, fuel: &mut u32) -> Result<Pf, Fault> {
        let (Some((tref, idx, xs)), Some((_, _, ys))) = (g.nodes[a].ctor.clone(), g.nodes[b].ctor.clone()) else {
            return Err(ill("congruence: a constructor congruence at a non-constructor"));
        };
        // The value's own type, or (where that is the bare encoding) the
        // type the view names, which a type without parameters is.
        let mark = run.trail.len();
        let ty = self.host.infer_request(run, &RExpr::Hd(g.nodes[a].h))?;
        let ctors = match self.host.ctors_request(run, ty) {
            Ok(c) => c,
            Err(_) => {
                run.restore(mark);
                let ty = self.host.as_type_request(run, &RExpr::Global(tref))?;
                self.host.ctors_request(run, ty)?
            }
        };
        let Some(f) = ctors.get(idx as usize).and_then(|c| c.ctor) else {
            return Err(ill("congruence: a constructor with dependent fields is not a function of them"));
        };
        let mut fa = RExpr::Hd(f);
        let mut fb = RExpr::Hd(f);
        let mut heads = Pf::Refl;
        for (&x, &y) in xs.iter().zip(&ys) {
            let ex = self.explain(run, g, x, y, fuel)?;
            let (ax, ay) = (RExpr::Hd(g.nodes[x].h), RExpr::Hd(g.nodes[y].h));
            heads = match (heads, ex) {
                (Pf::Refl, Pf::Refl) => Pf::Refl,
                (Pf::Refl, Pf::Of(p)) => Pf::Of(apps(RExpr::Global(self.laws.cong), vec![RExpr::Blank, RExpr::Blank, fa.clone(), ax.clone(), ay.clone(), p])),
                (Pf::Of(h), Pf::Refl) => {
                    Pf::Of(apps(RExpr::Global(self.laws.congr_fun), vec![RExpr::Blank, RExpr::Blank, fa.clone(), fb.clone(), ax.clone(), h]))
                }
                (Pf::Of(h), Pf::Of(p)) => Pf::Of(apps(RExpr::Global(self.laws.congr), vec![
                    RExpr::Blank,
                    RExpr::Blank,
                    fa.clone(),
                    fb.clone(),
                    ax.clone(),
                    ay.clone(),
                    h,
                    p,
                ])),
            };
            fa = RExpr::App(Box::new(fa), Box::new(ax));
            fb = RExpr::App(Box::new(fb), Box::new(ay));
        }
        Ok(heads)
    }

    /// `f(a…) = g(b…)` from the heads' and the arguments' explanations, an
    /// argument at a time: `cong` while the functions are one term,
    /// `congr_fun` where the arguments are, `congr` otherwise.
    fn cong_proof(&self, run: &mut Run, g: &Graph, a: NodeId, b: NodeId, fuel: &mut u32) -> Result<Pf, Fault> {
        let (Some((fa, xs)), Some((fb, ys))) = (g.nodes[a].app.clone(), g.nodes[b].app.clone()) else {
            return Err(ill("congruence: a congruence between non-applications"));
        };
        let mut pf = self.explain(run, g, fa, fb, fuel)?;
        let mut left = RExpr::Hd(g.nodes[fa].h);
        let mut right = RExpr::Hd(g.nodes[fb].h);
        for ((x, _), (y, _)) in xs.iter().zip(ys.iter()) {
            let e = self.explain(run, g, *x, *y, fuel)?;
            let (hx, hy) = (RExpr::Hd(g.nodes[*x].h), RExpr::Hd(g.nodes[*y].h));
            pf = match (pf, e) {
                (Pf::Refl, Pf::Refl) => Pf::Refl,
                (Pf::Refl, Pf::Of(e)) => {
                    Pf::Of(apps(RExpr::Global(self.laws.cong), vec![RExpr::Blank, RExpr::Blank, left.clone(), hx.clone(), hy.clone(), e]))
                }
                (Pf::Of(p), Pf::Refl) => {
                    Pf::Of(apps(RExpr::Global(self.laws.congr_fun), vec![RExpr::Blank, RExpr::Blank, left.clone(), right.clone(), hx.clone(), p]))
                }
                (Pf::Of(p), Pf::Of(e)) => Pf::Of(apps(RExpr::Global(self.laws.congr), vec![
                    RExpr::Blank,
                    RExpr::Blank,
                    left.clone(),
                    right.clone(),
                    hx.clone(),
                    hy.clone(),
                    p,
                    e,
                ])),
            };
            left = RExpr::App(Box::new(left), Box::new(hx));
            right = RExpr::App(Box::new(right), Box::new(hy));
        }
        Ok(pf)
    }

    /// `f(a…) = f(b…)` modulo `Type::Squash` proof arguments that depend on
    /// earlier arguments (`Just::SquashCong`).
    fn squash_cong_proof(&self, run: &mut Run, g: &Graph, a: NodeId, b: NodeId, fuel: &mut u32) -> Result<Pf, Fault> {
        let (Some((_, xs)), Some((_, ys)), Some(kinds)) = (
            g.nodes[a].app.clone(),
            g.nodes[b].app.clone(),
            g.nodes[a].squash_args.clone(),
        ) else {
            return Err(ill("congruence: a squash congruence at a non-application"));
        };
        let mut steps = Vec::new();
        for (idx, ((&(x, _), &(y, _)), &kind)) in xs.iter().zip(ys.iter()).zip(kinds.iter()).enumerate() {
            if !matches!(kind, crate::rewrite::SpineArgKind::Plain | crate::rewrite::SpineArgKind::SquashDep) {
                continue;
            }
            if let Pf::Of(eq_rexpr) = self.explain(run, g, x, y, fuel)? {
                let r = self.host.reify(run, &eq_rexpr, g.at)?;
                let (Some(tm), Some(ty)) = (run.committed_tm(&r.term), run.committed_ty(&r.ty)) else {
                    return Err(ill("congruence: squash congruence step mentions an unsolved hole"));
                };
                steps.push((idx, tm, ty));
            }
        }
        if steps.is_empty() {
            return Ok(Pf::Of(apps(RExpr::Global(self.laws.defn), vec![
                RExpr::Blank,
                RExpr::Hd(g.nodes[a].h),
                RExpr::Hd(g.nodes[b].h),
                self.rfl(g, a),
            ])));
        }
        let Some(pf_h) = self.host.squash_cong_proof(run, g.at, g.nodes[a].h, g.nodes[b].h, &steps) else {
            return Err(ill("congruence: could not build squash congruence proof"));
        };
        Ok(Pf::Of(RExpr::Hd(pf_h)))
    }
}
