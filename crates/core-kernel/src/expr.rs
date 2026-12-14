//! Core syntax of `K0`: one Russell-style `Expr` sort for layer-free Heather.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::rc::Rc;

use crate::hash::FastSet;
use crate::subst::{lift, node_loose_bvars};

/// Closed universe level. `Sort(l) : Sort(l + 1)`, non-cumulative.
pub type Level = u64;

#[derive(Clone)]
struct ExprInner {
    node: Node,
    /// Strict upper bound on free de Bruijn indices (`0` means closed).
    loose_bvars: u32,
    /// Precomputed structural 64-bit hash for O(1) negative reject and hashing.
    hash: u64,
}

impl PartialEq for ExprInner {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.node == other.node
    }
}

impl Eq for ExprInner {}

impl Hash for ExprInner {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

/// Shared expression node carrying an O(1) `loose_bvars` bound and structural hash.
#[derive(Clone)]
pub struct Expr(Rc<ExprInner>);

impl PartialEq for Expr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.0.hash != other.0.hash {
            return false;
        }
        let mut steps = 0u32;
        let mut seen = None;
        expr_eq_dag(self, other, &mut steps, &mut seen)
    }
}

fn expr_eq_dag(
    a: &Expr,
    b: &Expr,
    steps: &mut u32,
    seen: &mut Option<FastSet<(usize, usize)>>,
) -> bool {
    if Rc::ptr_eq(&a.0, &b.0) {
        return true;
    }
    if a.0.hash != b.0.hash {
        return false;
    }
    *steps = steps.saturating_add(1);
    if *steps > 8 {
        if !seen
            .get_or_insert_with(FastSet::default)
            .insert((a.ptr_id(), b.ptr_id()))
        {
            return true;
        }
    }
    match (&**a, &**b) {
        (Node::Var(i), Node::Var(j)) => i == j,
        (Node::Const(c1), Node::Const(c2)) => c1 == c2,
        (Node::Sort(l1), Node::Sort(l2))
        | (Node::Unit(l1), Node::Unit(l2))
        | (Node::Triv(l1), Node::Triv(l2))
        | (Node::Empty(l1), Node::Empty(l2))
        | (Node::SEmpty(l1), Node::SEmpty(l2))
        | (Node::NatLit(l1), Node::NatLit(l2)) => l1 == l2,
        (Node::Nat, Node::Nat) | (Node::Zero, Node::Zero) => true,
        (Node::Fst(x1), Node::Fst(x2))
        | (Node::Snd(x1), Node::Snd(x2))
        | (Node::Succ(x1), Node::Succ(x2))
        | (Node::Squash(x1), Node::Squash(x2))
        | (Node::UnsquashEmpty(x1), Node::UnsquashEmpty(x2)) => expr_eq_dag(x1, x2, steps, seen),
        (Node::Pi(a1, b1), Node::Pi(a2, b2))
        | (Node::Lam(a1, b1), Node::Lam(a2, b2))
        | (Node::App(a1, b1), Node::App(a2, b2))
        | (Node::Sigma(a1, b1), Node::Sigma(a2, b2))
        | (Node::ElimEmpty(a1, b1), Node::ElimEmpty(a2, b2))
        | (Node::Sum(a1, b1), Node::Sum(a2, b2))
        | (Node::Refl(a1, b1), Node::Refl(a2, b2))
        | (Node::SRefl(a1, b1), Node::SRefl(a2, b2))
        | (Node::ElimSEmpty(a1, b1), Node::ElimSEmpty(a2, b2))
        | (Node::MkSquash(a1, b1), Node::MkSquash(a2, b2))
        | (Node::W(a1, b1), Node::W(a2, b2)) => {
            expr_eq_dag(a1, a2, steps, seen) && expr_eq_dag(b1, b2, steps, seen)
        }
        (Node::Inl(a1, b1, c1), Node::Inl(a2, b2, c2))
        | (Node::Inr(a1, b1, c1), Node::Inr(a2, b2, c2))
        | (Node::Id(a1, b1, c1), Node::Id(a2, b2, c2))
        | (Node::J(a1, b1, c1), Node::J(a2, b2, c2))
        | (Node::SEq(a1, b1, c1), Node::SEq(a2, b2, c2))
        | (Node::ElimSquash(a1, b1, c1), Node::ElimSquash(a2, b2, c2))
        | (Node::ElimW(a1, b1, c1), Node::ElimW(a2, b2, c2))
        | (Node::ElimWf(a1, b1, c1), Node::ElimWf(a2, b2, c2)) => {
            expr_eq_dag(a1, a2, steps, seen)
                && expr_eq_dag(b1, b2, steps, seen)
                && expr_eq_dag(c1, c2, steps, seen)
        }
        (Node::Pair(a1, b1, c1, d1), Node::Pair(a2, b2, c2, d2))
        | (Node::Case(a1, b1, c1, d1), Node::Case(a2, b2, c2, d2))
        | (Node::ElimNat(a1, b1, c1, d1), Node::ElimNat(a2, b2, c2, d2))
        | (Node::Sup(a1, b1, c1, d1), Node::Sup(a2, b2, c2, d2)) => {
            expr_eq_dag(a1, a2, steps, seen)
                && expr_eq_dag(b1, b2, steps, seen)
                && expr_eq_dag(c1, c2, steps, seen)
                && expr_eq_dag(d1, d2, steps, seen)
        }
        (Node::Wf(l1, a1, b1), Node::Wf(l2, a2, b2)) => {
            l1 == l2 && expr_eq_dag(a1, a2, steps, seen) && expr_eq_dag(b1, b2, steps, seen)
        }
        (Node::Supf(l1, a1, b1, c1, d1), Node::Supf(l2, a2, b2, c2, d2)) => {
            l1 == l2
                && expr_eq_dag(a1, a2, steps, seen)
                && expr_eq_dag(b1, b2, steps, seen)
                && expr_eq_dag(c1, c2, steps, seen)
                && expr_eq_dag(d1, d2, steps, seen)
        }
        _ => false,
    }
}

impl Eq for Expr {}

impl Hash for Expr {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash.hash(state);
    }
}

impl Deref for Expr {
    type Target = Node;

    #[inline]
    fn deref(&self) -> &Node {
        &self.0.node
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0.node, f)
    }
}

impl Expr {
    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Rc::ptr_eq(&a.0, &b.0)
    }

    #[inline]
    pub fn ptr_id(&self) -> usize {
        Rc::as_ptr(&self.0) as usize
    }

    /// Strict upper bound on free de Bruijn indices in this expression (`0` = closed).
    #[inline]
    pub fn loose_bvars(&self) -> u32 {
        self.0.loose_bvars
    }

    /// Precomputed 64-bit structural hash of this expression.
    #[inline]
    pub fn hash_u64(&self) -> u64 {
        self.0.hash
    }
}

/// Every primitive expression form in `K0`.
///
/// Local variables use de Bruijn indices (`0` is the innermost binder).
/// Global constants use absolute positions into `Env` (`0` is the first
/// declaration) and are always closed, so constants never shift.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Node {
    /// Local variable `x` (de Bruijn index, `0` = innermost).
    Var(u32),
    /// Global declaration reference (absolute index into `Env`).
    Const(u32),
    /// Universe `Type l : Type (l + 1)`.
    Sort(Level),

    // ---- Dependent functions (β, η) ----
    /// `Π(x : dom). cod` (`cod` binds `x`).
    Pi(Expr, Expr),
    /// `λ(x : dom). body` (`body` binds `x`).
    Lam(Expr, Expr),
    /// `fun arg`.
    App(Expr, Expr),

    // ---- Dependent pairs (β, η) ----
    /// `Σ(x : fst). snd` (`snd` binds `x`).
    Sigma(Expr, Expr),
    /// `pair(fst_ty, x. snd_ty, fst, snd)` (`snd_ty` binds `x`).
    Pair(Expr, Expr, Expr, Expr),
    /// `fst pair`.
    Fst(Expr),
    /// `snd pair`.
    Snd(Expr),

    // ---- Unit (η) and Empty ----
    /// `Unit^l : Sort(l)`.
    Unit(Level),
    /// `⟨⟩^l : Unit^l`.
    Triv(Level),
    /// `Empty^l : Sort(l)`.
    Empty(Level),
    /// `elim_Empty(x. motive, scrut)` (`motive` binds `x : Empty^l`).
    ElimEmpty(Expr, Expr),

    // ---- Binary sums (positive, ι) ----
    /// `lhs + rhs`.
    Sum(Expr, Expr),
    /// `inl(lhs, rhs, val)`.
    Inl(Expr, Expr, Expr),
    /// `inr(lhs, rhs, val)`.
    Inr(Expr, Expr, Expr),
    /// `case(z. motive, x. case_l, y. case_r, scrut)`.
    Case(Expr, Expr, Expr, Expr),

    // ---- Natural numbers (ι); Vec and Fin are derived from ElimNat ----
    /// `Nat : Sort(0)`.
    Nat,
    /// `0 : Nat`.
    Zero,
    /// Compact spelling of `Succ^n(Zero)`. Observationally identical to the
    /// unary chain (`NatLit(0) ≡ Zero`, `NatLit(n+1) ≡ Succ(NatLit(n))`),
    /// needed so nominal type tags `sEq(Nat; hash; hash)` don't expand 32-bit
    /// hashes into unary chains.
    NatLit(u64),
    /// `S n : Nat`.
    Succ(Expr),
    /// `elim_Nat(n. motive, base, k ih. step, scrut)`.
    ElimNat(Expr, Expr, Expr, Expr),

    // ---- Proof-relevant identity (Paulin-Mohring J, no K) ----
    /// `Id(ty, lhs, rhs)`.
    Id(Expr, Expr, Expr),
    /// `refl(ty, tm)`.
    Refl(Expr, Expr),
    /// `J(y p. motive, base, eq)` (`motive` binds `y : A`, `p : Id(A, a, y)`).
    J(Expr, Expr, Expr),

    // ---- Irrelevant / strict formers ----
    /// `sEq(ty, lhs, rhs)` — proof-irrelevant equality, no eliminator.
    SEq(Expr, Expr, Expr),
    /// `srefl(ty, tm) : sEq(ty, tm, tm)`.
    SRefl(Expr, Expr),
    /// `sEmpty^l : Sort(l)` — proof-irrelevant empty type.
    SEmpty(Level),
    /// `elim_sEmpty(x. motive, scrut)` (`motive` binds `x : sEmpty^l`).
    ElimSEmpty(Expr, Expr),
    /// `∥ty∥` — propositional truncation (irrelevant).
    Squash(Expr),
    /// `squash(ty, tm) : ∥ty∥`.
    MkSquash(Expr, Expr),
    /// `elim_Squash(z. inner_motive, x. case, scrut)` → `∥inner_motive[scrut]∥`.
    ElimSquash(Expr, Expr, Expr),
    /// `unsquash_empty(scrut)` where `scrut : ∥Empty^l∥` → `Empty^l`.
    UnsquashEmpty(Expr),

    // ---- Well-founded trees (W) and finitary branching trees (Wf) ----
    /// `W(x : shape). pos` (`pos` binds `x`).
    W(Expr, Expr),
    /// `sup(shape, x. pos, label, children)`.
    Sup(Expr, Expr, Expr, Expr),
    /// `elim_W(z. motive, a f ih. step, scrut)`.
    ElimW(Expr, Expr, Expr),
    /// `Wf^l(x : shape). arity` (`arity : Nat` binds `x : shape`, lives at `l`).
    Wf(Level, Expr, Expr),
    /// `sup_f^l(shape, x. arity, label, children)`.
    Supf(Level, Expr, Expr, Expr, Expr),
    /// `elim_Wf(z. motive, a cs ih. step, scrut)`.
    ElimWf(Expr, Expr, Expr),
}

/// A top-level closed declaration.
#[derive(Clone)]
pub struct Decl {
    pub name: String,
    pub ty: Expr,
    pub body: Option<Expr>,
}

/// Checked global environment: slot `i` is `Some` iff declaration `i` was
/// accepted (verified, or admitted as an axiom when allowed). Skipped or
/// rejected declarations stay `None` and can never be referenced.
#[derive(Clone, Default)]
pub struct Env {
    slots: Vec<Option<Decl>>,
    limit: usize,
    // Caches pin this token, so a new environment cannot reuse its identity.
    revision: Rc<()>,
}

impl Env {
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct a prefix view over `slots` exposing indices `0..limit.min(slots.len())`.
    pub(crate) fn from_slots(slots: Vec<Option<Decl>>, limit: usize) -> Self {
        let limit = limit.min(slots.len());
        Self {
            slots,
            limit,
            revision: Rc::new(()),
        }
    }

    /// Retarget the visible prefix `0..limit` in O(1) without copying `slots`.
    pub(crate) fn set_limit(&mut self, limit: usize) {
        self.limit = limit.min(self.slots.len());
        self.revision = Rc::new(());
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.limit.min(self.slots.len())
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn push(&mut self, decl: Option<Decl>) {
        if self.limit < self.slots.len() {
            self.slots[self.limit] = decl;
            self.limit += 1;
        } else {
            self.slots.push(decl);
            self.limit = self.slots.len();
        }
        self.revision = Rc::new(());
    }

    // Clones share the token only until their declarations diverge.
    pub(crate) fn sync_revision(&self, cached: &mut Option<Rc<()>>) -> bool {
        if cached.as_ref().is_some_and(|id| Rc::ptr_eq(id, &self.revision)) {
            return false;
        }
        *cached = Some(self.revision.clone());
        true
    }

    pub fn get(&self, id: u32) -> Option<&Decl> {
        let i = id as usize;
        if i < self.len() {
            self.slots.get(i).and_then(|s| s.as_ref())
        } else {
            None
        }
    }

    pub fn body(&self, id: u32) -> Option<&Expr> {
        self.get(id).and_then(|d| d.body.as_ref())
    }
}

// ---- Constructors ----

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn h1(tag: u64, a: u64) -> u64 {
    mix64(tag.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ a)
}

#[inline]
fn h2(tag: u64, a: u64, b: u64) -> u64 {
    h1(h1(tag, a), b)
}

#[inline]
fn h3(tag: u64, a: u64, b: u64, c: u64) -> u64 {
    h1(h2(tag, a, b), c)
}

#[inline]
fn h4(tag: u64, a: u64, b: u64, c: u64, d: u64) -> u64 {
    h1(h3(tag, a, b, c), d)
}

#[inline]
fn h5(tag: u64, a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
    h1(h4(tag, a, b, c, d), e)
}

fn node_hash(node: &Node) -> u64 {
    match node {
        Node::Var(i) => h1(1, *i as u64),
        Node::Const(id) => h1(2, *id as u64),
        Node::Sort(l) => h1(3, *l),
        Node::Pi(a, b) => h2(4, a.hash_u64(), b.hash_u64()),
        Node::Lam(a, b) => h2(5, a.hash_u64(), b.hash_u64()),
        Node::App(a, b) => h2(6, a.hash_u64(), b.hash_u64()),
        Node::Sigma(a, b) => h2(7, a.hash_u64(), b.hash_u64()),
        Node::Pair(a, b, c, d) => h4(8, a.hash_u64(), b.hash_u64(), c.hash_u64(), d.hash_u64()),
        Node::Fst(a) => h1(9, a.hash_u64()),
        Node::Snd(a) => h1(10, a.hash_u64()),
        Node::Unit(l) => h1(11, *l),
        Node::Triv(l) => h1(12, *l),
        Node::Empty(l) => h1(13, *l),
        Node::ElimEmpty(a, b) => h2(14, a.hash_u64(), b.hash_u64()),
        Node::Sum(a, b) => h2(15, a.hash_u64(), b.hash_u64()),
        Node::Inl(a, b, c) => h3(16, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::Inr(a, b, c) => h3(17, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::Case(a, b, c, d) => h4(18, a.hash_u64(), b.hash_u64(), c.hash_u64(), d.hash_u64()),
        Node::Nat => mix64(19),
        Node::Zero => mix64(20),
        Node::NatLit(n) => h1(21, *n),
        Node::Succ(a) => h1(22, a.hash_u64()),
        Node::ElimNat(a, b, c, d) => h4(23, a.hash_u64(), b.hash_u64(), c.hash_u64(), d.hash_u64()),
        Node::Id(a, b, c) => h3(24, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::Refl(a, b) => h2(25, a.hash_u64(), b.hash_u64()),
        Node::J(a, b, c) => h3(26, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::SEq(a, b, c) => h3(27, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::SRefl(a, b) => h2(28, a.hash_u64(), b.hash_u64()),
        Node::SEmpty(l) => h1(29, *l),
        Node::ElimSEmpty(a, b) => h2(30, a.hash_u64(), b.hash_u64()),
        Node::Squash(a) => h1(31, a.hash_u64()),
        Node::MkSquash(a, b) => h2(32, a.hash_u64(), b.hash_u64()),
        Node::ElimSquash(a, b, c) => h3(33, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::UnsquashEmpty(a) => h1(34, a.hash_u64()),
        Node::W(a, b) => h2(35, a.hash_u64(), b.hash_u64()),
        Node::Sup(a, b, c, d) => h4(36, a.hash_u64(), b.hash_u64(), c.hash_u64(), d.hash_u64()),
        Node::ElimW(a, b, c) => h3(37, a.hash_u64(), b.hash_u64(), c.hash_u64()),
        Node::Wf(l, a, b) => h3(38, *l, a.hash_u64(), b.hash_u64()),
        Node::Supf(l, a, b, c, d) => {
            h5(39, *l, a.hash_u64(), b.hash_u64(), c.hash_u64(), d.hash_u64())
        }
        Node::ElimWf(a, b, c) => h3(40, a.hash_u64(), b.hash_u64(), c.hash_u64()),
    }
}

pub fn rc(node: Node) -> Expr {
    let loose_bvars = node_loose_bvars(&node);
    let hash = node_hash(&node);
    Expr(Rc::new(ExprInner { node, loose_bvars, hash }))
}

pub fn var(i: u32) -> Expr {
    rc(Node::Var(i))
}

pub fn konst(id: u32) -> Expr {
    rc(Node::Const(id))
}

pub fn sort(l: Level) -> Expr {
    rc(Node::Sort(l))
}

pub fn pi(dom: Expr, cod: Expr) -> Expr {
    rc(Node::Pi(dom, cod))
}

pub fn lam(dom: Expr, body: Expr) -> Expr {
    rc(Node::Lam(dom, body))
}

pub fn app(f: Expr, a: Expr) -> Expr {
    rc(Node::App(f, a))
}

pub fn sigma(a: Expr, b: Expr) -> Expr {
    rc(Node::Sigma(a, b))
}

pub fn pair(a_ty: Expr, b_ty: Expr, a: Expr, b: Expr) -> Expr {
    rc(Node::Pair(a_ty, b_ty, a, b))
}

pub fn fst(p: Expr) -> Expr {
    rc(Node::Fst(p))
}

pub fn snd(p: Expr) -> Expr {
    rc(Node::Snd(p))
}

// ---- Derived formers: Vec, Fin, nth (pure ElimNat, not primitives) ----

/// `Vec^l(elem; len)` defined by `ElimNat`:
/// - `Vec^l(T; 0) ⇝ Unit^l`
/// - `Vec^l(T; S k) ⇝ Σ(_ : T). Vec^l(T; k)`
pub fn mk_vec(l: Level, elem: &Expr, len: &Expr) -> Expr {
    // motive (k : Nat) => Sort(l)
    let motive = sort(l);
    // base => Unit(l)
    let base = rc(Node::Unit(l));
    // step (k : Nat, r : Sort(l)) => Sigma(_ : elem↑², r↑¹)
    // Inside Sigma's codomain (binder depth +3: k, r, _), `r` is Var(1).
    let step = sigma(lift(elem, 2, 0), var(1));
    rc(Node::ElimNat(motive, base, step, len.clone()))
}

/// `Fin(len)` defined by `ElimNat`:
/// - `Fin(0) ⇝ Empty^0`
/// - `Fin(S k) ⇝ Unit^0 + Fin(k)`
pub fn mk_fin(len: &Expr) -> Expr {
    let motive = sort(0);
    let base = rc(Node::Empty(0));
    // step (k : Nat, r : Sort(0)) => Unit(0) + r
    let step = rc(Node::Sum(rc(Node::Unit(0)), var(0)));
    rc(Node::ElimNat(motive, base, step, len.clone()))
}

/// `nth^l(elem; len; cs; idx) : elem`, projecting position `idx : Fin(len)`
/// from `cs : Vec^l(elem; len)`. Defined by `ElimNat` on `len` so that at any
/// concrete length it reduces to `fst`/`snd` projections even on neutral `cs`.
pub fn mk_nth(l: Level, elem: &Expr, len: &Expr, cs: &Expr, idx: &Expr) -> Expr {
    // motive (k : Nat) => Π(cs : Vec(elem↑¹, k)). Π(i : Fin(k)). elem↑³
    let motive = pi(
        mk_vec(l, &lift(elem, 1, 0), &var(0)),
        pi(mk_fin(&var(1)), lift(elem, 3, 0)),
    );
    // base => λ(cs : Vec(elem, 0)). λ(i : Fin(0)). elim_Empty(_. elem↑³, i)
    let base = lam(
        mk_vec(l, elem, &rc(Node::Zero)),
        lam(
            mk_fin(&rc(Node::Zero)),
            rc(Node::ElimEmpty(lift(elem, 3, 0), var(0))),
        ),
    );
    // step (k : Nat, r : motive[k]) =>
    //   λ(cs : Vec(elem↑², S k)). λ(i : Fin(S k)).
    //     case(_. elem↑⁵, _. fst cs, j. r (snd cs) j, i)
    // Under (k=3, r=2, cs=1, i=0):
    //   under case_l (_=0): cs = Var(2)
    //   under case_r (j=0): r = Var(3), cs = Var(2), j = Var(0)
    let step = lam(
        mk_vec(l, &lift(elem, 2, 0), &rc(Node::Succ(var(1)))),
        lam(
            mk_fin(&rc(Node::Succ(var(2)))),
            rc(Node::Case(
                lift(elem, 5, 0),
                fst(var(2)),
                app(app(var(3), snd(var(2))), var(0)),
                var(0),
            )),
        ),
    );
    let elim = rc(Node::ElimNat(motive, base, step, len.clone()));
    app(app(elim, cs.clone()), idx.clone())
}

// ---- Budget-bounded Debug (never blows up on shared DAGs) ----

fn fmt_bounded(node: &Node, f: &mut fmt::Formatter<'_>, depth: usize, nodes: &mut usize) -> fmt::Result {
    if depth == 0 || *nodes == 0 {
        return f.write_str("…");
    }
    *nodes -= 1;
    let d = depth - 1;
    match node {
        Node::Var(i) => write!(f, "#{i}"),
        Node::Const(c) => write!(f, "@{c}"),
        Node::Sort(l) => write!(f, "Type({l})"),
        Node::Pi(a, b) => {
            f.write_str("(Π ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(". ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Lam(a, b) => {
            f.write_str("(λ ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(". ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::App(fun, arg) => {
            f.write_str("(")?;
            fmt_bounded(fun, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(arg, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Sigma(a, b) => {
            f.write_str("(Σ ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(". ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Pair(_, _, a, b) => {
            f.write_str("⟨")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(", ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str("⟩")
        }
        Node::Fst(p) => {
            f.write_str("(fst ")?;
            fmt_bounded(p, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Snd(p) => {
            f.write_str("(snd ")?;
            fmt_bounded(p, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Unit(l) => write!(f, "Unit({l})"),
        Node::Triv(l) => write!(f, "⟨⟩({l})"),
        Node::Empty(l) => write!(f, "Empty({l})"),
        Node::ElimEmpty(_, s) => {
            f.write_str("(elimEmpty ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Sum(a, b) => {
            f.write_str("(")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(" + ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Inl(_, _, x) => {
            f.write_str("(inl ")?;
            fmt_bounded(x, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Inr(_, _, x) => {
            f.write_str("(inr ")?;
            fmt_bounded(x, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Case(_, _, _, s) => {
            f.write_str("(case ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Nat => f.write_str("Nat"),
        Node::Zero => f.write_str("0"),
        Node::NatLit(n) => write!(f, "{n}"),
        Node::Succ(n) => {
            f.write_str("(S ")?;
            fmt_bounded(n, f, d, nodes)?;
            f.write_str(")")
        }
        Node::ElimNat(_, _, _, s) => {
            f.write_str("(elimNat ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Id(t, a, b) => {
            f.write_str("(Id ")?;
            fmt_bounded(t, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Refl(_, a) => {
            f.write_str("(refl ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(")")
        }
        Node::J(_, _, eq) => {
            f.write_str("(J ")?;
            fmt_bounded(eq, f, d, nodes)?;
            f.write_str(")")
        }
        Node::SEq(t, a, b) => {
            f.write_str("(sEq ")?;
            fmt_bounded(t, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(b, f, d, nodes)?;
            f.write_str(")")
        }
        Node::SRefl(_, a) => {
            f.write_str("(srefl ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(")")
        }
        Node::SEmpty(l) => write!(f, "sEmpty({l})"),
        Node::ElimSEmpty(_, s) => {
            f.write_str("(elimSEmpty ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Squash(a) => {
            f.write_str("∥")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str("∥")
        }
        Node::MkSquash(_, a) => {
            f.write_str("(squash ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(")")
        }
        Node::ElimSquash(_, _, s) => {
            f.write_str("(elimSquash ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::UnsquashEmpty(s) => {
            f.write_str("(unsquashEmpty ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::W(s, p) => {
            f.write_str("(W ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(". ")?;
            fmt_bounded(p, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Sup(_, _, a, cs) => {
            f.write_str("(sup ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(cs, f, d, nodes)?;
            f.write_str(")")
        }
        Node::ElimW(_, _, s) => {
            f.write_str("(elimW ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Wf(l, s, n) => {
            write!(f, "(Wf({l}) ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(". ")?;
            fmt_bounded(n, f, d, nodes)?;
            f.write_str(")")
        }
        Node::Supf(l, _, _, a, cs) => {
            write!(f, "(supf({l}) ")?;
            fmt_bounded(a, f, d, nodes)?;
            f.write_str(" ")?;
            fmt_bounded(cs, f, d, nodes)?;
            f.write_str(")")
        }
        Node::ElimWf(_, _, s) => {
            f.write_str("(elimWf ")?;
            fmt_bounded(s, f, d, nodes)?;
            f.write_str(")")
        }
    }
}

impl fmt::Debug for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut budget = 128;
        fmt_bounded(self, f, 24, &mut budget)
    }
}
