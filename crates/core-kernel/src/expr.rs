//! Core syntax of `K0`: one Russell-style `Expr` sort for layer-free Heather.

use std::fmt;
use std::ops::Deref;
use std::rc::Rc;

use crate::subst::{lift, node_loose_bvars};

/// Closed universe level. `Sort(l) : Sort(l + 1)`, non-cumulative.
pub type Level = u64;

#[derive(Clone, PartialEq, Eq, Hash)]
struct ExprInner {
    node: Node,
    /// Strict upper bound on free de Bruijn indices (`0` means closed).
    loose_bvars: u32,
}

/// Shared expression node carrying an O(1) `loose_bvars` bound so `lift` and
/// `subst_at` skip closed / untouched sub-DAGs in O(1) without descending.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Expr(Rc<ExprInner>);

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
    pub slots: Vec<Option<Decl>>,
}

impl Env {
    pub fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub fn get(&self, id: u32) -> Option<&Decl> {
        self.slots.get(id as usize).and_then(|s| s.as_ref())
    }

    pub fn body(&self, id: u32) -> Option<&Expr> {
        self.get(id).and_then(|d| d.body.as_ref())
    }
}

// ---- Constructors ----

pub fn rc(node: Node) -> Expr {
    let loose_bvars = node_loose_bvars(&node);
    Expr(Rc::new(ExprInner { node, loose_bvars }))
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
