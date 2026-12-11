//! Sealed proofs on the untrusted machine
//! (docs/kernel/theorem-witness-unfolding-design.md §6): a call of a theorem
//! that keeps its proof is run by its proof where its value is asked for,
//! and the opening reaches the caller's recording (`heather_kernel::unseal`)
//! as the kernel's own openings do. Negative controls: the same Ψ without
//! the proofs is stuck, and a proof only passed along is not opened.

use heather_kernel::rc::Rc;

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{CtxBase, GlobalBinding, GlobalCtx, GlobalVar, LocalCtx, LocalSubst, LocalVar, SubstTail, Term, Type};
use heather_kernel::unseal;
use heather_run::{with_machine, Csimp, Prims, Stuck};

const FUEL: u64 = 100_000;

fn rt(t: Term) -> Rc<Term> {
    Rc::new(t)
}

fn rty(t: Type) -> Rc<Type> {
    Rc::new(t)
}

fn z() -> Level {
    Level::Zero
}

fn num(n: u32) -> Term {
    (0..n).fold(Term::Zero, |t, _| Term::Succ(rt(t)))
}

/// `Σ(x : Nat). Nat` — the shape of an `∃` whose witness a client reads.
fn sigma() -> Type {
    Type::Sigma { fst_level: z(), snd_level: z(), fst: rty(Type::Nat), snd: rty(Type::Nat) }
}

fn pair(a: Term, b: Term) -> Term {
    Term::Pair { fst_level: z(), snd_level: z(), fst_ty: rty(Type::Nat), snd_ty: rty(Type::Nat), fst: rt(a), snd: rt(b) }
}

fn fst(p: Term) -> Term {
    Term::Fst { fst_level: z(), snd_level: z(), fst_ty: rty(Type::Nat), snd_ty: rty(Type::Nat), pair: rt(p) }
}

fn glob(var: u32) -> Term {
    Term::GlobalTm { var: GlobalVar::index(var), subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] } }
}

fn app(f: Term, a: Term) -> Term {
    Term::App { fun: rt(f), dom_level: z(), cod_level: z(), dom: rty(Type::Nat), cod: rty(sigma()), arg: rt(a) }
}

fn decl(ty: Type) -> GlobalBinding {
    let ctx = LocalCtx { base: CtxBase::Nil, entries: Vec::new().into() };
    GlobalBinding::Tm { ctx, layer: Layer::Code, ty: rty(ty), level: z(), body: None }
}

/// Index 1 (absolute 0): `w : Σ(x:Nat). Nat`, sealed proof `(3, 0)`. Index
/// 0 (absolute 1): `f : Π(n:Nat). Σ(x:Nat). Nat`, sealed proof
/// `λn. (S n, n)`. With `sealed == false`, the same declarations and no
/// proofs: the control.
fn world(sealed: bool) -> GlobalCtx {
    let pi = Type::Pi { dom_level: z(), cod_level: z(), dom: rty(Type::Nat), cod: rty(sigma()) };
    let mut p = GlobalCtx::new(vec![decl(sigma()), decl(pi)]);
    if sealed {
        p.seal(0, rt(pair(num(3), num(0))));
        let body = Term::Lam { dom_level: z(), cod_level: z(), dom: rty(Type::Nat), body: rt(pair(Term::Succ(rt(Term::Var(LocalVar(0)))), Term::Var(LocalVar(0)))) };
        p.seal(1, rt(body));
    }
    p
}

/// The number `t` computes to on the untrusted machine over `p`, and the
/// sealed proofs the run reported opening on this thread.
fn run(p: &GlobalCtx, t: Term) -> (Result<u64, Stuck>, Vec<usize>) {
    let (out, opened) = unseal::record(|| with_machine(p, &Prims::new(), &Csimp::new(), FUEL, move |m| {
        let thunk = m.term(t);
        m.nat(&thunk)
    }));
    (out.and_then(|read| read), opened)
}

#[test]
fn a_projection_runs_the_proof_and_is_recorded() {
    let p = world(true);
    assert_eq!(run(&p, fst(glob(1))), (Ok(3), vec![0]));
    assert_eq!(run(&p, fst(app(glob(0), num(4)))), (Ok(5), vec![1]));
}

#[test]
fn without_the_proof_the_theorem_is_stuck() {
    let p = world(false);
    let (out, opened) = run(&p, fst(glob(1)));
    assert_eq!(out, Err(Stuck("a declaration without a body".into())));
    assert!(opened.is_empty());
}

#[test]
fn a_proof_only_passed_along_is_not_opened() {
    // `fst (0, f 2)`: the call is a component nothing reads.
    let p = world(true);
    let t = Term::Fst {
        fst_level: z(),
        snd_level: z(),
        fst_ty: rty(Type::Nat),
        snd_ty: rty(sigma()),
        pair: rt(Term::Pair { fst_level: z(), snd_level: z(), fst_ty: rty(Type::Nat), snd_ty: rty(sigma()), fst: rt(num(0)), snd: rt(app(glob(0), num(2))) }),
    };
    assert_eq!(run(&p, t), (Ok(0), vec![]));
}
