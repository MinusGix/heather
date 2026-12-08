//! Conversion's verdict memo is a fact about a pair **in a scope**
//! (`issues/conv-verdict-memo-crosses-scopes.md`).
//!
//! The value machine memoizes `Conv::tm`'s verdict per closure pair, and a
//! binder body is one closure whatever its binder is typed at. Keyed
//! without the scope the pair is read in, a verdict reached under one
//! binder type — at `Unit`, by irrelevance, without reading either side —
//! was replayed under another, and the checker accepted a closed inhabitant
//! of `Empty`. Every test here builds the terms that did it and asserts the
//! refusal; each also checks the rewriter oracle and the same syntax spelled
//! without sharing, which were right all along.

use heather_kernel::rc::Rc;

use heather_kernel::conv::{conv_term, conv_type, oracle, ConvError};
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{CtxBase, CtxEntry, GlobalCtx, LocalCtx, LocalVar, Term, Type};
use heather_kernel::typing::{check_term, TypeError};

const FUEL: u64 = 1_000_000;

fn rt(t: Term) -> Rc<Term> {
    Rc::new(t)
}

fn rty(t: Type) -> Rc<Type> {
    Rc::new(t)
}

fn v(i: u32) -> Term {
    Term::Var(LocalVar(i))
}

fn z() -> Level {
    Level::Zero
}

fn one() -> Level {
    Level::succ(Level::Zero)
}

fn num(n: u32) -> Term {
    let mut t = Term::Zero;
    for _ in 0..n {
        t = Term::Succ(rt(t));
    }
    t
}

fn pi(dom: Type, cod: Type) -> Type {
    Type::Pi { dom_level: z(), cod_level: z(), dom: rty(dom), cod: rty(cod) }
}

fn unit() -> Type {
    Type::Unit { level: z() }
}

/// `(·, x : ty₁, …)`, outermost first, every entry at level 0.
fn ctx(tys: Vec<Type>) -> LocalCtx {
    LocalCtx {
        base: CtxBase::Nil,
        entries: tys
            .into_iter()
            .map(|ty| CtxEntry { ty: rty(ty), level: Level::Zero })
            .collect::<Vec<_>>()
            .into(),
    }
}

fn psi() -> GlobalCtx {
    GlobalCtx::default()
}

// ---------------------------------------------------------------------------
// One `case`, two branches, one shared body
// ---------------------------------------------------------------------------
//
// `Conv::tm` memoizes its verdict per closure pair
// (`Values::tm_memo_key`: the two closures' addresses, their `home`/`sat`
// lengths, Ψ's length, the layer — and, since the fix, the scope's id). The
// key held neither the comparison type nor the scope the pair is read in.
// `case`'s two branches are read in
// two *sibling* scopes of one length, `(Γ, x : A)` and `(Γ, y : B)`, at two
// different types `M[inl x]` and `M[inr y]`; and when the two branches of a
// `case` are one shared `Rc<Term>`, `Eval::elim_of` interns them to ONE
// closure (`ValueArena::tm_syn`, keyed on scope id, environment and body
// address — all three equal for the two fields of one `case` node). So the
// verdict `Conv::tm_ne_case` reaches for the left branches was the memo's
// answer for the right branches.
//
// Here `A = Nat → Unit`, `B = Nat → Nat`, the motive computes `Unit` at
// `inl` and `Nat` at `inr`, and the shared branch is `app@(x; 0)` on one
// side and `app@(x; 1)` on the other: convertible at `Unit` (irrelevance),
// not convertible at `Nat`.

/// `A = Π(_ : Nat). Unit`.
fn ty_a() -> Type {
    pi(Type::Nat, unit())
}

/// `B = Π(_ : Nat). Nat`.
fn ty_b() -> Type {
    pi(Type::Nat, Type::Nat)
}

/// `A + B`.
fn sum_ab() -> Type {
    Type::Sum { lhs_level: z(), rhs_level: z(), lhs: rty(ty_a()), rhs: rty(ty_b()) }
}

/// The motive `z. El(case(_. Ty 0; A; B; _. «Unit»; _. «Nat»; z))`, with the
/// scrutinee `scrut` for `z`: `Unit` at an `inl`, `Nat` at an `inr`.
fn motive_at(scrut: Term) -> Type {
    Type::El {
        level: z(),
        tm: rt(Term::Case {
            lhs_level: z(),
            rhs_level: z(),
            motive_level: one(),
            lhs: rty(ty_a()),
            rhs: rty(ty_b()),
            motive: rty(Type::Ty(z())),
            case_l: rt(Term::TmUnit { level: z() }),
            case_r: rt(Term::TmNat),
            scrut: rt(scrut),
        }),
    }
}

/// `case(z. M; A; B; x. l; y. r; scrut)`.
fn case_of(l: Rc<Term>, r: Rc<Term>, scrut: Term) -> Term {
    Term::Case {
        lhs_level: z(),
        rhs_level: z(),
        motive_level: z(),
        lhs: rty(ty_a()),
        rhs: rty(ty_b()),
        motive: rty(motive_at(v(0))),
        case_l: l,
        case_r: r,
        scrut: rt(scrut),
    }
}

/// The branch body `app@(x; n)` for the branch variable `x`.
fn branch(n: u32) -> Rc<Term> {
    rt(Term::AppAt { fun: rt(v(0)), arg: rt(num(n)) })
}

/// `case(…; x. app@(x; n); y. app@(y; n); scrut)` with **one** `Rc` for both
/// branches.
fn case_shared(n: u32, scrut: Term) -> Term {
    let b = branch(n);
    case_of(Rc::clone(&b), b, scrut)
}

/// The same term with the two branches allocated separately.
fn case_unshared(n: u32, scrut: Term) -> Term {
    case_of(branch(n), branch(n), scrut)
}

/// Two well-typed neutral `case`s whose right branches differ (`y 0`
/// against `y 1` at `Nat`) are not convertible, however their branches are
/// shared: the left branches' verdict (at `Unit`) is not the right
/// branches'. The rewriter oracle refuses the pair, the machine refuses it
/// when the two branches are not one shared node, and it refuses it when
/// they are.
#[test]
fn case_branch_verdict_stays_in_its_branch() {
    let gamma = ctx(vec![sum_ab()]);
    let ty = motive_at(v(0));
    let (l, r) = (case_shared(0, v(0)), case_shared(1, v(0)));

    // Both sides are well typed at `M[s]` in `(s : A + B)`.
    check_term(&psi(), 0, Layer::Prog, &gamma, &l, &ty, &z(), FUEL).expect("the left case checks");
    check_term(&psi(), 0, Layer::Prog, &gamma, &r, &ty, &z(), FUEL).expect("the right case checks");

    // The specification refuses.
    assert_eq!(
        oracle::conv_term(&psi(), &gamma, Layer::Prog, &l, &r, &ty, &z(), FUEL),
        Err(ConvError::NotConvertible),
        "the rewriter oracle refuses the pair",
    );
    // And so does the machine on the very same terms spelled without
    // sharing a node between the two branches.
    let (lu, ru) = (case_unshared(0, v(0)), case_unshared(1, v(0)));
    assert!(lu == l && ru == r, "the unshared spelling is the same syntax");
    assert_eq!(
        conv_term(&psi(), &gamma, Layer::Prog, &lu, &ru, &ty, &z(), FUEL),
        Err(ConvError::NotConvertible),
        "unshared branches are refused",
    );

    // With the branches shared, the machine accepted.
    assert_eq!(
        conv_term(&psi(), &gamma, Layer::Prog, &l, &r, &ty, &z(), FUEL),
        Err(ConvError::NotConvertible),
        "the verdict memo leaked across sibling scopes",
    );

    // They are observably different: at `s := inr(λn. n)` they compute `0`
    // and `1`.
    let id_nat = Term::Lam { dom_level: z(), cod_level: z(), dom: rty(Type::Nat), body: rt(v(0)) };
    let inr = Term::Inr {
        lhs_level: z(),
        rhs_level: z(),
        lhs: rty(ty_a()),
        rhs: rty(ty_b()),
        val: rt(id_nat),
    };
    let nil = ctx(vec![]);
    assert_eq!(
        conv_term(&psi(), &nil, Layer::Prog, &case_shared(0, inr.clone()), &num(0), &Type::Nat, &z(), FUEL),
        Ok(())
    );
    assert_eq!(
        conv_term(&psi(), &nil, Layer::Prog, &case_shared(1, inr), &num(1), &Type::Nat, &z(), FUEL),
        Ok(())
    );
}

/// `λ(s : A + B). refl(M[s]; L s)` against `Π(s : A + B). Id(M[s]; L s; R s)`
/// and its instance at `inr(λn. n)`: a closed term the checker accepts at
/// `Id(Nat; 0; 1)`.
fn zero_eq_one_proof() -> Term {
    let l = case_shared(0, v(0));
    let r = case_shared(1, v(0));
    let m = motive_at(v(0));
    let lemma = Term::Lam {
        dom_level: z(),
        cod_level: z(),
        dom: rty(sum_ab()),
        body: rt(Term::Refl { level: z(), ty: rty(m.clone()), tm: rt(l.clone()) }),
    };
    let id_nat = Term::Lam { dom_level: z(), cod_level: z(), dom: rty(Type::Nat), body: rt(v(0)) };
    let inr = Term::Inr {
        lhs_level: z(),
        rhs_level: z(),
        lhs: rty(ty_a()),
        rhs: rty(ty_b()),
        val: rt(id_nat),
    };
    Term::App {
        fun: rt(lemma),
        dom_level: z(),
        cod_level: z(),
        dom: rty(sum_ab()),
        cod: rty(Type::Id { level: z(), ty: rty(m), lhs: rt(l), rhs: rt(r) }),
        arg: rt(inr),
    }
}

fn id_zero_one() -> Type {
    Type::Id { level: z(), ty: rty(Type::Nat), lhs: rt(num(0)), rhs: rt(num(1)) }
}

/// The closed term the checker accepted at `Id(Nat; 0; 1)`, in the empty Ψ
/// and the empty Γ, is refused, and for the reason: its `refl` is at two
/// sides that do not convert.
#[test]
fn no_closed_proof_of_zero_equals_one() {
    let nil = ctx(vec![]);
    assert_eq!(
        check_term(&psi(), 0, Layer::Prog, &nil, &zero_eq_one_proof(), &id_zero_one(), &z(), FUEL),
        Err(TypeError::NotConvertible),
    );
}

/// Nor the closed inhabitant of `Empty` it gave: `J` along the proof above
/// into the family `y. El(elim_Nat(y; «Unit»; «Empty»))`.
#[test]
fn no_closed_inhabitant_of_empty() {
    let nil = ctx(vec![]);
    // `y p. El(elim_Nat(_. Ty 0; «Unit»; _ _. «Empty»; y))`: `y` is `Var(1)`.
    let family = Type::El {
        level: z(),
        tm: rt(Term::ElimNat {
            level: one(),
            motive: rty(Type::Ty(z())),
            base: rt(Term::TmUnit { level: z() }),
            step: rt(Term::TmEmpty { level: z() }),
            scrut: rt(v(1)),
        }),
    };
    let absurd = Term::J {
        ty_level: z(),
        motive_level: z(),
        ty: rty(Type::Nat),
        lhs: rt(num(0)),
        motive: rty(family),
        case: rt(Term::Triv { level: z() }),
        rhs: rt(num(1)),
        proof: rt(zero_eq_one_proof()),
    };
    let empty = Type::Empty { level: z() };
    assert_eq!(
        check_term(&psi(), 0, Layer::Prog, &nil, &absurd, &empty, &z(), FUEL),
        Err(TypeError::NotConvertible),
    );
}

/// The control: the same closed "proof" built without sharing a node
/// between a `case`'s two branches was refused before the fix too.
#[test]
fn unshared_spelling_of_the_proof_is_refused() {
    let nil = ctx(vec![]);
    let l = case_unshared(0, v(0));
    let r = case_unshared(1, v(0));
    let m = motive_at(v(0));
    let lemma = Term::Lam {
        dom_level: z(),
        cod_level: z(),
        dom: rty(sum_ab()),
        body: rt(Term::Refl { level: z(), ty: rty(m.clone()), tm: rt(l.clone()) }),
    };
    let lemma_ty = Type::Pi {
        dom_level: z(),
        cod_level: z(),
        dom: rty(sum_ab()),
        cod: rty(Type::Id { level: z(), ty: rty(m), lhs: rt(l), rhs: rt(r) }),
    };
    assert_eq!(
        check_term(&psi(), 0, Layer::Prog, &nil, &lemma, &lemma_ty, &z(), FUEL),
        Err(TypeError::NotConvertible),
    );
}

// ---------------------------------------------------------------------------
// The same leak with no `case` at all
// ---------------------------------------------------------------------------
//
// The leak is in the memo key, not in `case`: any closure with a pending
// binder that one query opens under two different binder types is judged
// once. Here, in `(w : Nat)`, two `Σ` *codes* over different first
// components share one second-component node,
//
//   «Σ(x : A'). C»  +  «Σ(x : B'). C»      against the same with C',
//
// where `A' = (Nat → Unit) × (Unit → Ty 0)`, `B' = (Nat → Nat) × (Nat → Ty 0)`,
// `C = snd@(x) (fst@(x) w)` and `C' = snd@(x) (fst@(x) (succ w))`. Under
// `x : A'` the arguments sit at `Unit` and agree; under `x : B'` they sit at
// `Nat` and do not. (The codes mention `w` so that they are not *closed*:
// closed codes take the syntactic lockstep walk, which does not go through
// the memo.)

fn tm_pi(dl: Level, cl: Level, dom: Term, cod: Term) -> Term {
    Term::TmPi { dom_level: dl, cod_level: cl, dom: rt(dom), cod: rt(cod) }
}

fn tm_sigma(fl: Level, sl: Level, fst: Term, snd: Rc<Term>) -> Term {
    Term::TmSigma { fst_level: fl, snd_level: sl, fst: rt(fst), snd }
}

/// `«(Nat → cod) × (cod → Ty 0)»`, a code in `Ty 1`.
fn code_fam(cod: Term) -> Term {
    tm_sigma(
        z(),
        one(),
        tm_pi(z(), z(), Term::TmNat, cod.clone()),
        rt(tm_pi(z(), one(), cod, Term::TmTy(z()))),
    )
}

/// `snd@(x) (fst@(x) arg)`, a code in `Ty 0` under `x : A'` and under
/// `x : B'`; `arg` is scoped under `x`.
fn fam_at(arg: Term) -> Rc<Term> {
    rt(Term::AppAt {
        fun: rt(Term::SndAt { pair: rt(v(0)) }),
        arg: rt(Term::AppAt { fun: rt(Term::FstAt { pair: rt(v(0)) }), arg: rt(arg) }),
    })
}

/// `«Σ(x : A'). c_a» + «Σ(x : B'). c_b»`, a code in `Ty 1`.
fn sum_of_sigma_codes(c_a: Rc<Term>, c_b: Rc<Term>) -> Term {
    Term::TmSum {
        lhs_level: one(),
        rhs_level: one(),
        lhs: rt(tm_sigma(one(), z(), code_fam(Term::TmUnit { level: z() }), c_a)),
        rhs: rt(tm_sigma(one(), z(), code_fam(Term::TmNat), c_b)),
    }
}

/// Two type codes that differ under the second `Σ`'s binder are not
/// convertible when the two `Σ` bodies of each side are one shared node.
/// The binder's type comes from a sibling field here too (`«Σ»`'s first
/// component), so one body closure is read under two binder types.
#[test]
fn sigma_code_body_verdict_stays_at_its_binder_type() {
    let gamma = ctx(vec![Type::Nat]);
    let univ = Type::Ty(one());
    let lvl = Level::succ(one());
    // `w` is `Var(1)` under the `Σ` binder.
    let args = [v(1), Term::Succ(rt(v(1)))];
    let shared = |i: usize| {
        let c = fam_at(args[i].clone());
        sum_of_sigma_codes(Rc::clone(&c), c)
    };
    let unshared = |i: usize| sum_of_sigma_codes(fam_at(args[i].clone()), fam_at(args[i].clone()));
    let (l, r) = (shared(0), shared(1));

    check_term(&psi(), 0, Layer::Prog, &gamma, &l, &univ, &lvl, FUEL).expect("the left code checks");
    check_term(&psi(), 0, Layer::Prog, &gamma, &r, &univ, &lvl, FUEL).expect("the right code checks");

    assert_eq!(
        oracle::conv_term(&psi(), &gamma, Layer::Prog, &l, &r, &univ, &lvl, FUEL),
        Err(ConvError::NotConvertible),
        "the rewriter oracle refuses the pair",
    );
    let (lu, ru) = (unshared(0), unshared(1));
    assert!(lu == l && ru == r, "the unshared spelling is the same syntax");
    assert_eq!(
        conv_term(&psi(), &gamma, Layer::Prog, &lu, &ru, &univ, &lvl, FUEL),
        Err(ConvError::NotConvertible),
        "unshared bodies are refused",
    );

    assert_eq!(
        conv_term(&psi(), &gamma, Layer::Prog, &l, &r, &univ, &lvl, FUEL),
        Err(ConvError::NotConvertible),
        "the verdict memo leaked across binder types",
    );
    // The same two codes as *types*: `El` of them, compared by `conv_type`.
    let el = |t: &Term| Type::El { level: one(), tm: rt(t.clone()) };
    assert_eq!(
        conv_type(&psi(), &gamma, Layer::Prog, &el(&l), &el(&r), &one(), FUEL),
        Err(ConvError::NotConvertible),
    );
}

// ---------------------------------------------------------------------------
// Identical sibling binder types still share memoized verdicts
// ---------------------------------------------------------------------------
//
// `issues/soundness-fixes-x86-fuel-regression.md`: every enum lowers to a
// nested sum of `Unit`. When sibling `case` branches bind the *same* type
// under the *same* parent scope, `push_entry` interns `(parent, vty, level)`
// to one scope id so shared sub-comparisons hit the verdict memo instead of
// re-checking exponentially across the case tree.

#[test]
fn identical_sibling_binder_types_share_verdict_memo() {
    let depth: usize = 16;
    let bool_ty = Type::Sum {
        lhs_level: z(),
        rhs_level: z(),
        lhs: rty(unit()),
        rhs: rty(unit()),
    };
    // Context: `(w : Nat, b_0 : Unit + Unit, ..., b_{depth-1} : Unit + Unit)`.
    let mut tys = Vec::with_capacity(depth + 1);
    tys.push(Type::Nat);
    for _ in 0..depth {
        tys.push(bool_ty.clone());
    }
    let gamma = ctx(tys);

    // At depth `d` inside `d` nested `case` binders, `w` is at de Bruijn index
    // `depth + d` (since `w` is outermost, followed by `depth` bools and `d`
    // branch binders), and `b_d` is at index `(depth - 1 - d) + d = depth - 1`.
    let w_at_leaf = v((2 * depth) as u32);
    let id_nat = Term::Lam { dom_level: z(), cod_level: z(), dom: rty(Type::Nat), body: rt(v(0)) };
    let mut lhs = rt(Term::App {
        fun: rt(id_nat),
        dom_level: z(),
        cod_level: z(),
        dom: rty(Type::Nat),
        cod: rty(Type::Nat),
        arg: rt(w_at_leaf.clone()),
    });
    let mut rhs = rt(w_at_leaf);

    for _ in (0..depth).rev() {
        let scrut = rt(v((depth - 1) as u32));
        lhs = rt(Term::Case {
            lhs_level: z(),
            rhs_level: z(),
            motive_level: z(),
            lhs: rty(unit()),
            rhs: rty(unit()),
            motive: rty(Type::Nat),
            case_l: Rc::clone(&lhs),
            case_r: lhs,
            scrut: Rc::clone(&scrut),
        });
        rhs = rt(Term::Case {
            lhs_level: z(),
            rhs_level: z(),
            motive_level: z(),
            lhs: rty(unit()),
            rhs: rty(unit()),
            motive: rty(Type::Nat),
            case_l: Rc::clone(&rhs),
            case_r: rhs,
            scrut,
        });
    }

    // With 2^16 = 65,536 paths and distinct leaf syntax on the two sides,
    // failing to share memo verdicts across identical `Unit` branches exhausts
    // a 5,000-step budget; structural `push_scope_id` finishes in O(depth).
    assert_eq!(
        conv_term(&psi(), &gamma, Layer::Prog, &lhs, &rhs, &Type::Nat, &z(), 5_000),
        Ok(()),
        "identical sibling Unit branches must share verdict memo hits",
    );
}
