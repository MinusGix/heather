//! The modal / meta fragment on hand-built terms: `box`, the two mutual code
//! recursors, meta-functions, universe polymorphism, global contexts and
//! definitions.
//!
//! The refusals here are the ones a route to `False` went through
//! (`issues/checked-lambda-domain-skips-code-layer.md`); the rest fixes the
//! rules beside them: every recursor β-rule against its branch telescope,
//! `ω`, the layers of the modal formers, and the prefix a definition is
//! checked in. The two `#[ignore]`d tests state what
//! `issues/natlit-in-code-is-not-its-unary-spelling.md` leaves open.

use heather_kernel::layer::Layer;
use heather_kernel::level::{Level, UnivVar};
use heather_kernel::rc::Rc;
use heather_kernel::reduce::{step_term, whnf_term};
use heather_kernel::term::{
    Branches, GlobalBinding, GlobalCtx, GlobalVar, LocalCtx, LocalSubst, LocalVar, Motives, Term,
    Type,
};
use heather_kernel::typing::{
    check_global_ctx, check_signature_extension, check_term, check_type, infer_term,
    locate_refusal, RefusedSite, TypeError,
};

const FUEL: u64 = 200_000;

fn rt(t: Term) -> Rc<Term> {
    Rc::new(t)
}

fn rty(t: Type) -> Rc<Type> {
    Rc::new(t)
}

fn lv(i: u32) -> Level {
    Level::Var(UnivVar(i))
}

fn v(i: u32) -> Term {
    Term::Var(LocalVar(i))
}

fn nil() -> LocalCtx {
    LocalCtx::nil()
}

fn g_ctx(i: u32) -> LocalCtx {
    LocalCtx::ctx_var(GlobalVar::index(i))
}

/// `U_i^{id_ctx}`.
fn gty(var: u32, ctx: &LocalCtx) -> Type {
    Type::GlobalTy { var: GlobalVar::index(var), subst: Box::new(LocalSubst::id(ctx)) }
}

fn pi0(dom: Type, cod: Type) -> Type {
    Type::Pi { dom_level: Level::Zero, cod_level: Level::Zero, dom: rty(dom), cod: rty(cod) }
}

fn lam0(dom: Type, body: Term) -> Term {
    Term::Lam { dom_level: Level::Zero, cod_level: Level::Zero, dom: rty(dom), body: rt(body) }
}

fn id0(ty: Type, lhs: Term, rhs: Term) -> Type {
    Type::Id { level: Level::Zero, ty: rty(ty), lhs: rt(lhs), rhs: rt(rhs) }
}

fn nat_lit(n: u64) -> Term {
    Term::NatLit(n.into())
}

fn empty_psi() -> GlobalCtx {
    GlobalCtx::default()
}

// ---------------------------------------------------------------------------
// The 66 branches, by position
// ---------------------------------------------------------------------------

macro_rules! branch_table {
    ($($name:ident),* $(,)?) => {
        const NAMES: &[&str] = &[$(stringify!($name)),*];

        /// The branches whose `i`-th field (in `rec::BRANCH_NAMES` order) is `f(i)`.
        fn all_branches(mut f: impl FnMut(usize) -> Rc<Term>) -> Rc<Branches> {
            let mut i = 0usize;
            let b = Branches {
                $($name: { let t = f(i); i += 1; t }),*
            };
            let _ = i;
            Rc::new(b)
        }
    };
}

branch_table!(
    ty_nat, ty_pi, ty_ty, ty_el, ty_id, ty_sigma, ty_unit, ty_empty, tm_var, tm_nat, tm_pi,
    tm_ty, tm_zero, tm_succ, tm_elim_nat, tm_lam, tm_app, tm_id, tm_refl, tm_j, tm_sigma,
    tm_pair, tm_fst, tm_snd, tm_unit, tm_empty, tm_triv, tm_elim_empty, ty_sum, tm_sum, tm_inl,
    tm_inr, tm_case, ty_w, tm_w, tm_sup, tm_elim_w, ty_vec, tm_vec, ty_fin, tm_fin, ty_wf, tm_wf,
    tm_supf, tm_elim_wf, ty_seq, tm_seq, ty_sempty, tm_sempty, tm_srefl, tm_elim_sempty,
    ty_squash, tm_squash, tm_squash_in, tm_elim_squash, tm_unsquash_empty, ty_m, tm_m, tm_corec,
    tm_out, ty_dvec, tm_dvec, ty_iwf, tm_iwf, tm_sup_i, tm_elim_iwf,
);

fn branch_index(name: &str) -> usize {
    NAMES.iter().position(|n| *n == name).expect("a branch name")
}

// ===========================================================================
// A checked λ's domain is judged at the layer the λ is checked at
// (`issues/checked-lambda-domain-skips-code-layer.md`)
// ===========================================================================

/// Ψ = `U : Typ_p(·, 0)`: one layer-**p** global type variable.
fn psi_prog_ty() -> GlobalCtx {
    GlobalCtx::new(vec![GlobalBinding::Ty { ctx: nil(), layer: Layer::Prog, level: Level::Zero }])
}

/// A layer-p type variable `U` is not a type at layer c (the `U^δ` rule
/// demands `i' ≤ i`), so `λ(x : U). x` is not a layer-c term and
/// `box (λ(x : U). x)` is not code — whether the λ is inferred or checked.
/// Checked against `Π(x : U). U` its domain is spelled as the expected Π's
/// domain, and that Π was only ever judged at `typeof(c) = p`: the shortcut
/// that skips a domain so spelled must not apply at layer c.
#[test]
fn checked_lambda_judges_its_domain_at_the_code_layer() {
    let psi = psi_prog_ty();
    check_global_ctx(&psi, 0, FUEL).unwrap();
    let u = gty(0, &nil());
    let pi = pi0(u.clone(), u.clone());
    let lam = lam0(u.clone(), v(0));

    // The rule the shortcut bypasses: U is not a layer-c type …
    assert_eq!(
        check_type(&psi, 0, Layer::Code, &nil(), &u, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
    // … and the λ, inferred at layer c, is refused for exactly that reason.
    assert_eq!(
        infer_term(&psi, 0, Layer::Code, &nil(), &lam, FUEL).map(|_| ()),
        Err(TypeError::LayerMismatch),
    );
    // The Π itself is fine at layer p, where a box's contextual type lives.
    check_type(&psi, 0, Layer::Prog, &nil(), &pi, &Level::Zero, FUEL).unwrap();

    // Checked against that Π, the same λ is refused at layer c …
    assert_eq!(
        check_term(&psi, 0, Layer::Code, &nil(), &lam, &pi, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
    // … and as the payload of a box.
    let boxed = Term::BoxTm(rt(lam));
    let code_ty = Type::CodeTm { ctx: nil(), ty: rty(pi), level: Level::Zero };
    assert_eq!(
        check_term(&psi, 0, Layer::Meta, &nil(), &boxed, &code_ty, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
}

/// `D := Λ(U : Typ_p(·, 0)). elim^Trm (…) (0, ·, Π(x:U).U) (box (λ(x:U). x))`
/// with constant motives `Nat`: the `tm_lam` branch returns the recursive
/// call on the λ's domain, `ty_nat ↦ 0`, `ty_el ↦ 1`. So `D @ T` reads the
/// *syntax* of the layer-p type `T`.
fn domain_decider() -> (Term, Type) {
    let motives = Rc::new(Motives { ty_motive: rty(Type::Nat), tm_motive: rty(Type::Nat) });
    let (el, lam_branch) = (branch_index("ty_el"), branch_index("tm_lam"));
    let branches = all_branches(|i| {
        if i == el {
            rt(Term::Succ(rt(Term::Zero)))
        } else if i == lam_branch {
            // Locals of `tm_lam` are `x_S, x_t`: `x_S` is variable 1.
            rt(v(1))
        } else {
            rt(Term::Zero)
        }
    });
    let u = gty(0, &nil());
    let body = Term::ElimCodeTm {
        ty_motive_level: Level::Zero,
        tm_motive_level: Level::Zero,
        motives,
        branches,
        code_level: Level::Zero,
        ctx: nil(),
        ty: rty(pi0(u.clone(), u.clone())),
        scrut: rt(Term::BoxTm(rt(lam0(u, v(0))))),
    };
    let d = Term::TyLam {
        ctx: nil(),
        arg_level: Level::Zero,
        body_level: Level::Zero,
        body: rt(body),
    };
    let d_ty = Type::TyPi {
        ctx: Box::new(nil()),
        arg_level: Level::Zero,
        body_level: Level::Zero,
        body: rty(Type::Nat),
    };
    (d, d_ty)
}

fn el_nat() -> Type {
    Type::El { level: Level::Zero, tm: rt(Term::TmNat) }
}

/// What the refusal above is for: with a layer-p type variable in code, a
/// closed layer-m term proves `Id(Nat; 0; 1)` in the empty Ψ, L and Γ.
///
/// `Nat ≈ El(TmNat)` at layer p, so for a variable `f : ΠΠ(U : Typ_p). Nat`
/// conversion rightly equates `f @ Nat` and `f @ El(TmNat)` (congruence of
/// `@` in a layer-p argument). `D` of [`domain_decider`] tells the two
/// spellings apart, `D @ Nat ⇝ 0` and `D @ El(TmNat) ⇝ 1`, so `D` must not
/// be a term: its box payload names `U`.
#[test]
fn no_code_recursor_reads_a_layer_p_type() {
    let psi = empty_psi();
    let (d, d_ty) = domain_decider();
    assert_eq!(
        check_term(&psi, 0, Layer::Meta, &nil(), &d, &d_ty, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );

    let at = |f: Term, arg: Type| Term::TyApp { fun: rt(f), arg: rty(arg) };
    // The two arguments are convertible layer-p types …
    assert!(heather_kernel::conv::conv_type(
        &psi, &nil(), Layer::Prog, &Type::Nat, &el_nat(), &Level::Zero, FUEL
    )
    .is_ok());
    // … and D, were it a term, would send them to different numerals.
    assert!(whnf_term(&at(d.clone(), Type::Nat), &nil(), FUEL).unwrap() == Term::Zero);
    assert!(
        whnf_term(&at(d.clone(), el_nat()), &nil(), FUEL).unwrap() == Term::Succ(rt(Term::Zero))
    );

    // cong := λ(f : ΠΠ(U : Typ_p(·,0)). Nat). refl(f @ Nat)
    //       : Π f. Id(Nat; f @ Nat; f @ El(TmNat))          — legitimately typed.
    let cod = id0(Type::Nat, at(v(0), Type::Nat), at(v(0), el_nat()));
    let cong = lam0(
        d_ty.clone(),
        Term::Refl { level: Level::Zero, ty: rty(Type::Nat), tm: rt(at(v(0), Type::Nat)) },
    );
    let proof = Term::App {
        fun: rt(cong),
        dom_level: Level::Zero,
        cod_level: Level::Zero,
        dom: rty(d_ty),
        cod: rty(cod),
        arg: rt(d),
    };
    let zero_is_one = id0(Type::Nat, Term::Zero, Term::Succ(rt(Term::Zero)));
    check_type(&psi, 0, Layer::Meta, &nil(), &zero_is_one, &Level::Zero, FUEL).unwrap();
    // The would-be closed proof of 0 = 1.
    assert_eq!(
        check_term(&psi, 0, Layer::Meta, &nil(), &proof, &zero_is_one, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
}

/// The control for the two tests above: when
/// the λ in the box is in *inference* position — here the function of an
/// annotated application — its domain is judged at layer c and the layer-p
/// variable is refused. The decider is rejected in this spelling.
#[test]
fn inferred_lambda_in_code_refuses_a_layer_p_domain() {
    let psi = psi_prog_ty();
    let u = gty(0, &nil());
    // box (λ(y : Π(x:U).U). y) checked against □(· ⊢ Π(y : Π(x:U).U). Π(x:U).U):
    // the outer domain matches the expected one, so use an application to
    // force inference of the inner λ instead.
    let inner = lam0(u.clone(), v(0));
    let app = Term::App {
        fun: rt(lam0(pi0(u.clone(), u.clone()), v(0))),
        dom_level: Level::Zero,
        cod_level: Level::Zero,
        dom: rty(pi0(u.clone(), u.clone())),
        cod: rty(pi0(u.clone(), u.clone())),
        arg: rt(inner),
    };
    let code_ty = Type::CodeTm { ctx: nil(), ty: rty(pi0(u.clone(), u)), level: Level::Zero };
    assert_eq!(
        check_term(&psi, 0, Layer::Meta, &nil(), &Term::BoxTm(rt(app)), &code_ty, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
}

// ===========================================================================
// The recursors, mechanically: every branch telescope against its β-rule
// ===========================================================================

/// Which family of motives the harness instantiates the recursors at.
#[derive(Clone, Copy, PartialEq)]
enum Shape {
    /// `M(x) := Id(□…; x; x)`.
    Id,
    /// `M(x) := Σ(y : □…). Id(□…; x; y)`.
    Sigma,
}

fn motives(shape: Shape) -> Rc<Motives> {
    // (ℓ, g, x_T. …) over A_T = □(g ⊢ Ty ℓ); (ℓ, g, U_T, x_t. …) over
    // A_t = □(g ⊢ U_T^id @ ℓ).
    let a_ty = Type::CodeTy { ctx: g_ctx(0), level: lv(0) };
    let a_tm = Type::CodeTm { ctx: g_ctx(1), ty: rty(gty(0, &g_ctx(1))), level: lv(0) };
    let over = |a: Type| match shape {
        Shape::Id => id0(a, v(0), v(0)),
        Shape::Sigma => Type::Sigma {
            fst_level: Level::Zero,
            snd_level: Level::Zero,
            fst: rty(a.clone()),
            snd: rty(id0(a, v(1), v(0))),
        },
    };
    Rc::new(Motives { ty_motive: rty(over(a_ty)), tm_motive: rty(over(a_tm)) })
}

/// A motive instance `M[…, box c]` read back: the contextual type `A`, the
/// boxed code, and the canonical inhabitant the identity recursor returns.
struct Instance {
    a: Rc<Type>,
    code: Rc<Term>,
    canon: Term,
}

fn read_instance(shape: Shape, expected: &Type) -> Instance {
    match (shape, expected) {
        (Shape::Id, Type::Id { level, ty, lhs, rhs }) => {
            assert!(lhs == rhs, "an Id-motive instance has one code on both sides");
            Instance {
                a: Rc::clone(ty),
                code: Rc::clone(lhs),
                canon: Term::Refl { level: *level, ty: Rc::clone(ty), tm: Rc::clone(lhs) },
            }
        }
        (Shape::Sigma, Type::Sigma { fst_level, snd_level, fst, snd }) => {
            let Type::Id { level, lhs, .. } = &**snd else { panic!("Σ-motive body is an Id") };
            // `box c` and `A` are closed in local variables, so they are
            // the same syntax outside the Σ binder.
            Instance {
                a: Rc::clone(fst),
                code: Rc::clone(lhs),
                canon: Term::Pair {
                    fst_level: *fst_level,
                    snd_level: *snd_level,
                    fst_ty: Rc::clone(fst),
                    snd_ty: Rc::clone(snd),
                    fst: Rc::clone(lhs),
                    snd: rt(Term::Refl { level: *level, ty: Rc::clone(fst), tm: Rc::clone(lhs) }),
                },
            }
        }
        _ => panic!("the expected type of a branch is not an instance of the motive"),
    }
}

/// The recursor over `box Nat` in the empty context, and its type.
fn outer(shape: Shape, branches: Rc<Branches>) -> (Term, Type) {
    let t = Term::ElimCodeTy {
        ty_motive_level: Level::Zero,
        tm_motive_level: Level::Zero,
        motives: motives(shape),
        branches,
        code_level: Level::Zero,
        ctx: nil(),
        scrut: rt(Term::BoxTy(rty(Type::Nat))),
    };
    let a = Type::CodeTy { ctx: nil(), level: Level::Zero };
    let b = Term::BoxTy(rty(Type::Nat));
    let ty = match shape {
        Shape::Id => id0(a, b.clone(), b),
        Shape::Sigma => Type::Sigma {
            fst_level: Level::Zero,
            snd_level: Level::Zero,
            fst: rty(a.clone()),
            snd: rty(id0(a, b, v(0))),
        },
    };
    (t, ty)
}

fn accepts(shape: Shape, branches: Rc<Branches>) -> Result<(), TypeError> {
    let (t, ty) = outer(shape, branches);
    check_term(&empty_psi(), 0, Layer::Meta, &nil(), &t, &ty, &Level::Zero, FUEL)
}

/// `core`, which ignores the telescope's recursive-call locals, made to
/// *use* each of them at its declared type: `(λ(y : T_k). …) x_k`, nested.
/// After β the `x_k` are the recursive calls the rule supplies, so the
/// reduct type-checks only if each call has the type its local declares.
fn use_locals(core: Term, site: &RefusedSite, expected: &Type) -> Term {
    let entries = site.gamma.entries.to_vec();
    let n = entries.len() as u32;
    let mut body = core;
    for (k, e) in entries.iter().enumerate() {
        let k = k as u32;
        let dom = rty(e.ty.shift_local(n - k));
        body = Term::App {
            fun: rt(Term::Lam {
                dom_level: e.level,
                cod_level: site.level,
                dom: Rc::clone(&dom),
                body: rt(body.shift_local(1)),
            }),
            dom_level: e.level,
            cod_level: site.level,
            dom,
            cod: rty(expected.shift_local(1)),
            arg: rt(v(n - 1 - k)),
        };
    }
    body
}

/// Everything the harness learns about the recursors at one motive shape.
struct Harness {
    /// The identity-like branches, all 66, each using its recursive locals.
    good: Vec<Rc<Term>>,
    /// Where each branch is checked: its Γ (the recursive-call locals) and
    /// its expected type, as the kernel's own telescope gives them.
    sites: Vec<RefusedSite>,
}

/// Read every branch telescope out of the kernel through `locate_refusal`
/// (the telescopes themselves are `pub(crate)`): with branches `0..i` good
/// and an ill-typed marker in branch `i`, the refusal site is branch `i`'s
/// check, whose Γ and expected type are the telescope's.
fn harness(shape: Shape) -> Harness {
    assert_eq!(NAMES, &heather_kernel::rec::BRANCH_NAMES[..]);
    let marker = rt(Term::Zero);
    let mut good: Vec<Rc<Term>> = Vec::new();
    let mut sites = Vec::new();
    for i in 0..NAMES.len() {
        let branches = all_branches(|j| if j < i { Rc::clone(&good[j]) } else { Rc::clone(&marker) });
        let (t, ty) = outer(shape, branches);
        let site = locate_refusal(&empty_psi(), 0, Layer::Meta, &nil(), &t, &ty, &Level::Zero, FUEL)
            .unwrap_or_else(|| panic!("branch {} accepted an ill-typed marker", NAMES[i]));
        assert!(site.term == Term::Zero, "the refusal for {} is not at its marker", NAMES[i]);
        let expected = site.expected.clone().expect("a marker is refused at its closing conversion");
        let inst = read_instance(shape, &expected);
        good.push(rt(use_locals(inst.canon, &site, &expected)));
        sites.push(site);
    }
    Harness { good, sites }
}

impl Harness {
    fn branches(&self) -> Rc<Branches> {
        all_branches(|j| Rc::clone(&self.good[j]))
    }

    fn with_branch(&self, i: usize, t: Term) -> Rc<Branches> {
        let t = rt(t);
        all_branches(|j| if j == i { Rc::clone(&t) } else { Rc::clone(&self.good[j]) })
    }

    /// The recursor (all good branches) applied to `box code : a`, in the
    /// scope `a` is read in. Motives and branches are closed, so they need
    /// no shifting into a branch scope.
    fn redex(&self, shape: Shape, a: &Type, code: &Rc<Term>) -> Term {
        match a {
            Type::CodeTy { ctx, level } => Term::ElimCodeTy {
                ty_motive_level: Level::Zero,
                tm_motive_level: Level::Zero,
                motives: motives(shape),
                branches: self.branches(),
                code_level: *level,
                ctx: ctx.clone(),
                scrut: Rc::clone(code),
            },
            Type::CodeTm { ctx, ty, level } => Term::ElimCodeTm {
                ty_motive_level: Level::Zero,
                tm_motive_level: Level::Zero,
                motives: motives(shape),
                branches: self.branches(),
                code_level: *level,
                ctx: ctx.clone(),
                ty: Rc::clone(ty),
                scrut: Rc::clone(code),
            },
            _ => panic!("a motive instance is over a contextual type"),
        }
    }
}

/// Step a recursor redex until its β-rule has fired (the term recursor
/// first normalizes its type annotation, which is not the β step).
fn fire(redex: &Term, gamma: &LocalCtx) -> Option<Term> {
    let mut cur = redex.clone();
    for _ in 0..16 {
        let next = step_term(&cur, gamma).expect("fuel")?;
        if !matches!(next, Term::ElimCodeTy { .. } | Term::ElimCodeTm { .. }) {
            return Some(next);
        }
        cur = next;
    }
    None
}

/// Subject reduction of every branch at its generic instance. For branch
/// `i`, inside the branch's own telescope scope (reached by putting the
/// term *in* branch `i`), the recursor applied to the telescope's canonical
/// code must (a) have the branch's declared result type and (b) β-reduce to
/// a term that still has it. (b) fails if the β-rule hands the branch its
/// universe levels, payloads or recursive calls in another order, at
/// another type, context or level than the telescope declares.
fn subject_reduction_of_all_branches(shape: Shape) {
    let h = harness(shape);
    assert_eq!(accepts(shape, h.branches()), Ok(()), "the identity-like recursor is refused");
    let mut failures = Vec::new();
    for i in 0..NAMES.len() {
        let site = &h.sites[i];
        let expected = site.expected.as_ref().unwrap();
        let inst = read_instance(shape, expected);
        let redex = h.redex(shape, &inst.a, &inst.code);
        if let Err(e) = accepts(shape, h.with_branch(i, redex.clone())) {
            failures.push(format!("{}: redex not at the branch's type: {e:?}", NAMES[i]));
            continue;
        }
        let Some(reduct) = fire(&redex, &site.gamma) else {
            // `tm_var`'s canonical code is `box (u_x^id)` for a layer-v
            // global variable `u_x`, on which the recursor rightly blocks;
            // `pin_recursor_beta_on_a_local_variable` covers its β-rule.
            if NAMES[i] != "tm_var" {
                failures.push(format!("{}: the β-rule does not fire on the canonical code", NAMES[i]));
            }
            continue;
        };
        assert!(NAMES[i] != "tm_var", "the recursor fired on a global variable");
        if let Err(e) = accepts(shape, h.with_branch(i, reduct)) {
            failures.push(format!("{}: reduct not at the branch's type: {e:?}", NAMES[i]));
        }
    }
    assert!(failures.is_empty(), "subject reduction fails:\n{}", failures.join("\n"));
}

/// All 66 branches, `Id` motives.
#[test]
fn recursor_beta_preserves_types_id_motive() {
    subject_reduction_of_all_branches(Shape::Id);
}

/// All 66 branches, `Σ` motives (a second shape,
/// so that nothing hinges on `Id`'s own conversion rule).
#[test]
fn recursor_beta_preserves_types_sigma_motive() {
    subject_reduction_of_all_branches(Shape::Sigma);
}

/// The `tm_var` β-rule, which the generic
/// instance cannot reach: on `box x` for a local `x : Nat` of the code's
/// own context it fires, and the reduct keeps the redex's type.
#[test]
fn recursor_beta_on_a_local_variable() {
    let psi = empty_psi();
    for shape in [Shape::Id, Shape::Sigma] {
        let h = harness(shape);
        let delta = nil().extended(rty(Type::Nat), Level::Zero);
        let a = Type::CodeTm { ctx: delta, ty: rty(Type::Nat), level: Level::Zero };
        let code = Term::BoxTm(rt(v(0)));
        let redex = h.redex(shape, &a, &rt(code.clone()));
        let (ty, _) = infer_term(&psi, 0, Layer::Meta, &nil(), &redex, FUEL).unwrap();
        let reduct = fire(&redex, &nil()).expect("tm_var fires on a local variable");
        assert_eq!(check_term(&psi, 0, Layer::Meta, &nil(), &reduct, &ty, &Level::Zero, FUEL), Ok(()));
        // And the recursor blocks on a *global* term variable, at any layer.
        for layer in [Layer::Var, Layer::Code] {
            let psi_u = GlobalCtx::new(vec![GlobalBinding::Tm {
                ctx: nil(), layer, ty: rty(Type::Nat), level: Level::Zero, body: None,
            }]);
            let u = Term::GlobalTm { var: GlobalVar::index(0), subst: LocalSubst::id(&nil()) };
            let stuck = h.redex(shape, &box_nat_ty(), &rt(Term::BoxTm(rt(u))));
            assert!(infer_term(&psi_u, 0, Layer::Meta, &nil(), &stuck, FUEL).is_ok());
            assert!(fire(&stuck, &nil()).is_none());
        }
    }
}

// ===========================================================================
// `NatLit` in a box payload: the term recursor reads it as `Succ(pred)` /
// `Zero`, which `==` on code tells apart
// (`issues/natlit-in-code-is-not-its-unary-spelling.md`, open)
// ===========================================================================

fn box_nat_ty() -> Type {
    Type::CodeTm { ctx: nil(), ty: rty(Type::Nat), level: Level::Zero }
}

/// Subject reduction for the recursor on a numeral literal in code: if
/// `box 1` (a `NatLit`) is code, the reduct of the identity recursor on it
/// has the redex's type. Today `box 1` is admitted, `tm_succ` fires on it,
/// and the reduct is refused: the branch speaks of `box (succ u)`, the redex
/// of `box 1`, and conversion at `□` is `==` on the payload.
#[test]
#[ignore = "open: issues/natlit-in-code-is-not-its-unary-spelling.md"]
fn recursor_on_a_numeral_literal_in_code_preserves_its_type() {
    let psi = empty_psi();
    let lit = Term::BoxTm(rt(nat_lit(1)));
    if check_term(&psi, 0, Layer::Meta, &nil(), &lit, &box_nat_ty(), &Level::Zero, FUEL).is_err() {
        // Refusing the literal as code is one way to close the issue.
        return;
    }
    let h = harness(Shape::Id);
    let redex = h.redex(Shape::Id, &box_nat_ty(), &rt(lit.clone()));
    let ty = id0(box_nat_ty(), lit.clone(), lit.clone());
    assert_eq!(check_term(&psi, 0, Layer::Meta, &nil(), &redex, &ty, &Level::Zero, FUEL), Ok(()));
    let reduct = fire(&redex, &nil()).expect("tm_succ fires on a literal");
    assert_eq!(check_term(&psi, 0, Layer::Meta, &nil(), &reduct, &ty, &Level::Zero, FUEL), Ok(()));
}

/// Two closed codes a closed term proves equal are convertible. Today `snd`
/// of the Σ-motive identity recursor at `box 1`, whose first component
/// computes to `box (succ 0)`, proves `Id(□(· ⊢ Nat); box 1; box (succ 0))`,
/// and `refl` does not.
#[test]
#[ignore = "open: issues/natlit-in-code-is-not-its-unary-spelling.md"]
fn a_numeral_literal_in_code_is_its_unary_spelling() {
    let psi = empty_psi();
    let lit = Term::BoxTm(rt(nat_lit(1)));
    let unary = Term::BoxTm(rt(Term::Succ(rt(Term::Zero))));
    let h = harness(Shape::Sigma);
    let e = h.redex(Shape::Sigma, &box_nat_ty(), &rt(lit.clone()));
    let proof = Term::Snd {
        fst_level: Level::Zero,
        snd_level: Level::Zero,
        fst_ty: rty(box_nat_ty()),
        snd_ty: rty(id0(box_nat_ty(), lit.clone(), v(0))),
        pair: rt(e),
    };
    let claim = id0(box_nat_ty(), lit.clone(), unary);
    let refl = Term::Refl { level: Level::Zero, ty: rty(box_nat_ty()), tm: rt(lit) };
    let proved = check_term(&psi, 0, Layer::Meta, &nil(), &proof, &claim, &Level::Zero, FUEL).is_ok();
    let convertible = check_term(&psi, 0, Layer::Meta, &nil(), &refl, &claim, &Level::Zero, FUEL).is_ok();
    assert!(!proved || convertible, "the recursor proves an equation between codes conversion refuses");
}

// ===========================================================================
// The rules beside them
// ===========================================================================

/// `ω` is the level of `ΠΠℓ. T` only:
/// it is not a writable annotation, a `ΠΠ` type is not a Π domain, a
/// context entry, a box payload type or a global binding's type, and a
/// level application's arguments are scoped.
#[test]
fn omega_and_level_scoping() {
    let psi = empty_psi();
    let upi = Type::UPi { num_vars: 1, level: Level::Zero, body: rty(Type::Nat) };
    check_type(&psi, 0, Layer::Meta, &nil(), &upi, &Level::Omega, FUEL).unwrap();
    // ω written as an annotation.
    assert_eq!(
        check_type(&psi, 0, Layer::Meta, &nil(), &Type::Ty(Level::Omega), &Level::Omega, FUEL),
        Err(TypeError::IllFormedLevel),
    );
    for l in [Level::Zero, Level::Omega] {
        // A ΠΠ type as a Π domain, at either annotation.
        let pi = Type::Pi { dom_level: l, cod_level: Level::Zero, dom: rty(upi.clone()), cod: rty(Type::Nat) };
        assert!(check_type(&psi, 0, Layer::Meta, &nil(), &pi, &l, FUEL).is_err());
        // … as a global term binding's type …
        let b = GlobalBinding::Tm { ctx: nil(), layer: Layer::Code, ty: rty(upi.clone()), level: l, body: None };
        assert!(check_global_ctx(&GlobalCtx::new(vec![b]), 0, FUEL).is_err());
        // … and as the type of a box payload.
        let code = Type::CodeTm { ctx: nil(), ty: rty(upi.clone()), level: l };
        assert!(check_type(&psi, 0, Layer::Meta, &nil(), &code, &Level::Zero, FUEL).is_err());
    }
    // Nested ΠΠ: the body of a ΠΠ is at a well-formed level, never ω.
    let nested = Type::UPi { num_vars: 1, level: Level::Omega, body: rty(upi.clone()) };
    assert!(check_type(&psi, 0, Layer::Meta, &nil(), &nested, &Level::Omega, FUEL).is_err());
    // (Λℓ. 0) $ ℓ₀ with no ℓ₀ in scope, and with ω.
    let ulam = Term::ULam { num_vars: 1, level: Level::Zero, body: rt(Term::Zero) };
    for bad in [lv(0), Level::Omega] {
        let app = Term::UApp { fun: rt(ulam.clone()), levels: vec![bad] };
        assert_eq!(
            infer_term(&psi, 0, Layer::Meta, &nil(), &app, FUEL).map(|_| ()),
            Err(TypeError::IllFormedLevel),
        );
    }
    // A universe variable out of scope in a type former.
    assert_eq!(
        check_type(&psi, 0, Layer::Prog, &nil(), &Type::Ty(lv(0)), &Level::succ(lv(0)), FUEL),
        Err(TypeError::IllFormedLevel),
    );
}

/// The modal formers are layer-m only,
/// and a layer-p global is not referable from a box payload.
#[test]
fn layer_discipline_of_box_and_globals() {
    let psi = empty_psi();
    let code_ty = Type::CodeTy { ctx: nil(), level: Level::Zero };
    let boxed = Term::BoxTy(rty(Type::Nat));
    assert_eq!(check_term(&psi, 0, Layer::Meta, &nil(), &boxed, &code_ty, &Level::Zero, FUEL), Ok(()));
    for layer in [Layer::Var, Layer::Code, Layer::Prog] {
        assert!(check_term(&psi, 0, layer, &nil(), &boxed, &code_ty, &Level::Zero, FUEL).is_err());
        assert!(check_type(&psi, 0, layer, &nil(), &code_ty, &Level::Zero, FUEL).is_err());
    }
    // box (box Nat): no layer-m former inside code.
    let nested = Term::BoxTm(rt(boxed.clone()));
    let nested_ty = Type::CodeTm { ctx: nil(), ty: rty(code_ty.clone()), level: Level::Zero };
    assert!(check_term(&psi, 0, Layer::Meta, &nil(), &nested, &nested_ty, &Level::Zero, FUEL).is_err());
    // U : Typ_p is not code: box U is refused, at the U^δ rule.
    let psi_p = psi_prog_ty();
    assert_eq!(
        check_term(&psi_p, 0, Layer::Meta, &nil(), &Term::BoxTy(rty(gty(0, &nil()))), &code_ty, &Level::Zero, FUEL),
        Err(TypeError::LayerMismatch),
    );
    // Binding layers: a type binding at m or v, a term binding at p or m.
    for layer in [Layer::Var, Layer::Meta] {
        let b = GlobalBinding::Ty { ctx: nil(), layer, level: Level::Zero };
        assert_eq!(check_global_ctx(&GlobalCtx::new(vec![b]), 0, FUEL), Err(TypeError::LayerMismatch));
    }
    for layer in [Layer::Prog, Layer::Meta] {
        let b = GlobalBinding::Tm { ctx: nil(), layer, ty: rty(Type::Nat), level: Level::Zero, body: None };
        assert_eq!(check_global_ctx(&GlobalCtx::new(vec![b]), 0, FUEL), Err(TypeError::LayerMismatch));
    }
}

fn def(ty: Type, body: Term) -> GlobalBinding {
    GlobalBinding::Tm { ctx: nil(), layer: Layer::Code, ty: rty(ty), level: Level::Zero, body: Some(rt(body)) }
}

fn const_tm(p: u32) -> Term {
    Term::GlobalTm { var: GlobalVar::constant(p), subst: LocalSubst::id(&nil()) }
}

/// A definition's body is checked
/// against its declared type in the prefix before it: no ill-typed body, no
/// self reference, no forward reference, no constant under a universe
/// variable, and a constant is not reachable by index.
#[test]
fn definitions_are_checked_in_their_prefix() {
    let psi = empty_psi();
    let ok = def(Type::Nat, Term::Zero);
    assert_eq!(check_signature_extension(&psi, &[ok.clone()], 0, FUEL), Ok(()));
    // Ill-typed body.
    let bad = def(Type::Nat, Term::TmNat);
    assert!(check_signature_extension(&psi, &[bad], 0, FUEL).is_err());
    // Self reference: `c₀ := succ c₀`.
    let selfref = def(Type::Nat, Term::Succ(rt(const_tm(0))));
    assert!(check_signature_extension(&psi, &[selfref], 0, FUEL).is_err());
    // Forward reference: `c₀ := c₁`, `c₁ := 0`.
    let fwd = def(Type::Nat, const_tm(1));
    assert!(check_signature_extension(&psi, &[fwd, ok.clone()], 0, FUEL).is_err());
    // A false statement is not provable by naming itself.
    let falsum = id0(Type::Nat, Term::Zero, Term::Succ(rt(Term::Zero)));
    assert!(check_signature_extension(&psi, &[def(falsum, const_tm(0))], 0, FUEL).is_err());
    // The signature grows only at an empty L.
    assert_eq!(
        check_signature_extension(&psi, &[ok.clone()], 1, FUEL),
        Err(TypeError::SignatureUnderUniverses),
    );
    // A committed constant is addressed by position, never by index.
    let mut sig = GlobalCtx::default();
    sig.commit(ok);
    assert_eq!(check_global_ctx(&sig, 0, FUEL), Ok(()));
    let by_index = Term::GlobalTm { var: GlobalVar::index(0), subst: LocalSubst::id(&nil()) };
    assert!(matches!(
        infer_term(&sig, 0, Layer::Prog, &nil(), &by_index, FUEL),
        Err(TypeError::MisspelledGlobal(_) | TypeError::UnboundGlobalVar(_))
    ));
    assert!(infer_term(&sig, 0, Layer::Prog, &nil(), &const_tm(0), FUEL).is_ok());
    assert!(matches!(
        infer_term(&sig, 0, Layer::Prog, &nil(), &const_tm(1), FUEL),
        Err(TypeError::MisspelledGlobal(_) | TypeError::UnboundGlobalVar(_))
    ));
}
