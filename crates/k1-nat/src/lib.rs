#![forbid(unsafe_code)]
//! Built-in checked, axiom-free `Nat` arithmetic prelude (`add`, `mul`, `le`,
//! `lt` and their base algebraic/order laws), independent of any tactic crate.
//!
//! Addition and multiplication recurse on the first argument, with
//! `(S a) * b = b + a * b`. `Lt a b` reduces to `Le (S a) b`. `Le` is sealed
//! behind a proof-irrelevant sigma package so conversion never unfolds large
//! open inequalities; use the installed laws instead of unfolding `Le`.
//!
//! All indices are absolute environment IDs.

use k1::{Decl, Draft, Entry, Env, Expr, LevelExpr, Node::*, hash::HashMap};
use std::sync::OnceLock;

/// Number of kernel declarations installed by [`NatPrelude`].
pub const BLOCK_LEN: usize = 60;

fn n() -> Expr {
    Nat.expr()
}
fn z() -> Expr {
    Zero.expr()
}
fn s(x: Expr) -> Expr {
    Succ(x).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn bot() -> Expr {
    Empty(LevelExpr::zero()).expr()
}
fn eq(x: Expr, y: Expr) -> Expr {
    Id(n(), x, y).expr()
}
fn refl(x: Expr) -> Expr {
    Refl(n(), x).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn bind(ctx: &[Expr], body: Expr, f: fn(Expr, Expr) -> Expr) -> Expr {
    ctx.iter().rev().fold(body, |b, t| f(t.clone(), b))
}
fn universe() -> Expr {
    Sort(LevelExpr::zero()).expr()
}
fn triv() -> Expr {
    Triv(LevelExpr::zero()).expr()
}

/// Non-dependent `Nat` recursion over a fixed motive `m`.
pub fn rec(m: Expr, b: Expr, step: Expr, x: Expr) -> Expr {
    ElimNat(lam(n(), m.clone()), b, lam(n(), lam(m, step)), x).expr()
}

/// Truncated `Nat` subtraction in core syntax. Recurses on `b`, returning
/// the function `a ↦ a - b`. Both successors cancel by conversion.
pub fn nat_sub(a: Expr, b: Expr) -> Expr {
    let step = lam(n(), rec(n(), z(), v(3).app(v(1)), v(0)));
    rec(pi(n(), n()), lam(n(), v(0)), step, b).app(a)
}

/// Replace every occurrence of constant `id` in `t`, passing binder depth to `new`.
pub fn replaced(t: &Expr, id: u32, new: &dyn Fn(u32) -> Expr, depth: u32) -> k1::Result<Expr> {
    fn go(
        t: &Expr,
        id: u32,
        new: &dyn Fn(u32) -> Expr,
        depth: u32,
        memo: &mut HashMap<(usize, u32), Expr>,
    ) -> k1::Result<Expr> {
        let key = ((&**t as *const k1::Node) as usize, depth);
        if let Some(hit) = memo.get(&key) {
            return Ok(hit.clone());
        }
        let out = if matches!(&**t, Const(i, _) if *i == id) {
            new(depth)
        } else {
            let mut changed = false;
            let mapped = t.map(
                &mut (&mut *memo, &mut changed),
                |(memo, changed), e, d| {
                    let r = go(e, id, new, depth + d, memo)?;
                    if !std::ptr::eq(&*r, &**e) {
                        **changed = true;
                    }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )?;
            if changed { mapped.expr() } else { t.clone() }
        };
        memo.insert(key, out.clone());
        Ok(out)
    }
    go(t, id, new, depth, &mut HashMap::default())
}

/// Absolute IDs of closed monomorphic constants. Addition and multiplication
/// compute on their first argument and `Lt x y` computes to `Le (S x) y`. `Le`
/// is propositionally equal to its recursive definition. Use the installed laws
/// for it instead of unfolding it.
///
/// The theorem arguments below are in application order. All letters
/// denote `Nat` terms, equality is `Id Nat`, and false is `Empty 0`.
///
/// ```text
/// sym x y             : x=y -> y=x
/// trans x y z         : x=y -> y=z -> x=z
/// add_cong x y u w    : x=u -> y=w -> x+y=u+w
/// mul_cong x y u w    : x=u -> y=w -> x*y=u*w
/// succ_cong x y       : x=y -> S x=S y
/// assoc y z x         : (x+y)+z=x+(y+z)
/// swap x y z          : x+(y+z)=y+(x+z)
/// add_succ y x        : x+S y=S(x+y)
/// add_zero x          : x+0=x
/// mul_comm y x        : x*y=y*x
/// nonneg x            : 0<=x
/// of_eq x y           : x=y -> x<=y
/// sum c d a b         : a<=b -> c<=d -> a+c<=b+d
/// cast x y u w        : x=u -> y=w -> u<=w -> x<=y
/// weaken x y          : x<=y -> x<=S y
/// absurd x            : S x<=x -> false
/// total x y           : (S x<=y -> false) -> y<=x
/// antisymm x y        : x<=y -> y<=x -> x=y
/// ```
#[derive(Clone, Debug)]
pub struct NatArithIds {
    pub add: u32,
    pub mul: u32,
    pub le: u32,
    pub lt: u32,
    pub sym: u32,
    pub trans: u32,
    pub add_cong: u32,
    pub mul_cong: u32,
    pub succ_cong: u32,
    pub assoc: u32,
    pub swap: u32,
    pub add_succ: u32,
    pub add_zero: u32,
    pub mul_comm: u32,
    pub nonneg: u32,
    pub of_eq: u32,
    pub sum: u32,
    pub cast: u32,
    pub weaken: u32,
    pub absurd: u32,
    pub total: u32,
    pub antisymm: u32,
}

/// Installed built-in `Nat` arithmetic prelude. Field reads such as `laws.add`
/// use [`NatArithIds`] through shared dereferencing. Only the installer can
/// construct a handle.
///
/// ```compile_fail
/// use heather_k1_nat::NatPrelude;
/// fn substitute(mut laws: NatPrelude, axiom: u32) {
///     laws.absurd = axiom;
/// }
/// ```
#[derive(Clone, Debug)]
pub struct NatPrelude {
    ids: NatArithIds,
    unique: u32,
    within: Within,
    block_base: u32,
    block: std::sync::Arc<[ExpectedDef]>,
}

// All installed definitions are monomorphic. Keep only what K1 exposes.
#[derive(Debug)]
struct ExpectedDef {
    ty: Expr,
    body: Option<Expr>,
}

impl std::ops::Deref for NatPrelude {
    type Target = NatArithIds;

    fn deref(&self) -> &Self::Target {
        &self.ids
    }
}

/// The laws that arithmetic replay uses inside. There `mul` is a sealed
/// product that doesn't compute, so the kernel never unfolds `1000 * x` to
/// compare two sums. [`Within::carried`] transports proofs back to the real `mul`.
#[derive(Clone, Debug)]
pub struct Within {
    ids: NatArithIds,
    /// Path from the sealed product back to the real `mul`.
    path: Expr,
}

impl std::ops::Deref for Within {
    type Target = NatArithIds;

    fn deref(&self) -> &Self::Target {
        &self.ids
    }
}

/// Replay lemmas occupying a checked contiguous block right after `lt`.
#[derive(Clone, Copy, Debug)]
pub enum Aux {
    EvalMul = 1,
    MulOne,
    MulZero,
    Distrib,
    Spread,
    Product,
    Scale,
    Pad,
}

impl Within {
    /// Constant ID of an installed auxiliary replay lemma.
    #[inline]
    pub fn aux_id(&self, law: Aux) -> k1::Result<u32> {
        self.lt.checked_add(law as u32).ok_or(k1::Error::Overflow)
    }

    /// Constant ID of the path from the sealed product back to the real `mul`.
    #[inline]
    pub fn path_id(&self) -> u32 {
        match *self.path {
            Const(id, _) => id,
            _ => unreachable!("Within::path is always a monomorphic constant"),
        }
    }

    pub fn aux(&self, law: Aux) -> k1::Result<Expr> {
        Ok(c(self.aux_id(law)?))
    }

    /// Transport a proof of `ty` about the sealed product to one about the real `mul`.
    /// `ty` is given two variables further in.
    pub fn carried(&self, ty: &Expr, mul: u32, proof: Expr) -> k1::Result<Expr> {
        let op = pi(n(), pi(n(), n()));
        let family = replaced(ty, mul, &|d| v(d + 1), 0)?;
        Ok(J(lam(op.clone(), lam(Id(op, c(self.mul), v(0)).expr(), family)), proof, self.path.clone()).expr())
    }
}

// J with a non-path-dependent motive, in the context of the endpoint.
fn subst(start: Expr, end: Expr, base: Expr, p: Expr) -> k1::Result<Expr> {
    let mut f = k1::Fuel::new(10000);
    let path = eq(f.shift(&start, 1, 0)?, v(0));
    Ok(J(lam(n(), lam(path, f.shift(&end, 1, 0)?)), base, p).expr())
}

fn def(env: &mut Installer<'_>, ctx: &[Expr], ty: Expr, body: Expr, reducible: bool) -> k1::Result<u32> {
    let ty = bind(ctx, ty, pi);
    let body = bind(ctx, body, lam);
    env.block.push(ExpectedDef {
        ty: ty.clone(),
        body: reducible.then(|| body.clone()),
    });
    let decl = Decl::Def { univ_params: 0, ty, body, reducible };
    let id = env.kernel.add(&decl)?;
    if let Some(decls) = &mut env.decls {
        decls.push(decl);
    }
    Ok(id)
}

/// Where the laws go.
enum Kernel<'a> {
    Checking(&'a mut Env),
    /// Something else checks the laws, once for all who use them.
    Assuming(&'a mut Draft),
}

impl Kernel<'_> {
    fn add(&mut self, decl: &Decl) -> k1::Result<u32> {
        match self {
            Self::Checking(env) => Ok(env.add(decl, 1_000_000)?.start),
            Self::Assuming(draft) => {
                let id = u32::try_from(draft.len()).map_err(|_| k1::Error::Overflow)?;
                draft.assume(id, decl.clone())?;
                Ok(id)
            }
        }
    }

    fn decl(&self, id: u32) -> k1::Result<&Entry> {
        match self {
            Self::Checking(env) => env.decl(id),
            Self::Assuming(draft) => draft.decl(id),
        }
    }
}

struct Installer<'a> {
    kernel: Kernel<'a>,
    block: Vec<ExpectedDef>,
    decls: Option<&'a mut Vec<Decl>>,
}

// Last argument is the induction variable, following fixed Nat parameters.
fn induction(env: &mut Installer<'_>, params: usize, m: Expr, base: Expr, step: Expr) -> k1::Result<u32> {
    // Insert the scrutinee binder outside the recursor's three branches.
    let mut f = k1::Fuel::new(10000);
    let motive = lam(n(), m.clone());
    let branch = lam(n(), lam(m.clone(), step));
    def(
        env,
        &vec![n(); params + 1],
        m,
        ElimNat(
            f.shift(&motive, 1, 0)?,
            f.shift(&base, 1, 0)?,
            f.shift(&branch, 1, 0)?,
            v(0),
        )
        .expr(),
        false,
    )
}

// k1 compares equalities by reducing their endpoints. On open terms
// like 1000*x and Le 1000 x this unfolds a recursor under each of 1000
// stuck eliminators. Package the operation with a path to its definition
// and transport the checked laws along that path, keeping conversion flat.
struct Sealed {
    raw: u32,
    op: u32,
    path: Expr,
}
impl Sealed {
    fn new(env: &mut Installer<'_>, raw: u32) -> k1::Result<Self> {
        let ty = env.kernel.decl(raw)?.ty.clone();
        let pair = Sigma(ty.clone(), Id(ty.clone(), c(raw), v(0)).expr()).expr();
        let body = Pair(pair.clone(), c(raw), Refl(ty.clone(), c(raw)).expr()).expr();
        let pkg = def(env, &[], pair, body, false)?;
        let op = def(env, &[], ty, Fst(c(pkg)).expr(), true)?;
        Ok(Self { raw, op, path: Snd(c(pkg)).expr() })
    }
    fn lift(&self, env: &mut Installer<'_>, law: u32) -> k1::Result<u32> {
        let ty = env.kernel.decl(self.raw)?.ty.clone();
        let family = replaced(&env.kernel.decl(law)?.ty, self.raw, &v, 0)?;
        let target = k1::Fuel::new(10000).sub(&family, &c(self.op))?;
        let motive = lam(ty.clone(), lam(Id(ty, c(self.raw), v(0)).expr(),
            k1::Fuel::new(10000).shift(&family, 1, 0)?));
        def(env, &[], target, J(motive, c(law), self.path.clone()).expr(), false)
    }
}

fn shift_consts(
    t: &Expr,
    by: u32,
    memo: &mut HashMap<*const k1::Node, Expr>,
) -> k1::Result<Expr> {
    if by == 0 {
        return Ok(t.clone());
    }
    let key = &**t as *const k1::Node;
    if let Some(hit) = memo.get(&key) {
        return Ok(hit.clone());
    }
    let out = match &**t {
        Const(i, ls) => Const(i.checked_add(by).ok_or(k1::Error::Overflow)?, ls.clone()).expr(),
        _ => {
            let mut changed = false;
            let mapped = t.map(
                &mut (&mut *memo, &mut changed),
                |(memo, changed), e, _| {
                    let r = shift_consts(e, by, memo)?;
                    if !std::ptr::eq(&*r, &**e) {
                        **changed = true;
                    }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )?;
            if changed { mapped.expr() } else { t.clone() }
        }
    };
    memo.insert(key, out.clone());
    Ok(out)
}

fn shift_decl(d: &Decl, by: u32, memo: &mut HashMap<*const k1::Node, Expr>) -> k1::Result<Decl> {
    if by == 0 {
        return Ok(d.clone());
    }
    match d {
        Decl::Def { univ_params, ty, body, reducible } => Ok(Decl::Def {
            univ_params: *univ_params,
            ty: shift_consts(ty, by, memo)?,
            body: shift_consts(body, by, memo)?,
            reducible: *reducible,
        }),
        Decl::Axiom { univ_params, ty } => Ok(Decl::Axiom {
            univ_params: *univ_params,
            ty: shift_consts(ty, by, memo)?,
        }),
        _ => Err(k1::Error::InvalidBlock),
    }
}

impl NatArithIds {
    fn shift(&self, by: u32) -> k1::Result<Self> {
        let add = |id: u32| id.checked_add(by).ok_or(k1::Error::Overflow);
        Ok(Self {
            add: add(self.add)?,
            mul: add(self.mul)?,
            le: add(self.le)?,
            lt: add(self.lt)?,
            sym: add(self.sym)?,
            trans: add(self.trans)?,
            add_cong: add(self.add_cong)?,
            mul_cong: add(self.mul_cong)?,
            succ_cong: add(self.succ_cong)?,
            assoc: add(self.assoc)?,
            swap: add(self.swap)?,
            add_succ: add(self.add_succ)?,
            add_zero: add(self.add_zero)?,
            mul_comm: add(self.mul_comm)?,
            nonneg: add(self.nonneg)?,
            of_eq: add(self.of_eq)?,
            sum: add(self.sum)?,
            cast: add(self.cast)?,
            weaken: add(self.weaken)?,
            absurd: add(self.absurd)?,
            total: add(self.total)?,
            antisymm: add(self.antisymm)?,
        })
    }
}

impl NatPrelude {
    fn base_template() -> &'static (Self, Vec<Decl>) {
        static TEMPLATE: OnceLock<(NatPrelude, Vec<Decl>)> = OnceLock::new();
        TEMPLATE.get_or_init(|| {
            let mut draft = Draft::default();
            let mut decls = Vec::with_capacity(BLOCK_LEN);
            let laws = Self::append(Kernel::Assuming(&mut draft), Some(&mut decls))
                .expect("base NatPrelude template");
            (laws, decls)
        })
    }

    /// The canonical 60 prelude declarations numbered relative to slot 0.
    pub fn base_decls() -> &'static [Decl] {
        &Self::base_template().1
    }

    /// Construct a [`NatPrelude`] handle for an already-installed prelude block
    /// starting at `base`, without touching any [`Draft`].
    pub fn at_base(base: u32) -> k1::Result<Self> {
        let (tpl, _) = Self::base_template();
        if base == 0 {
            return Ok(tpl.clone());
        }
        let ids = tpl.ids.shift(base)?;
        let unique = tpl.unique.checked_add(base).ok_or(k1::Error::Overflow)?;
        let mut memo = HashMap::default();
        let within = Within {
            ids: tpl.within.ids.shift(base)?,
            path: shift_consts(&tpl.within.path, base, &mut memo)?,
        };
        Ok(Self { ids, unique, within, block_base: 0, block: tpl.block.clone() })
    }

    /// Assume all 60 prelude declarations into `draft` starting at `base`
    /// (`draft.len() == base`), returning its handle.
    pub fn assume_into_draft(draft: &mut Draft, base: u32) -> k1::Result<Self> {
        if draft.len() != base as usize {
            return Err(k1::Error::InvalidBlock);
        }
        let (_, tpl_decls) = Self::base_template();
        let mut memo = HashMap::default();
        for (i, d) in tpl_decls.iter().enumerate() {
            let id = base.checked_add(i as u32).ok_or(k1::Error::Overflow)?;
            draft.assume(id, shift_decl(d, base, &mut memo)?)?;
        }
        Self::at_base(base)
    }

    /// ID of `le_unique x y p q : Id (x <= y) p q`.
    pub fn le_unique(&self) -> u32 {
        self.unique
    }

    /// Canonical `[add, mul, le, lt]` constant IDs.
    pub fn ops(&self) -> [u32; 4] {
        [self.ids.add, self.ids.mul, self.ids.le, self.ids.lt]
    }

    /// Sealed-multiplication laws used by linear arithmetic replay.
    pub fn within(&self) -> &Within {
        &self.within
    }

    /// Append the checked, axiom-free block and return its read-only IDs.
    pub fn install(env: &mut Env) -> k1::Result<Self> {
        Self::append(Kernel::Checking(env), None)
    }

    fn append(kernel: Kernel<'_>, decls: Option<&mut Vec<Decl>>) -> k1::Result<Self> {
        let mut dst = Installer { kernel, block: Vec::new(), decls };
        let (ids, unique, within) = NatArithIds::build(&mut dst)?;
        debug_assert_eq!(dst.block.len(), BLOCK_LEN);
        let block_base = ids.add;
        Ok(Self { ids, unique, within, block_base, block: dst.block.into() })
    }

    /// Also return every installed definition in insertion order, including
    /// private auxiliaries and opaque bodies. Replay at the same prefix length
    /// with [Env::add] to reuse the handle. Both installers append incrementally.
    pub fn install_with_decls(draft: &mut Draft) -> k1::Result<(Self, Vec<Decl>)> {
        let base = u32::try_from(draft.len()).map_err(|_| k1::Error::Overflow)?;
        let (_, tpl_decls) = Self::base_template();
        let mut memo = HashMap::default();
        let mut decls = Vec::with_capacity(BLOCK_LEN);
        for (i, d) in tpl_decls.iter().enumerate() {
            let shifted = shift_decl(d, base, &mut memo)?;
            let id = base.checked_add(i as u32).ok_or(k1::Error::Overflow)?;
            draft.assume(id, shifted.clone())?;
            decls.push(shifted);
        }
        Ok((Self::at_base(base)?, decls))
    }

    /// Relocate the canonical `#nat/0` declarations to start at `base` without
    /// populating a [`Draft`].
    pub fn decls_at(base: u32) -> k1::Result<(Self, Vec<Decl>)> {
        let (_, tpl_decls) = Self::base_template();
        let mut memo = HashMap::default();
        let mut decls = Vec::with_capacity(BLOCK_LEN);
        for d in tpl_decls {
            decls.push(shift_decl(d, base, &mut memo)?);
        }
        Ok((Self::at_base(base)?, decls))
    }

    /// Verify that the installed block is intact in a checked [`Env`].
    pub fn verify(&self, env: &Env) -> k1::Result<()> {
        self.verify_with(|id| env.decl(id))
    }

    /// Verify that the installed block is intact in a [`Draft`].
    pub fn verify_draft(&self, draft: &Draft) -> k1::Result<()> {
        self.verify_with(|id| draft.decl(id))
    }

    // Addition is the first definition. Compare the entire block, including
    // dependencies. K1 erases opaque bodies but distinguishes them from axioms.
    pub fn verify_with<E: std::ops::Deref<Target = Entry>>(
        &self,
        decl: impl Fn(u32) -> k1::Result<E>,
    ) -> k1::Result<()> {
        let delta = self.add.checked_sub(self.block_base).ok_or(k1::Error::Mismatch)?;
        let mut memo = HashMap::default();
        for (offset, expected) in self.block.iter().enumerate() {
            let offset = u32::try_from(offset).map_err(|_| k1::Error::Overflow)?;
            let id = self.add.checked_add(offset).ok_or(k1::Error::Overflow)?;
            let entry = decl(id)?;
            let expected_ty = shift_consts(&expected.ty, delta, &mut memo)?;
            let matches_body = match (&entry.kind, &expected.body) {
                (k1::Kind::Def(actual), Some(body)) => {
                    *actual == shift_consts(body, delta, &mut memo)?
                }
                (k1::Kind::Opaque, None) => true,
                _ => false,
            };
            if !matches_body || entry.univ_params != 0 || entry.ty != expected_ty {
                return Err(k1::Error::Mismatch);
            }
        }
        Ok(())
    }
}

impl NatArithIds {
    fn build(env: &mut Installer<'_>) -> k1::Result<(Self, u32, Within)> {
        let two = [n(), n()];
        let three = [n(), n(), n()];
        let add = def(env, &two, n(), rec(n(), v(0), s(v(0)), v(1)), true)?;
        let a = |x, y| c(add).apps([x, y]);
        let mul = def(env, &two, n(), rec(n(), z(), a(v(2), v(0)), v(1)), true)?;
        let m = |x, y| c(mul).apps([x, y]);
        let sym = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            eq(v(1), v(2)),
            subst(v(2), eq(v(0), v(3)), refl(v(2)), v(0))?,
            false,
        )?;
        let rev = |x, y, p| c(sym).apps([x, y, p]);
        let trans = def(
            env,
            &[n(), n(), n(), eq(v(2), v(1)), eq(v(2), v(1))],
            eq(v(4), v(2)),
            subst(v(3), eq(v(5), v(0)), v(1), v(0))?,
            false,
        )?;
        let chain = |x, y, t, p, q| c(trans).apps([x, y, t, p, q]);
        let succ_cong = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            eq(s(v(2)), s(v(1))),
            subst(v(2), eq(s(v(3)), s(v(0))), refl(s(v(2))), v(0))?,
            false,
        )?;
        let sc = |x, y, p| c(succ_cong).apps([x, y, p]);
        let mut congr = |id| {
            let op = |x, y| c(id).apps([x, y]);
            let p = subst(
                v(5),
                eq(op(v(6), v(5)), op(v(0), v(5))),
                refl(op(v(5), v(4))),
                v(1),
            )?;
            def(
                env,
                &[n(), n(), n(), n(), eq(v(3), v(1)), eq(v(3), v(1))],
                eq(op(v(5), v(4)), op(v(3), v(2))),
                subst(v(4), eq(op(v(6), v(5)), op(v(4), v(0))), p, v(0))?,
                false,
            )
        };
        let add_cong = congr(add)?;
        let mul_cong = congr(mul)?;
        let right = |x: Expr, y, t, p| c(add_cong).apps([x.clone(), y, x.clone(), t, refl(x), p]);
        let add_zero = induction(
            env,
            0,
            eq(a(v(0), z()), v(0)),
            refl(z()),
            sc(a(v(1), z()), v(1), v(0)),
        )?;
        // y x -> x + S y = S (x+y)
        let add_succ = induction(
            env,
            1,
            eq(a(v(0), s(v(1))), s(a(v(0), v(1)))),
            refl(s(v(0))),
            sc(a(v(1), s(v(2))), s(a(v(1), v(2))), v(0)),
        )?;
        // y z x -> (x+y)+z = x+(y+z)
        let assoc = induction(
            env,
            2,
            eq(a(a(v(0), v(2)), v(1)), a(v(0), a(v(2), v(1)))),
            refl(a(v(1), v(0))),
            sc(a(a(v(1), v(3)), v(2)), a(v(1), a(v(3), v(2))), v(0)),
        )?;
        // y x -> x+y = y+x
        let comm = induction(
            env,
            1,
            eq(a(v(0), v(1)), a(v(1), v(0))),
            rev(a(v(0), z()), v(0), c(add_zero).app(v(0))),
            chain(
                s(a(v(1), v(2))),
                s(a(v(2), v(1))),
                a(v(2), s(v(1))),
                sc(a(v(1), v(2)), a(v(2), v(1)), v(0)),
                rev(
                    a(v(2), s(v(1))),
                    s(a(v(2), v(1))),
                    c(add_succ).apps([v(1), v(2)]),
                ),
            ),
        )?;
        let (x, y, t) = (v(2), v(1), v(0));
        let swap = def(
            env,
            &three,
            eq(
                a(x.clone(), a(y.clone(), t.clone())),
                a(v(1), a(v(2), v(0))),
            ),
            chain(
                a(v(2), a(v(1), v(0))),
                a(a(v(2), v(1)), v(0)),
                a(v(1), a(v(2), v(0))),
                rev(
                    a(a(v(2), v(1)), v(0)),
                    a(v(2), a(v(1), v(0))),
                    c(assoc).apps([v(1), v(0), v(2)]),
                ),
                chain(
                    a(a(v(2), v(1)), v(0)),
                    a(a(v(1), v(2)), v(0)),
                    a(v(1), a(v(2), v(0))),
                    c(add_cong).apps([
                        a(v(2), v(1)),
                        v(0),
                        a(v(1), v(2)),
                        v(0),
                        c(comm).apps([v(1), v(2)]),
                        refl(v(0)),
                    ]),
                    c(assoc).apps([x, t, y]),
                ),
            ),
            false,
        )?;
        let mz = induction(env, 0, eq(m(v(0), z()), z()), refl(z()), v(0))?;
        // x * S y = x + x*y
        let ms = induction(
            env,
            1,
            eq(m(v(0), s(v(1))), a(v(0), m(v(0), v(1)))),
            refl(z()),
            sc(
                a(v(2), m(v(1), s(v(2)))),
                a(v(1), a(v(2), m(v(1), v(2)))),
                chain(
                    a(v(2), m(v(1), s(v(2)))),
                    a(v(2), a(v(1), m(v(1), v(2)))),
                    a(v(1), a(v(2), m(v(1), v(2)))),
                    right(v(2), m(v(1), s(v(2))), a(v(1), m(v(1), v(2))), v(0)),
                    c(swap).apps([v(2), v(1), m(v(1), v(2))]),
                ),
            ),
        )?;
        let mul_comm = induction(
            env,
            1,
            eq(m(v(0), v(1)), m(v(1), v(0))),
            rev(m(v(0), z()), z(), c(mz).app(v(0))),
            chain(
                m(s(v(1)), v(2)),
                a(v(2), m(v(2), v(1))),
                m(v(2), s(v(1))),
                right(v(2), m(v(1), v(2)), m(v(2), v(1)), v(0)),
                rev(
                    m(v(2), s(v(1))),
                    a(v(2), m(v(2), v(1))),
                    c(ms).apps([v(1), v(2)]),
                ),
            ),
        )?;
        // Le 0 b = Unit, Le (S a) 0 = Empty, Le (S a) (S b) = Le a b.
        let le = def(
            env,
            &two,
            universe(),
            rec(
                pi(n(), universe()),
                lam(n(), Unit(LevelExpr::zero()).expr()),
                lam(n(), rec(universe(), bot(), v(3).app(v(1)), v(0))),
                v(1),
            )
            .app(v(0)),
            true,
        )?;
        let l = |x, y| c(le).apps([x, y]);

        let nonneg = def(env, &[n()], l(z(), v(0)), triv(), false)?;
        let lr = induction(env, 0, l(v(0), v(0)), triv(), v(0))?;
        let of_eq = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            l(v(2), v(1)),
            subst(v(2), l(v(3), v(0)), c(lr).app(v(2)), v(0))?,
            false,
        )?;
        // x y u w (x=u) (y=w) (u<=w) -> x<=y
        let left = subst(v(4), l(v(0), v(4)), v(0), rev(v(6), v(4), v(2)))?;
        let cast = def(
            env,
            &[
                n(),
                n(),
                n(),
                n(),
                eq(v(3), v(1)),
                eq(v(3), v(1)),
                l(v(3), v(2)),
            ],
            l(v(6), v(5)),
            subst(v(3), l(v(7), v(0)), left, rev(v(5), v(3), v(1)))?,
            false,
        )?;
        let absurd = induction(env, 0, pi(l(s(v(0)), v(0)), bot()), lam(bot(), v(0)), v(0))?;
        // Simultaneous induction: handle (0,b), (S a,0), then reuse IH a b.
        let diagonal = |env: &mut Installer<'_>,
                        property: &dyn Fn(Expr, Expr) -> Expr,
                        zero: Expr,
                        boundary: Expr,
                        step: Expr| {
            let motive = pi(n(), property(v(1), v(0)));
            let next = lam(n(), rec(property(s(v(3)), v(0)), boundary, step, v(0)));
            induction(env, 0, motive, zero, next)
        };
        let up = |e: &Expr, i| {
            k1::Fuel::new(100)
                .shift(e, i, 0)
                .expect("fixed law template")
        };
        let explode = |ty| ElimEmpty(lam(bot(), ty), v(0)).expr();
        // Unit and Empty are definitionally proof irrelevant. The successor
        // case reduces to the preceding diagonal, even for open proofs.
        let unique = diagonal(
            env,
            &|x, y| {
                let t = l(x, y);
                pi(t.clone(), pi(up(&t, 1), Id(up(&t, 2), v(1), v(0)).expr()))
            },
            {
                let u = Unit(LevelExpr::zero()).expr();
                lam(n(), lam(u.clone(), lam(u.clone(), Refl(u, v(1)).expr())))
            },
            lam(bot(), lam(bot(), Refl(bot(), v(1)).expr())),
            v(3).app(v(1)),
        )?;
        let weaken = diagonal(
            env,
            &|x, y| pi(l(x.clone(), y.clone()), l(up(&x, 1), s(up(&y, 1)))),
            lam(n(), lam(l(z(), v(0)), triv())),
            lam(bot(), explode(l(v(4), z()))),
            v(3).app(v(1)),
        )?;
        let total = diagonal(
            env,
            &|x, y| {
                pi(
                    pi(l(s(x.clone()), y.clone()), bot()),
                    l(up(&y, 1), up(&x, 1)),
                )
            },
            lam(
                n(),
                rec(
                    pi(pi(l(s(z()), v(0)), bot()), l(v(1), z())),
                    lam(pi(bot(), bot()), triv()),
                    lam(
                        pi(l(z(), v(1)), bot()),
                        ElimEmpty(lam(bot(), l(s(v(3)), z())), v(0).app(triv())).expr(),
                    ),
                    v(0),
                ),
            ),
            lam(pi(bot(), bot()), triv()),
            v(3).app(v(1)),
        )?;
        let antisymm = diagonal(
            env,
            &|x, y| {
                pi(
                    l(x.clone(), y.clone()),
                    pi(l(up(&y, 1), up(&x, 1)), eq(up(&x, 2), up(&y, 2))),
                )
            },
            lam(
                n(),
                rec(
                    pi(l(z(), v(0)), pi(l(v(1), z()), eq(z(), v(2)))),
                    lam(l(z(), z()), lam(l(z(), z()), refl(z()))),
                    lam(l(z(), s(v(1))), lam(bot(), explode(eq(z(), s(v(4)))))),
                    v(0),
                ),
            ),
            lam(
                bot(),
                lam(
                    l(z(), s(v(3))),
                    ElimEmpty(lam(bot(), eq(s(v(5)), z())), v(1)).expr(),
                ),
            ),
            lam(
                l(v(4), v(1)),
                lam(l(v(2), v(5)), sc(v(6), v(3), v(5).apps([v(3), v(1), v(0)]))),
            ),
        )?;
        // Fixed c,d,h:c<=d. Induct on a, then split b.
        let pad = induction(
            env,
            2,
            pi(l(v(2), v(1)), l(v(3), a(v(1), v(2)))),
            lam(l(v(1), v(0)), v(0)),
            lam(
                l(v(3), v(2)),
                c(weaken).apps([v(4), a(v(2), v(3)), v(1).app(v(0))]),
            ),
        )?;
        let prop = |x, y| pi(l(x, y), pi(l(v(4), v(3)), l(a(v(3), v(5)), a(v(2), v(4)))));
        // telescope c d a b
        let sum = induction(
            env,
            2,
            pi(n(), prop(v(1), v(0))),
            lam(n(), lam(l(z(), v(0)), c(pad).apps([v(3), v(2), v(1)]))),
            lam(
                n(),
                rec(
                    pi(
                        l(s(v(3)), v(0)),
                        pi(l(v(6), v(5)), l(a(s(v(5)), v(7)), a(v(2), v(6)))),
                    ),
                    lam(
                        bot(),
                        lam(
                            l(v(5), v(4)),
                            ElimEmpty(lam(bot(), l(a(s(v(5)), v(7)), v(6))), v(1)).expr(),
                        ),
                    ),
                    v(3).app(v(1)),
                    v(0),
                ),
            ),
        )?;
        // Induct once for arbitrary multipliers. Replay instantiates these
        // laws with NatLit arguments, including the certificate weights.
        let scale = induction(
            env, 2,
            pi(l(v(2), v(1)), l(m(v(1), v(3)), m(v(1), v(2)))),
            lam(l(v(1), v(0)), triv()),
            lam(l(v(3), v(2)), c(sum).apps([
                m(v(2), v(4)), m(v(2), v(3)), v(4), v(3), v(0), v(1).app(v(0)),
            ])),
        )?;
        let distrib = induction(
            env, 2,
            eq(m(a(v(0), v(2)), v(1)), a(m(v(0), v(1)), m(v(2), v(1)))),
            refl(m(v(1), v(0))),
            chain(
                a(v(2), m(a(v(1), v(3)), v(2))),
                a(v(2), a(m(v(1), v(2)), m(v(3), v(2)))),
                a(a(v(2), m(v(1), v(2))), m(v(3), v(2))),
                right(v(2), m(a(v(1), v(3)), v(2)), a(m(v(1), v(2)), m(v(3), v(2))), v(0)),
                rev(a(a(v(2), m(v(1), v(2))), m(v(3), v(2))),
                    a(v(2), a(m(v(1), v(2)), m(v(3), v(2)))),
                    c(assoc).apps([m(v(1), v(2)), m(v(3), v(2)), v(2)])),
            ),
        )?;
        let spread = def(
            env, &three,
            eq(m(v(2), a(v(1), v(0))), a(m(v(2), v(1)), m(v(2), v(0)))),
            chain(
                m(v(2), a(v(1), v(0))), m(a(v(1), v(0)), v(2)),
                a(m(v(2), v(1)), m(v(2), v(0))),
                c(mul_comm).apps([a(v(1), v(0)), v(2)]),
                chain(
                    m(a(v(1), v(0)), v(2)), a(m(v(1), v(2)), m(v(0), v(2))),
                    a(m(v(2), v(1)), m(v(2), v(0))),
                    c(distrib).apps([v(0), v(2), v(1)]),
                    c(add_cong).apps([m(v(1), v(2)), m(v(0), v(2)), m(v(2), v(1)), m(v(2), v(0)),
                        c(mul_comm).apps([v(2), v(1)]), c(mul_comm).apps([v(2), v(0)])]),
                ),
            ), false,
        )?;
        let product = induction(
            env, 2,
            eq(m(m(v(0), v(2)), v(1)), m(v(0), m(v(2), v(1)))),
            refl(z()),
            chain(
                m(a(v(3), m(v(1), v(3))), v(2)),
                a(m(v(3), v(2)), m(m(v(1), v(3)), v(2))),
                a(m(v(3), v(2)), m(v(1), m(v(3), v(2)))),
                c(distrib).apps([m(v(1), v(3)), v(2), v(3)]),
                right(m(v(3), v(2)), m(m(v(1), v(3)), v(2)), m(v(1), m(v(3), v(2))), v(0)),
            ),
        )?;
        let raw_mul = def(env, &[], env.kernel.decl(mul)?.ty.clone(), c(mul), true)?;
        let eval = def(env, &two, eq(m(v(1), v(0)), c(raw_mul).apps([v(1), v(0)])),
            refl(m(v(1), v(0))), false)?;
        let one = def(env, &[n()], eq(m(s(z()), v(0)), v(0)), c(add_zero).app(v(0)), false)?;
        let mult = Sealed::new(env, mul)?;
        let order = Sealed::new(env, le)?;
        let scale = mult.lift(env, scale)?;
        let lt = def(env, &two, universe(), c(order.op).apps([s(v(1)), v(0)]), true)?;
        for (law, id) in [
            (Aux::EvalMul, mult.lift(env, eval)?),
            (Aux::MulOne, mult.lift(env, one)?),
            (Aux::MulZero, mult.lift(env, mz)?),
            (Aux::Distrib, mult.lift(env, distrib)?),
            (Aux::Spread, mult.lift(env, spread)?),
            (Aux::Product, mult.lift(env, product)?),
            (Aux::Scale, order.lift(env, scale)?),
            (Aux::Pad, order.lift(env, pad)?),
        ] {
            if lt.checked_add(law as u32) != Some(id) {
                return Err(k1::Error::Mismatch);
            }
        }
        let ids = Self {
            mul,
            le: order.op,
            add,
            lt,
            sym,
            trans,
            add_cong,
            succ_cong,
            assoc,
            swap,
            add_succ,
            add_zero,
            mul_cong,
            mul_comm,
            nonneg: order.lift(env, nonneg)?,
            of_eq: order.lift(env, of_eq)?,
            sum: order.lift(env, sum)?,
            cast: order.lift(env, cast)?,
            weaken: order.lift(env, weaken)?,
            absurd: order.lift(env, absurd)?,
            total: order.lift(env, total)?,
            antisymm: order.lift(env, antisymm)?,
        };
        let sealed = Self {
            mul: mult.op,
            mul_cong: mult.lift(env, mul_cong)?,
            mul_comm: mult.lift(env, mul_comm)?,
            ..ids.clone()
        };
        // The path the other way, as a function on both products.
        let ty = pi(n(), pi(n(), n()));
        let back = J(lam(ty.clone(), lam(Id(ty.clone(), c(mul), v(0)).expr(), Id(ty.clone(), v(1), c(mul)).expr())),
            Refl(ty.clone(), c(mul)).expr(), mult.path.clone()).expr();
        let back = def(env, &[], Id(ty, c(mult.op), c(mul)).expr(), back, false)?;
        Ok((ids, order.lift(env, unique)?, Within { ids: sealed, path: c(back) }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn install_is_axiom_free_and_replays() {
        let mut draft = Draft::default();
        let (laws, decls) = NatPrelude::install_with_decls(&mut draft).unwrap();
        assert_eq!(decls.len(), BLOCK_LEN);
        assert_eq!(draft.len(), BLOCK_LEN);
        laws.verify_draft(&draft).unwrap();

        let bytes = k1::wire::encode(&decls).unwrap();
        let env = k1::wire::replay(&bytes, Default::default()).unwrap();
        assert_eq!(env.len(), BLOCK_LEN);
        laws.verify(&env).unwrap();
        for i in 0..BLOCK_LEN as u32 {
            assert!(!matches!(env.decl(i).unwrap().kind, k1::Kind::Axiom));
        }
    }

    #[test]
    fn verify_rejects_axiom_substitution() {
        let mut draft = Draft::default();
        let (laws, mut decls) = NatPrelude::install_with_decls(&mut draft).unwrap();
        let ty = draft.decl(laws.absurd).unwrap().ty.clone();
        decls[laws.absurd as usize] = Decl::Axiom { univ_params: 0, ty };
        let mut foreign = Env::default();
        for d in &decls {
            foreign.add(d, 5_000_000).unwrap();
        }
        assert_eq!(laws.verify(&foreign), Err(k1::Error::Mismatch));
        assert_eq!(laws.verify_draft(&foreign.to_draft()), Err(k1::Error::Mismatch));
    }

    #[test]
    fn relocated_install_matches_checked_install() {
        let mut env = Env::default();
        let mut draft = Draft::default();
        let dummy = Decl::Axiom { univ_params: 0, ty: Nat.expr() };
        for i in 0..17u32 {
            env.add(&dummy, 1000).unwrap();
            draft.assume(i, dummy.clone()).unwrap();
        }
        let checked_laws = NatPrelude::install(&mut env).unwrap();
        let (cached_laws, decls) = NatPrelude::install_with_decls(&mut draft).unwrap();
        assert_eq!(checked_laws.ops(), cached_laws.ops());
        assert_eq!(checked_laws.le_unique(), cached_laws.le_unique());
        assert_eq!(decls.len(), BLOCK_LEN);
        cached_laws.verify(&env).unwrap();
        cached_laws.verify_draft(&draft).unwrap();

        let mut draft2 = Draft::default();
        for i in 0..17u32 {
            draft2.assume(i, dummy.clone()).unwrap();
        }
        let assumed_laws = NatPrelude::assume_into_draft(&mut draft2, 17).unwrap();
        assumed_laws.verify_draft(&draft2).unwrap();
        NatPrelude::at_base(17).unwrap().verify(&env).unwrap();
    }
}
