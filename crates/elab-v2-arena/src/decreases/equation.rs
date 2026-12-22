//! The unfolding equation: the step gives equal results for callbacks that
//! agree, then independence of the accessibility
//! witness by induction on the left witness and cases on the right.
use super::{walk::Walk, *};

fn vars(n: usize, offset: usize) -> impl Iterator<Item = KE> {
    (offset..offset + n).rev().map(kv)
}

/// Stands for the lemma about the step while the proof is built.
const LEMMA: u32 = u32::MAX;

/// Bind the lemma around a closed proof.
fn name_lemma(t: &KE, depth: usize) -> k::Result<KE> {
    if matches!(**t, Const(LEMMA, _)) { return Ok(kv(depth)) }
    Ok(t.map(&mut (), |_, x, d| name_lemma(x, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
}

pub(super) struct Equation<'a> {
    pub env: &'a k::Env,
    pub universes: u16,
    pub sup: Support,
    pub lt: u32,
    /// The universe of a result, and of a result for any arguments.
    pub level: KL,
    pub whole: KL,
    pub doms: &'a [KE],
    pub ret: &'a KE,
    pub measure: &'a KE,
    pub rec: &'a KE,
    pub body: &'a KE,
    pub run: KE,
    pub step: KE,
    /// The function being defined.
    pub function: KE,
}

impl Equation<'_> {
    fn acc(&self, z: KE) -> KE {
        kacc(self.sup.acc, self.lt, z)
    }
    fn intro(&self, z: KE, inv: KE) -> KE {
        kc(self.sup.acc + 1).apps([Nat.expr(), kc(self.lt), z, inv])
    }
    fn inv(&self, z: KE) -> Result<KE> {
        Ok(Pi(Nat.expr(), Pi(kapp2(self.lt, kv(0), kshift(&z, 1)?), self.acc(kv(1))).expr()).expr())
    }
    fn induction(&self, level: KL, motive: KE, minor: KE) -> Result<KE> {
        // In [z,inv,y,p] the induction hypothesis is P y (inv y p).
        let ih = Pi(
            Nat.expr(),
            Pi(kapp2(self.lt, kv(0), kv(2)), motive.apps([kv(1), kv(2).apps([kv(1), kv(0)])])).expr(),
        )
        .expr();
        let step = kbind(&[Nat.expr(), self.inv(kv(0))?, ih], minor, true);
        Ok(Const(self.sup.rec, vec![level]).expr().apps([Nat.expr(), kc(self.lt), motive, step]))
    }
    // Non-recursive dependent cases on an Acc witness at a fixed index.
    fn cases(&self) -> Result<KE> {
        let pred = Pi(self.acc(kv(1)), Sort(self.level.clone()).expr()).expr();
        let branch = Pi(self.inv(kv(2))?, kv(1).app(self.intro(kv(3), kv(0)))).expr();
        let motive = kbind(
            &[Nat.expr(), self.acc(kv(0))],
            kbind(&[pred.clone(), branch.clone()], kv(1).app(kv(2)), false),
            true,
        );
        let intro = self.intro(kv(2), kv(1));
        let specialize = |t: &KE, cut| k::Fuel::new(GAS).replace(t, &[kv(2), intro.clone()], 3, cut);
        let minor = kbind(&[specialize(&pred, 0)?, specialize(&branch, 1)?], kv(0).app(kv(3)), true);
        self.induction(self.level.succ()?, motive, minor)
    }

    // In [x..., inv] construct the recursive callback, or the pointwise
    // comparison with the canonical callback if independence is supplied.
    fn callback(&self, independence: Option<&KE>) -> Result<KE> {
        let n = self.doms.len();
        let y = kshift(self.measure, 1)?;
        let child = kv(n + 1).apps([y.clone(), kv(0)]);
        let run = independence.unwrap_or(&self.run);
        let mut call = run.apps([y.clone(), child]).apps(vars(n, 1)).app(Refl(Nat.expr(), y.clone()).expr());
        if independence.is_some() {
            call = call.app(kc(self.sup.nat_lt_wf).app(y))
        }
        let lt = kapp2(self.lt, self.measure.clone(), kshift(self.measure, n + 1)?);
        Ok(kbind(self.doms, Lam(lt, call).expr(), true))
    }

    pub fn build(&self) -> Result<k::Decl> {
        let n = self.doms.len();
        let m = self.measure;
        let refl = Refl(Nat.expr(), m.clone()).expr();
        // The step on any callback that is the function gives `rhs`.
        let mut walk = Walk { env: self.env, lt: self.lt, universes: self.universes, n, ret: self.ret,
            function: self.function.clone(), fuel: k::Fuel::new(GAS) };
        let (rhs, lemma_proof) = walk.step(self.doms, self.rec, self.body)?;
        // Its type names the step, and is checked once for all its uses.
        let agrees = {
            let call = self.function.apps(vars(n, 1));
            let less = kapp2(self.lt, m.clone(), kshift(m, n + 1)?);
            let same = Id(kshift(self.ret, 1)?, kv(n + 1).apps(vars(n + 1, 0)), call).expr();
            kbind(self.doms, Pi(less, same).expr(), false)
        };
        let step = self.step.apps(vars(n, 2)).app(kv(1));
        let lemma = Pi(self.rec.clone(), Pi(agrees, Id(kshift(self.ret, 2)?, step, kshift(&rhs, 2)?).expr()).expr()).expr();
        let lemma = kbind(self.doms, lemma, false);
        let replaced = kc(LEMMA);
        let cases = self.cases()?;
        // P z a = forall x (h : m x = z) (b : Acc (m x)),
        //   run z a x h = run (m x) b x refl.
        let h = Id(Nat.expr(), m.clone(), kv(n + 1)).expr();
        let left = self.run.apps([kv(n + 3), kv(n + 2)]).apps(vars(n, 2)).app(kv(1));
        let right = self.run.apps([kshift(m, 2)?, kv(0)]).apps(vars(n, 2)).app(kshift(&refl, 2)?);
        let goal = Id(kshift(self.ret, 2)?, left, right).expr();
        let tail = Pi(self.acc(kshift(m, 1)?), goal.clone()).expr();
        let motive = kbind(&[Nat.expr(), self.acc(kv(0))], kbind(self.doms, Pi(h, tail).expr(), false), true);

        // [z,inv,ih,x...,h,b] -> specialize a to Intro z inv.
        let pred = Lam(
            self.acc(kshift(m, 1)?),
            k::Fuel::new(GAS).replace(&goal, &[kv(2), self.intro(kv(2), kv(1))], 3, n + 2)?,
        )
        .expr();
        // [z,inv,ih,x...,h,other,y...,p]. Transport p along h just
        // as in the computational minor, then use ih with other(y,p).
        let y = kshift(m, 1)?;
        let mx = kshift(m, n + 3)?;
        let transport = Lam(
            Nat.expr(),
            Lam(Id(Nat.expr(), kshift(&mx, 1)?, kv(0)).expr(), kapp2(self.lt, kshift(&y, 2)?, kv(1))).expr(),
        )
        .expr();
        let p = J(transport, kv(0), kv(n + 2)).expr();
        let child = kv(2 * n + 4).apps([y.clone(), p.clone()]);
        let other = kv(n + 1).apps([y.clone(), kv(0)]);
        let apply =
            |f: KE, a| f.apps([y.clone(), a]).apps(vars(n, 1)).app(Refl(Nat.expr(), y.clone()).expr());
        let wrap = |body| -> Result<KE> {
            let lt = kapp2(self.lt, m.clone(), kshift(m, n + 2)?);
            Ok(kbind(self.doms, Lam(lt, body).expr(), true))
        };
        // Both sides are the step on a callback that is the function. For the
        // right one, compare it with the left one, which `ih` covers.
        let l = wrap(apply(self.run.clone(), child))?;
        let r = wrap(apply(self.run.clone(), other.clone()))?;
        let ih = apply(kv(2 * n + 3), p.clone());
        let is_f = ih.app(kc(self.sup.nat_lt_wf).app(y.clone()));
        let (out, call) = (kshift(self.ret, 1)?, self.function.apps(vars(n, 1)));
        let from = apply(self.run.clone(), kv(2 * n + 4).apps([y.clone(), p.clone()]));
        let eq = Id(kshift(&out, 1)?, kshift(&from, 1)?, kv(0)).expr();
        let move_ = Lam(out.clone(), Lam(eq, Id(kshift(&out, 2)?, kv(1), kshift(&call, 2)?).expr()).expr()).expr();
        let other_is_f = J(move_, is_f.clone(), ih.app(other)).expr();
        let left = replaced.apps(vars(n, 2)).apps([l.clone(), wrap(is_f)?]);
        let right = replaced.apps(vars(n, 2)).apps([r.clone(), wrap(other_is_f)?]);
        let step = |f: KE| -> Result<KE> {
            Ok(self.step.apps(vars(n, 2)).app(f))
        };
        let (l, r, out) = (step(l)?, step(r)?, kshift(self.ret, 2)?);
        let same = |x: &KE, y: &KE| Id(out.clone(), x.clone(), y.clone()).expr();
        let eq = Id(kshift(&out, 1)?, kshift(&r, 1)?, kv(0)).expr();
        let goal = Pi(Id(kshift(&out, 2)?, kshift(&l, 2)?, kv(1)).expr(), kshift(&same(&l, &r), 3)?).expr();
        let joined = J(Lam(out.clone(), Lam(eq, goal).expr()).expr(), Lam(same(&l, &r), kv(0)).expr(), right).expr();
        let branch = Lam(self.inv(kshift(m, 1)?)?, joined.app(left)).expr();
        let compare = cases.apps([kshift(m, 2)?, kv(0), kshift(&pred, 1)?, kshift(&branch, 1)?]);
        let minor = kbind(
            self.doms,
            kbind(&[Id(Nat.expr(), m.clone(), kv(n + 2)).expr(), self.acc(kshift(m, 1)?)], compare, true),
            true,
        );
        let independence = self.induction(self.whole.clone(), motive, minor)?;

        // Cases on wf(m x) exposes one iota step. Compare each recursive
        // call to f(y) using independence at the strictly smaller index.
        let ty = Id(self.ret.clone(), self.function.apps(vars(n, 0)), rhs.clone()).expr();
        let run = self.run.apps([kshift(m, 1)?, kv(0)]).apps(vars(n, 1)).app(kshift(&refl, 1)?);
        let pred = Lam(self.acc(m.clone()), Id(kshift(self.ret, 1)?, run, kshift(&rhs, 1)?).expr()).expr();
        let branch = Lam(
            self.inv(m.clone())?,
            replaced.apps(vars(n, 1)).apps([self.callback(None)?, self.callback(Some(&independence))?]),
        )
        .expr();
        let proof = cases.apps([m.clone(), kc(self.sup.nat_lt_wf).app(m.clone()), pred, branch]);
        Ok(k::Decl::Def {
            univ_params: self.universes,
            ty: kbind(self.doms, ty, false),
            body: Lam(lemma, name_lemma(&kbind(self.doms, proof, true), 0)?).expr().app(lemma_proof),
            reducible: false,
        })
    }
}
