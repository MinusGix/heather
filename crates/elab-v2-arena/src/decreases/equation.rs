//! Pointwise congruence for the step, then independence of the accessibility
//! witness by induction on the left witness and cases on the right.
use super::*;

fn vars(n: usize, offset: usize) -> impl Iterator<Item = KE> {
    (offset..offset + n).rev().map(kv)
}

fn sub(body: &KE, arg: &KE) -> Result<KE> {
    Ok(k::Fuel::new(GAS).sub(body, arg)?)
}

fn pi(t: &KE) -> Result<(&KE, &KE)> {
    match &**t {
        Pi(a, b) => Ok((a, b)),
        _ => Err("expected generalized match telescope".into()),
    }
}

// In [r,s], quantify over y and the decrease evidence.
fn pointwise(rec: &KE, n: usize) -> Result<KE> {
    let lifted = kshift(rec, 2)?;
    let mut ty = &lifted;
    let mut ds = vec![];
    for _ in 0..=n {
        let (a, b) = pi(ty)?;
        ds.push(a.clone());
        ty = b;
    }
    let call = |i| kv(i).apps(vars(n + 1, 0));
    Ok(kbind(&ds, Id(ty.clone(), call(n + 2), call(n + 1)).expr(), false))
}

fn bind_pair(rec: &KE, n: usize, body: KE, lam: bool) -> Result<KE> {
    Ok(kbind(&[rec.clone(), kshift(rec, 1)?, pointwise(rec, n)?], body, lam))
}

fn uses(t: &KE, depth: u32) -> bool {
    if t.loose_bvars() <= u64::from(depth) {
        return false;
    }
    if let Var(i) = **t {
        return i == depth;
    }
    t.map(
        &mut (),
        |_, x, d| {
            if uses(x, depth + d) { Err(k::Error::Mismatch) } else { Ok(x.clone()) }
        },
        |_, l| Ok(l.clone()),
    )
    .is_err()
}

// Abstract one saturated occurrence. Under a binder its arguments must
// be independent of the binder (otherwise a branch proof is needed).
fn abstract_call(t: &KE, depth: u32, n: usize, found: &mut Option<Vec<KE>>) -> k::Result<KE> {
    if t.loose_bvars() <= u64::from(depth) {
        return Ok(t.clone());
    }
    let (head, args) = t.spine();
    if **head == Var(depth + 2)
        && args.len() == n + 1
        && found.is_none()
        && args.iter().all(|x| (0..depth).all(|i| !uses(x, i)))
    {
        let drop = vec![Zero.expr(); depth as usize];
        let mut fuel = k::Fuel::new(GAS);
        *found = Some(args.iter().map(|a| fuel.replace(a, &drop, 0, 0)).collect::<k::Result<_>>()?);
        return Ok(Var(depth + 1).expr());
    }
    if let Var(i) = **t {
        return Ok(Var(i + 2).expr());
    }
    Ok(t.map(found, |f, x, d| abstract_call(x, depth + d, n, f), |_, l| Ok(l.clone()))?.expr())
}

// [r,s,p]. Transport the entire surrounding expression once per call.
// No equality between functions or between decrease proofs is required.
fn leaf(body: KE, ret: KE, n: usize, result: &KE) -> Result<KE> {
    let mut current = k::Fuel::new(GAS).replace(&body, &[kv(2)], 3, 0)?;
    let mut proof = Refl(ret.clone(), current.clone()).expr();
    let start = current.clone();
    let mut fuel = k::Fuel::new(GAS);
    loop {
        if !uses(&current, 2) {
            return Ok(proof);
        }
        let mut found = None;
        let hole = abstract_call(&current, 0, n, &mut found)?;
        let args = found.ok_or("recursive call under unsupported binder")?;
        fuel.enter()?; // Each transport nests one more J.
        let ty = fuel.replace(result, &args[..n], 0, 0)?;
        let left = kv(2).apps(args.clone());
        let right = kv(1).apps(args.clone());
        let motive = Lam(
            ty.clone(),
            Lam(
                Id(kshift(&ty, 1)?, kshift(&left, 1)?, kv(0)).expr(),
                Id(kshift(&ret, 2)?, kshift(&start, 2)?, hole.clone()).expr(),
            )
            .expr(),
        )
        .expr();
        proof = J(motive, proof, kv(0).apps(args)).expr();
        current = fuel.replace(&hole, &[right, Zero.expr()], 0, 0)?;
    }
}

// A generalized Nat match has the form (elim m b s x) prefix... r.
// Rebuild its motive over the prefix and two related callbacks. In the
// successor arm substitute the original fold for its (computational) IH.
fn congr(body: &KE, rec: &KE, ret: &KE, n: usize, result: &KE) -> Result<KE> {
    let (head, args) = body.spine();
    if let ElimNat(..) = &**head
        && args.last() == Some(&kv(0))
        && !uses(head, 0)
    {
        let fold = sub(head, &Zero.expr())?;
        let ElimNat(m, b, s, x) = &*fold else { unreachable!() };
        let Lam(_, family) = &**m else { return Err("expected Nat motive".into()) };
        let prefix = args.len() - 1;
        let mut ty = family;
        let mut ds = vec![];
        for _ in 0..prefix {
            let (a, b) = pi(ty)?;
            ds.push(a.clone());
            ty = b;
        }
        let (r, out) = pi(ty)?;
        let generic = ElimNat(kshift(m, 1)?, kshift(b, 1)?, kshift(s, 1)?, kv(0)).expr();
        let f = kshift(&generic, prefix + 3)?.apps(vars(prefix, 3));
        let goal = Id(k::Fuel::new(GAS).replace(out, &[kv(2)], 3, 0)?, f.app(kv(2)), f.app(kv(1))).expr();
        let motive = Lam(Nat.expr(), kbind(&ds, bind_pair(r, n, goal, false)?, false)).expr();
        let arm = |mut term: KE, mut ty: KE| -> Result<KE> {
            let mut ds = vec![];
            for _ in 0..prefix {
                let Lam(a, b) = &*term else { return Err("expected generalized branch".into()) };
                ds.push(a.clone());
                term = b.clone();
                ty = pi(&ty)?.1.clone();
            }
            let (a, cod) = pi(&ty)?;
            let expanded = kshift(&term, 1)?.app(kv(0));
            let b = if let Lam(_, b) = &*term { b } else { &expanded };
            let out = sub(cod, &Zero.expr())?;
            Ok(kbind(&ds, congr(b, a, &out, n, result)?, true))
        };
        let base = arm(b.clone(), sub(family, &Zero.expr())?)?;
        let Lam(_, step) = &**s else { return Err("expected Nat step".into()) };
        let Lam(_, inner) = &**step else { return Err("expected Nat IH".into()) };
        let step_ty = k::Fuel::new(GAS).replace(family, &[Succ(kv(0)).expr()], 1, 0)?;
        let branch = arm(sub(inner, &generic)?, step_ty)?;
        let step = Lam(Nat.expr(), Lam(kshift(&motive, 1)?.app(kv(0)), kshift(&branch, 1)?).expr()).expr();
        let mut proof = ElimNat(motive, base, step, x.clone()).expr();
        for a in &args[..prefix] {
            proof = proof.app(sub(a, &Zero.expr())?)
        }
        return Ok(proof);
    }
    bind_pair(rec, n, leaf(body.clone(), kshift(ret, 3)?, n, result)?, true)
}

pub(super) struct Equation<'a> {
    pub sup: Support,
    pub lt: u32,
    pub level: KL,
    pub doms: &'a [KE],
    pub ret: &'a KE,
    pub measure: &'a KE,
    pub rec: &'a KE,
    pub body: &'a KE,
    pub run: KE,
    pub step: u32,
    pub function: u32,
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
        let congr = kbind(self.doms, congr(self.body, self.rec, self.ret, n, self.ret)?, true);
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
        let l = wrap(apply(self.run.clone(), child))?;
        let r = wrap(apply(self.run.clone(), other.clone()))?;
        let pw = wrap(apply(kv(2 * n + 3), p).app(other))?;
        let branch = Lam(self.inv(kshift(m, 1)?)?, congr.apps(vars(n, 2)).apps([l, r, pw])).expr();
        let compare = cases.apps([kshift(m, 2)?, kv(0), kshift(&pred, 1)?, kshift(&branch, 1)?]);
        let minor = kbind(
            self.doms,
            kbind(&[Id(Nat.expr(), m.clone(), kv(n + 2)).expr(), self.acc(kshift(m, 1)?)], compare, true),
            true,
        );
        let independence = self.induction(self.level.clone(), motive, minor)?;

        // Cases on wf(m x) exposes one iota step. Compare each recursive
        // call to f(y) using independence at the strictly smaller index.
        let canonical = kbind(
            self.doms,
            Lam(kapp2(self.lt, m.clone(), kshift(m, n)?), kc(self.function).apps(vars(n, 1))).expr(),
            true,
        );
        let rhs = kc(self.step).apps(vars(n, 0)).app(canonical.clone());
        let ty = Id(self.ret.clone(), kc(self.function).apps(vars(n, 0)), rhs.clone()).expr();
        let run = self.run.apps([kshift(m, 1)?, kv(0)]).apps(vars(n, 1)).app(kshift(&refl, 1)?);
        let pred = Lam(self.acc(m.clone()), Id(kshift(self.ret, 1)?, run, kshift(&rhs, 1)?).expr()).expr();
        let branch = Lam(
            self.inv(m.clone())?,
            congr.apps(vars(n, 1)).apps([
                self.callback(None)?,
                kshift(&canonical, 1)?,
                self.callback(Some(&independence))?,
            ]),
        )
        .expr();
        let proof = cases.apps([m.clone(), kc(self.sup.nat_lt_wf).app(m.clone()), pred, branch]);
        Ok(k::Decl::Def {
            univ_params: 0,
            ty: kbind(self.doms, ty, false),
            body: kbind(self.doms, proof, true),
            reducible: false,
        })
    }
}
