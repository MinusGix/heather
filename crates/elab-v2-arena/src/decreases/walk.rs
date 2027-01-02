//! Replace the recursive calls in a step, one place at a time, and prove that
//! the result is equal. A call can sit in an arm and use what the arm knows,
//! so the walk follows eliminators into their arms.
use super::*;

/// A callback in scope, by context level, and the proof that `f(ys, less)`
/// equals the function being defined at `ys`.
#[derive(Clone)]
struct Call {
    f: usize,
    same: usize,
}

/// An eliminator applied to its value, and that to further arguments.
struct Elim {
    /// `Nat` has its own form.
    rec: Option<Rec>,
    motive: KE,
    minors: Vec<KE>,
    /// The indices, then the value.
    at: Vec<KE>,
    args: Vec<KE>,
}

/// A recursor. A type that is defined together with others has a motive for
/// each of them. A `match` gives `Unit` for the others, which stays that way.
struct Rec {
    id: u32,
    levels: Vec<KL>,
    params: Vec<KE>,
    /// The motives in order, with nothing where the one of this type is.
    motives: Vec<Option<KE>>,
    /// Which motive each arm is for.
    owners: Vec<usize>,
}

/// The motive of another type `i` is `Const(OTHER - i)` in the types of arms.
const OTHER: u32 = u32::MAX / 2;

impl Rec {
    fn own(&self) -> usize { self.motives.iter().position(Option::is_none).unwrap() }

    fn level(&self) -> Result<&KL> { Ok(self.levels.last().ok_or("recursor universes")?) }

    /// `|x| Unit` for another type, at this universe.
    fn unit(t: &KE, level: &KL) -> Result<KE> {
        Ok(match &**t {
            Lam(a, b) => Lam(a.clone(), Self::unit(b, level)?).expr(),
            Unit(_) => Unit(level.clone()).expr(),
            _ => return Err("recursive call inside a mutual match".into()),
        })
    }

    /// Put the motives of the other types where only their places were.
    fn filled(&self, t: &KE, level: &KL, by: usize) -> Result<KE> {
        fn go(t: &KE, with: &[Option<KE>], depth: usize) -> k::Result<KE> {
            if let Const(id, _) = **t && let Some(i) = OTHER.checked_sub(id) && let Some(Some(motive)) = with.get(i as usize) {
                return k::Fuel::new(GAS).shift(motive, depth, 0)
            }
            Ok(t.map(&mut (), |_, x, d| go(x, with, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
        }
        if self.motives.len() == 1 { return Ok(t.clone()) }
        let with = self.motives.iter().map(|m| m.as_ref().map(|m| Self::unit(m, level)).transpose()).collect::<Result<Vec<_>>>()?;
        Ok(go(t, &with, by)?)
    }
}

impl Elim {
    fn params(&self) -> &[KE] { self.rec.as_ref().map_or(&[], |r| &r.params) }

    /// `t` has a type of the arms in it, `by` variables further in.
    fn filled(&self, t: &KE, level: Option<&KL>, by: usize) -> Result<KE> {
        match &self.rec { Some(rec) => rec.filled(t, level.unwrap_or(rec.level()?), by), None => Ok(t.clone()) }
    }

    fn build(&self, env: &dyn heather_k1_tactics::KernelEnv, motive: KE, level: Option<&KL>, minors: Vec<KE>, at: Vec<KE>, by: usize) -> Result<KE> {
        let Some(rec) = &self.rec else {
            let [base, step] = <[KE; 2]>::try_from(minors).map_err(|_| "Nat arms")?;
            return Ok(ElimNat(motive, base, step, at[0].clone()).expr());
        };
        let level = level.unwrap_or(rec.level()?);
        let mut ls = rec.levels.clone();
        *ls.last_mut().ok_or("recursor universes")? = level.clone();
        let params = rec.params.iter().map(|p| kshift(p, by)).collect::<Result<Vec<_>>>()?;
        let whole = Const(rec.id, ls.clone()).expr().apps(params.iter().cloned());
        if rec.motives.len() == 1 { return Ok(whole.app(motive).apps(minors).apps(at)) }
        let motives = rec.motives.iter().map(|m| match m {
            Some(m) => kshift(&Rec::unit(m, level)?, by),
            None => Ok(motive.clone()),
        }).collect::<Result<Vec<_>>>()?;
        let mut fuel = k::Fuel::new(GAS);
        let mut ty = fuel.levels(&env.decl(rec.id)?.ty, &ls)?;
        for x in params.iter().chain(&motives) {
            let Pi(_, b) = &*ty else { return Err("recursor motives".into()) };
            let next = fuel.sub(b, x)?;
            ty = next;
        }
        let (mut minors, mut all) = (minors.into_iter(), vec![]);
        for &owner in &rec.owners {
            let Pi(a, b) = &*ty else { return Err("recursor arms".into()) };
            all.push(if owner == rec.own() { minors.next().ok_or("recursor arms")? } else {
                let (mut doms, mut end) = (vec![], a);
                while let Pi(x, rest) = &**end { doms.push(x.clone()); end = rest; }
                kbind(&doms, Triv(level.clone()).expr(), true)
            });
            let next = fuel.sub(b, &Zero.expr())?;
            ty = next;
        }
        Ok(whole.apps(motives).apps(all).apps(at))
    }
}

/// The arguments of an eliminator as binders. A callback becomes a new one,
/// together with its own proof.
struct Tele {
    doms: Vec<KE>,
    /// Where the binder for each argument is, and whether it is a callback.
    values: Vec<(usize, bool)>,
    ty: KE,
    calls: Vec<Call>,
}

struct Arm {
    fields: Vec<KE>,
    tele: Tele,
    right: KE,
    proof: KE,
}

/// A proof that calls decrease, over the variables that it uses.
struct Shared {
    ty: KE,
    proof: KE,
}

/// Shared proof `i` is `Const(SHARED - i)` until their number is known.
const SHARED: u32 = u32::MAX - 1;

/// What a proof is applied to where its call stands.
enum Given {
    Level(usize),
    /// The result of another call, which a fact is about. The proof takes any
    /// number for it, so that the fact can change with the call.
    Value(KE),
}

enum Unit {
    Call(KE, usize),
    Elim(KE),
}

pub(super) struct Walk<'a> {
    pub env: &'a dyn heather_k1_tactics::KernelEnv,
    pub order: &'a Order,
    pub universes: u16,
    /// The number of arguments, before the proof that they are smaller.
    pub n: usize,
    /// The result type, under the parameters.
    pub ret: &'a KE,
    pub function: KE,
    pub fuel: k::Fuel,
}

fn vars(n: usize, offset: usize) -> impl Iterator<Item = KE> {
    (offset..offset + n).rev().map(kv)
}

pub(super) fn head_beta(t: &KE) -> Result<KE> {
    let mut fuel = k::Fuel::new(GAS);
    let (mut head, mut args) = (t.clone(), vec![]);
    loop {
        fuel.tick()?;
        match &*head {
            App(f, x) => { args.push(x.clone()); head = f.clone() }
            Lam(_, b) if !args.is_empty() => head = fuel.sub(b, &args.pop().unwrap())?,
            _ => return Ok(head.apps(args.into_iter().rev())),
        }
    }
}

/// Direct subterms and the binders crossed. Inspecting a node through
/// `Node::map` would also copy its children, numbers and universe arguments.
fn children(t: &KE) -> impl Iterator<Item = (&KE, usize)> {
    match &**t {
        Var(_) | Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero | NatLit(_) | NatBig(_) =>
            [None; 4],
        Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => [Some((a, 0)), None, None, None],
        Lam(a, b) | Pi(a, b) | Sigma(a, b) => [Some((a, 0)), Some((b, 1)), None, None],
        App(a, b) | Refl(a, b) | SRefl(a, b) | MkSquash(a, b) | ElimEmpty(a, b) | ElimSEmpty(a, b) =>
            [Some((a, 0)), Some((b, 0)), None, None],
        Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) =>
            [Some((a, 0)), Some((b, 0)), Some((c, 0)), None],
        ElimNat(a, b, c, d) => [Some((a, 0)), Some((b, 0)), Some((c, 0)), Some((d, 0))],
    }.into_iter().flatten()
}

/// Mark all referenced positions in this telescope, outermost first.
/// A shared subterm can occur under different numbers of binders.
fn mark_used(t: &KE, used: &mut [bool]) {
    if used.is_empty() || t.loose_bvars() == 0 { return }
    let mut todo = vec![(t, 0usize)];
    let mut seen = k::hash::HashSet::default();
    while let Some((x, d)) = todo.pop() {
        if x.loose_bvars() <= d as u64 { continue }
        if let Var(i) = **x {
            let index = i as usize - d;
            if index < used.len() { used[used.len() - 1 - index] = true; }
        } else if seen.insert((std::ptr::from_ref(&**x), d)) {
            todo.extend(children(x).map(|(y, by)| (y, d + by)));
        }
    }
}

/// Whether a variable in this range occurs.
fn within(t: &KE, low: usize, high: usize) -> bool {
    if low == high || t.loose_bvars() <= low as u64 { return false }
    if let Var(i) = **t { return (low..high).contains(&(i as usize)) }
    children(t).any(|(x, d)| within(x, low + d, high + d))
}

fn uses(t: &KE, i: usize) -> bool { within(t, i, i + 1) }

#[test]
fn shared_arguments_are_counted_at_each_depth() {
    // The same subterm refers to two different parameters across a
    // lambda. Include a distant parameter and an index outside the scope.
    let arg = App(kv(1), kv(64)).expr();
    let nested = Lam(Nat.expr(), arg.clone()).expr();
    let term = arg.apps([nested, kv(75)]);
    let mut used = [false; 66];
    mark_used(&term, &mut used);
    for (i, &marked) in used.iter().rev().enumerate() {
        assert_eq!(marked, matches!(i, 0 | 1 | 63 | 64));
        assert_eq!(marked, uses(&term, i));
    }
}

/// Turn every occurrence of `unit` into a new innermost variable.
fn abstract_all(t: &KE, unit: &KE) -> Result<KE> {
    // `units` has the unit under each number of binders.
    fn go(t: &KE, depth: usize, units: &mut Vec<KE>, fuel: &mut k::Fuel) -> k::Result<KE> {
        if t.loose_bvars() <= depth as u64 && units[0].loose_bvars() != 0 { return Ok(t.clone()) }
        fuel.tick()?;
        while units.len() <= depth { units.push(fuel.shift(units.last().unwrap(), 1, 0)?) }
        if *t == units[depth] { return Ok(Var(depth as u32).expr()) }
        Ok(t.map(fuel, |f, x, d| go(x, depth + d as usize, units, f), |_, l| Ok(l.clone()))?.expr())
    }
    Ok(go(&kshift(t, 1)?, 0, &mut vec![kshift(unit, 1)?], &mut k::Fuel::new(GAS))?)
}

impl Walk<'_> {
    fn at(ctx: &[KE], level: usize) -> KE { kv(ctx.len() - 1 - level) }

    fn calls_in(t: &KE, len: usize, calls: &[Call]) -> bool {
        calls.iter().any(|c| uses(t, len - 1 - c.f))
    }
    fn callback(t: &KE, len: usize, calls: &[Call]) -> bool {
        matches!(**t, Var(i) if calls.iter().any(|c| len - 1 - c.f == i as usize))
    }

    fn pi(&self, ctx: &[KE], t: &KE) -> Result<(KE, KE)> {
        let mut t = head_beta(t)?;
        if !matches!(*t, Pi(..)) { t = self.env.whnf_in(self.universes, ctx, &t, GAS)? }
        let Pi(a, b) = &*t else { return Err("expected an eliminator's arguments".into()) };
        Ok((a.clone(), b.clone()))
    }

    /// Bind a callback of this type and the proof that it is the function.
    fn bind_callback(&self, ctx: &mut Vec<KE>, ty: &KE) -> Result<Call> {
        let f = ctx.len();
        let mut out = kshift(ty, 1)?;
        let mut doms = vec![];
        for _ in 0..=self.n {
            let Pi(a, b) = &*head_beta(&out)? else { return Err("expected a callback".into()) };
            doms.push(a.clone());
            out = b.clone();
        }
        let left = kv(self.n + 1).apps(vars(self.n + 1, 0));
        let same = Id(out, left, self.function.apps(vars(self.n, 1))).expr();
        ctx.extend([ty.clone(), kbind(&doms, same, false)]);
        Ok(Call { f, same: f + 1 })
    }

    /// Move the proofs that calls decrease out of the body. The walk copies
    /// the body, and these proofs can be much larger than the rest of it.
    /// Return the types of the proofs, the proofs, and the body under a
    /// binder for each of them.
    fn share(&mut self, scope: &[KE], body: &KE) -> Result<(Vec<KE>, Vec<KE>, KE)> {
        fn bind(t: &KE, n: usize, depth: usize) -> k::Result<KE> {
            if let Const(id, _) = **t && let Some(i) = SHARED.checked_sub(id) && (i as usize) < n {
                return Ok(kv(depth + n - 1 - i as usize));
            }
            Ok(t.map(&mut (), |_, x, d| bind(x, n, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
        }
        let mut found = vec![];
        let body = self.share_in(&mut scope.to_vec(), body, &mut found)?;
        let body = bind(&body, found.len(), scope.len())?;
        let (types, proofs) = found.into_iter().map(|p| (p.ty, p.proof)).unzip();
        Ok((types, proofs, body))
    }
    fn share_in(&mut self, ctx: &mut Vec<KE>, t: &KE, found: &mut Vec<Shared>) -> Result<KE> {
        self.fuel.tick()?;
        if t.loose_bvars() == 0 { return Ok(t.clone()) }
        let (head, args) = t.spine();
        if let Var(i) = **head && args.len() == self.n + 1 && self.is_callback(&ctx[ctx.len() - 1 - i as usize]) {
            let mut ty = kshift(&ctx[ctx.len() - 1 - i as usize], i as usize + 1)?;
            for a in &args[..self.n] {
                let Pi(_, b) = &*ty else { return Err("expected a callback".into()) };
                let next = self.fuel.sub(b, a)?;
                ty = next;
            }
            let Pi(ty, _) = &*ty else { return Err("expected a callback".into()) };
            let (shared, given) = self.closed(ctx, ty, &args[self.n])?;
            let i = found.iter().position(|p| p.ty == shared.ty && p.proof == shared.proof).unwrap_or_else(|| {
                found.push(shared);
                found.len() - 1
            });
            let mut out = head.clone();
            for a in &args[..self.n] { out = out.app(self.share_in(ctx, a, found)?) }
            let mut proof = kc(SHARED - i as u32);
            for g in given {
                proof = proof.app(match g {
                    Given::Level(l) => Self::at(ctx, l),
                    Given::Value(x) => self.share_in(ctx, &x, found)?,
                });
            }
            return Ok(out.app(proof));
        }
        if let Lam(a, b) | Pi(a, b) | Sigma(a, b) = &**t {
            let dom = self.share_in(ctx, a, found)?;
            ctx.push(a.clone());
            let r = self.share_in(ctx, b, found);
            ctx.pop();
            let b = r?;
            return Ok(match &**t { Lam(..) => Lam(dom, b), Pi(..) => Pi(dom, b), _ => Sigma(dom, b) }.expr());
        }
        let mut failed = None;
        let r = t.map(&mut (), |_, x, d| {
            debug_assert!(d == 0);
            self.share_in(ctx, x, found).map_err(|e| { failed = Some(e); k::Error::Mismatch })
        }, |_, l| Ok(l.clone()));
        match failed { Some(e) => Err(e), None => Ok(r?.expr()) }
    }
    /// Close a proof over the variables that it or a type needs.
    fn closed(&mut self, ctx: &[KE], ty: &KE, proof: &KE) -> Result<(Shared, Vec<Given>)> {
        let mut scope: Vec<_> = ctx.iter().enumerate().map(|(i, t)| (Given::Level(i), t.clone())).collect();
        let (mut ty, mut proof) = (ty.clone(), proof.clone());
        loop {
            let len = scope.len();
            let mut used = vec![false; len];
            mark_used(&ty, &mut used);
            mark_used(&proof, &mut used);
            for i in (0..len).rev() {
                if used[i] { mark_used(&scope[i].1, &mut used[..i]); }
            }
            let callbacks: Vec<_> = (0..len).filter(|&i| used[i] && self.is_callback(&scope[i].1)).collect();
            let mut call = None;
            if !callbacks.is_empty() {
                // First as the facts have it, which is how the body has it.
                for j in (0..len).filter(|&j| used[j]) {
                    if call.is_none() && let Some(c) = self.known_call(&scope[j].1, j, 0, &callbacks)? {
                        call = Some(kshift(&c, len - j)?);
                    }
                }
                if call.is_none() { call = self.known_call(&ty, len, 0, &callbacks)? }
                if call.is_none() { call = self.known_call(&proof, len, 0, &callbacks)? }
            }
            let Some(call) = call else {
                let narrow = |t: &KE, n: usize| -> Result<KE> {
                    let kept = used[..n].iter().filter(|u| **u).count();
                    let mut rank = 0;
                    let subst: Vec<_> = used[..n].iter().map(|&u| if u { rank += 1; kv(kept - rank) } else { Zero.expr() }).collect();
                    Ok(k::Fuel::new(GAS).replace(t, &subst, 0, 0)?)
                };
                let doms = (0..len).filter(|&i| used[i]).map(|i| narrow(&scope[i].1, i)).collect::<Result<Vec<_>>>()?;
                let shared = Shared {
                    ty: kbind(&doms, narrow(&ty, len)?, false), proof: kbind(&doms, narrow(&proof, len)?, true),
                };
                let given = scope.into_iter().zip(used).filter_map(|((g, _), u)| u.then_some(g)).collect();
                return Ok((shared, given));
            };
            let site: Vec<_> = scope.iter().map(|(g, _)| match g {
                Given::Level(i) => kv(ctx.len() - 1 - i),
                Given::Value(x) => x.clone(),
            }).collect();
            let value = self.fuel.replace(&call, &site, 0, 0)?;
            // The same call can be written in another way.
            let mut same = None;
            for (i, (g, _)) in scope.iter().enumerate() {
                if let Given::Value(x) = g && self.same_call(ctx, x, &value)? { same = Some(i); break }
            }
            if let Some(at) = same {
                let change = |t: &KE, len: usize| -> Result<KE> {
                    if within(&call, 0, scope.len() - len) { return Ok(t.clone()) }
                    let call = k::Fuel::new(GAS).replace(&call, &vec![Zero.expr(); scope.len() - len], 0, 0)?;
                    Ok(k::Fuel::new(GAS).sub(&abstract_all(t, &call)?, &kv(len - 1 - at))?)
                };
                let types = (at + 1..len).map(|j| change(&scope[j].1, j)).collect::<Result<Vec<_>>>()?;
                (ty, proof) = (change(&ty, len)?, change(&proof, len)?);
                for (s, t) in scope[at + 1..].iter_mut().zip(types) { s.1 = t }
                continue;
            }
            // Bind the result of this call right after what its type needs.
            let args = &call.spine().1[..self.n];
            let at = (0..len).rev().find(|&i| args.iter().any(|a| uses(a, len - 1 - i))).map_or(0, |i| i + 1);
            let lower = |t: &KE, by: usize| k::Fuel::new(GAS).replace(t, &vec![Zero.expr(); by], 0, 0);
            let args = args.iter().map(|a| lower(a, len - at)).collect::<k::Result<Vec<_>>>()?;
            let result = self.fuel.replace(self.ret, &args, 0, 0)?;
            let change = |t: &KE, j: usize| -> Result<KE> {
                let raise = |t: &KE| k::Fuel::new(GAS).shift(t, 1, j - at);
                let t = raise(t)?;
                if within(&call, 0, len - j) { return Ok(t) }
                let t = abstract_all(&t, &raise(&lower(&call, len - j)?)?)?;
                Ok(k::Fuel::new(GAS).sub(&t, &kv(j - at))?)
            };
            for (j, s) in scope.iter_mut().enumerate().skip(at) { s.1 = change(&s.1, j)? }
            (ty, proof) = (change(&ty, len)?, change(&proof, len)?);
            scope.insert(at, (Given::Value(value), result));
        }
    }
    fn same_call(&self, ctx: &[KE], a: &KE, b: &KE) -> Result<bool> {
        let ((f, xs), (g, ys)) = (a.spine(), b.spine());
        if f != g { return Ok(false) }
        for (x, y) in xs.iter().zip(&ys) {
            if x != y && !self.env.def_eq(self.universes, &kbind(ctx, x.clone(), true), &kbind(ctx, y.clone(), true), GAS)? {
                return Ok(false)
            }
        }
        Ok(true)
    }
    /// A call whose arguments mention no callback, outside of local binders.
    fn known_call(&mut self, t: &KE, len: usize, depth: usize, callbacks: &[usize]) -> Result<Option<KE>> {
        self.fuel.tick()?;
        let inside = |t: &KE| callbacks.iter().any(|&c| c < len && uses(t, len + depth - 1 - c));
        if !inside(t) { return Ok(None) }
        let (head, args) = t.spine();
        if args.len() == self.n + 1 && matches!(**head, Var(_)) && inside(head)
            && !within(t, 0, depth) && !args[..self.n].iter().any(&inside)
        {
            return Ok(Some(k::Fuel::new(GAS).replace(t, &vec![Zero.expr(); depth], 0, 0)?));
        }
        for (x, d) in children(t) {
            if let Some(c) = self.known_call(x, len, depth + d, callbacks)? { return Ok(Some(c)) }
        }
        Ok(None)
    }
    fn is_callback(&self, ty: &KE) -> bool {
        let mut ty = ty;
        for _ in 0..self.n {
            let Pi(_, b) = &**ty else { return false };
            ty = b;
        }
        matches!(&**ty, Pi(a, _) if self.order.is_less(a))
    }

    /// For any callback with a proof that it is the function, `body` equals
    /// a term without it. Give that term, under `doms`, and a closed proof.
    pub fn step(&mut self, doms: &[KE], callback: &KE, body: &KE) -> Result<(KE, KE)> {
        let mut scope = doms.to_vec();
        scope.push(callback.clone());
        let (mut ctx, proofs, body) = self.share(&scope, body)?;
        // Each type is closed, so it needs no shift under the ones before.
        let shared = ctx.len();
        ctx.extend(doms.iter().cloned());
        let call = self.bind_callback(&mut ctx, callback)?;
        let (body, ty) = (kshift(&body, 1)?, kshift(self.ret, 2)?);
        let (right, proof) = self.prove(&mut ctx, &body, &ty, &[call])?;
        ensure(!within(&right, 0, 2) && right.loose_bvars() <= (doms.len() + 2) as u64,
            "recursive call under unsupported binder")?;
        let right = self.fuel.replace(&right, &[Zero.expr(), Zero.expr()], 0, 0)?;
        debug_assert!(ctx.len() == shared + doms.len() + 2);
        Ok((right, kbind(&ctx, proof, true).apps(proofs)))
    }

    fn elim(&mut self, t: &KE) -> Result<Option<Elim>> {
        let (head, mut args) = t.spine();
        Ok(match &**head {
            ElimNat(m, b, s, x) => Some(Elim {
                rec: None, motive: m.clone(), minors: vec![b.clone(), s.clone()], at: vec![x.clone()], args,
            }),
            Const(id, ls) => {
                let k::Kind::Rec { params, prefix, indices, .. } = self.env.decl(*id)?.kind else { return Ok(None) };
                if args.len() <= prefix + indices { return Ok(None) }
                let rest = args.split_off(prefix + indices + 1);
                let at = args.split_off(prefix);
                let (own, owners) = self.owners(*id, params, prefix)?;
                let minors = args.split_off(prefix - owners.len());
                let mut motives: Vec<_> = args.split_off(params).into_iter().map(Some).collect();
                let motive = motives[own].take().ok_or("recursor motive")?;
                let minors = minors.into_iter().zip(&owners).filter(|x| *x.1 == own).map(|x| x.0).collect();
                Some(Elim { rec: Some(Rec { id: *id, levels: ls.clone(), params: args, motives, owners }), motive, minors, at, args: rest })
            }
            _ => None,
        })
    }

    /// Which motive a recursor is about, and which one each arm is for.
    fn owners(&self, id: u32, params: usize, prefix: usize) -> Result<(usize, Vec<usize>)> {
        let mut ty = &self.env.decl(id)?.ty;
        let mut next = || { let Pi(a, b) = &**ty else { return Err(Box::<Error>::from("recursor type")) }; ty = b; Ok(a) };
        // The variable at the end of a type, under `depth` more binders.
        let end = |t: &KE| {
            let (mut t, mut depth) = (t, 0);
            while let Pi(_, b) = &**t { t = b; depth += 1; }
            match &**t.spine().0 { Var(i) => Some(*i as usize - depth), _ => None }
        };
        for _ in 0..params { next()?; }
        let (mut motives, mut owners) = (0, vec![]);
        for i in params..prefix {
            match end(next()?) {
                None => motives += 1,
                // The motives come first, and `i` binders are around this type.
                Some(var) => owners.push(i - 1 - var - params),
            }
        }
        ensure(motives + owners.len() + params == prefix, "recursor type")?;
        let own = prefix - 1 - end(ty).ok_or("recursor type")? - params;
        Ok((own, owners))
    }

    /// What each arm has to give, under a variable for the motive.
    fn minor_types(&mut self, e: &Elim) -> Result<Vec<KE>> {
        let Some(rec) = &e.rec else {
            let step = Pi(kv(1).app(kv(0)), kv(2).app(Succ(kv(1)).expr())).expr();
            return Ok(vec![kv(0).app(Zero.expr()), Pi(Nat.expr(), step).expr()]);
        };
        let mut ty = self.fuel.levels(&self.env.decl(rec.id)?.ty, &rec.levels)?;
        for p in &rec.params {
            let Pi(_, b) = &*ty else { return Err("recursor parameters".into()) };
            ty = self.fuel.sub(b, p)?;
        }
        // This type's own motive is the variable that stays free.
        ty = kshift(&ty, 1)?;
        for (i, m) in rec.motives.iter().enumerate() {
            let Pi(_, b) = &*ty else { return Err("recursor motive".into()) };
            let motive = if m.is_none() { kv(0) } else { Const(OTHER - i as u32, vec![]).expr() };
            ty = self.fuel.sub(b, &motive)?;
        }
        let mut out = vec![];
        for &owner in &rec.owners {
            let Pi(a, b) = &*ty else { return Err("recursor arms".into()) };
            if owner == rec.own() { out.push(a.clone()); }
            let next = self.fuel.sub(b, &Zero.expr())?;
            ty = next;
        }
        Ok(out)
    }

    fn tele(&self, ctx: &mut Vec<KE>, mut ty: KE, args: &[KE], calls: &[Call]) -> Result<Tele> {
        let start = ctx.len();
        let (mut values, mut inner) = (vec![], calls.to_vec());
        for a in args {
            let (dom, rest) = self.pi(ctx, &ty)?;
            let level = ctx.len();
            let callback = Self::callback(a, start, calls);
            if callback {
                let c = self.bind_callback(ctx, &dom)?;
                inner.push(c);
            } else { ctx.push(dom) }
            values.push((level - start, callback));
            ty = kshift(&rest, ctx.len() - level - 1)?;
        }
        Ok(Tele { doms: ctx[start..].to_vec(), values, ty: head_beta(&ty)?, calls: inner })
    }

    /// The type of an eliminator with all its arguments.
    fn result_type(&self, ctx: &[KE], e: &Elim) -> Result<KE> {
        let mut ty = head_beta(&e.motive.apps(e.at.iter().cloned()))?;
        for a in &e.args {
            let (_, b) = self.pi(ctx, &ty)?;
            ty = k::Fuel::new(GAS).sub(&b, a)?;
        }
        head_beta(&ty)
    }

    /// A call or a smaller eliminator that can be replaced where it stands,
    /// because it uses no variable bound between here and there.
    fn unit(&mut self, t: &KE, len: usize, depth: usize, calls: &[Call], root: bool) -> Result<Option<Unit>> {
        if !Self::calls_in(t, len + depth, calls) { return Ok(None) }
        self.fuel.tick()?;
        let free = !within(t, 0, depth);
        let outside = |t: &KE| k::Fuel::new(GAS).replace(t, &vec![Zero.expr(); depth], 0, 0);
        let (head, args) = t.spine();
        if free && args.len() == self.n + 1
            && let Some(i) = calls.iter().position(|c| **head == Var((len + depth - 1 - c.f) as u32)) {
            return Ok(Some(Unit::Call(outside(t)?, i)));
        }
        if let Some(e) = self.elim(t)? {
            for x in e.params().iter().chain([&e.motive]).chain(&e.at).chain(&e.args) {
                if Self::callback(x, len + depth, calls) { continue }
                if let Some(u) = self.unit(x, len, depth, calls, false)? { return Ok(Some(u)) }
            }
            if root { return Ok(None) }
            if free { return Ok(Some(Unit::Elim(outside(t)?))) }
        }
        for (x, d) in children(t) {
            if let Some(u) = self.unit(x, len, depth + d, calls, false)? { return Ok(Some(u)) }
        }
        Ok(None)
    }

    fn prove(&mut self, ctx: &mut Vec<KE>, t: &KE, ty: &KE, calls: &[Call]) -> Result<(KE, KE)> {
        self.fuel.enter()?;
        let start = head_beta(t)?;
        let len = ctx.len();
        let mut now = start.clone();
        let mut proof = None;
        // Continue a proof of `start == left` with one of `left == right`,
        // where `left` is a part of what `start` has become.
        let link = |proof: Option<KE>, ty_part: &KE, left: &KE, hole: &KE, same: KE| -> Result<KE> {
            let before = proof.unwrap_or_else(|| Refl(ty.clone(), start.clone()).expr());
            let eq = Id(kshift(ty_part, 1)?, kshift(left, 1)?, kv(0)).expr();
            let goal = Id(kshift(ty, 2)?, kshift(&start, 2)?, kshift(hole, 1)?).expr();
            Ok(J(Lam(ty_part.clone(), Lam(eq, goal).expr()).expr(), before, same).expr())
        };
        while let Some(unit) = self.unit(&now, len, 0, calls, true)? {
            self.fuel.enter()?; // Each step nests one more J.
            let (left, part, right, same) = match unit {
                Unit::Call(t, i) => {
                    let args = t.spine().1;
                    let right = self.function.apps(args[..self.n].iter().cloned());
                    let part = self.fuel.replace(self.ret, &args[..self.n], 0, 0)?;
                    (t, part, right, Self::at(ctx, calls[i].same).apps(args))
                }
                Unit::Elim(t) => {
                    let e = self.elim(&t)?.unwrap();
                    let part = self.result_type(ctx, &e)?;
                    let (right, same) = self.arms(ctx, &e, calls)?;
                    (t, part, right, same)
                }
            };
            let hole = abstract_all(&now, &left)?;
            proof = Some(if proof.is_none() && hole == kv(0) { same } else { link(proof, &part, &left, &hole, same)? });
            now = self.fuel.sub(&hole, &right)?;
        }
        if Self::calls_in(&now, len, calls) {
            let e = self.elim(&now)?.ok_or("recursive call under unsupported binder")?;
            let (right, same) = self.arms(ctx, &e, calls)?;
            proof = Some(if proof.is_none() { same } else { link(proof, ty, &now, &kv(0), same)? });
            now = right;
        }
        ensure(!Self::calls_in(&now, len, calls), "recursive call under unsupported binder")?;
        self.fuel.leave();
        let proof = proof.unwrap_or_else(|| Refl(ty.clone(), now.clone()).expr());
        Ok((now, proof))
    }

    /// The value of an induction hypothesis: the fold on a smaller value. Its
    /// type is under a variable for the motive and `j` fields.
    fn hypothesis(&mut self, e: &Elim, ty: &KE, j: usize, fields: usize) -> Result<KE> {
        let (mut end, mut doms) = (ty, vec![]);
        while let Pi(a, b) = &**end {
            doms.push(self.fuel.replace(a, &[Zero.expr()], 0, j + doms.len())?);
            end = b;
        }
        let by = j + doms.len();
        let at = end.spine().1.iter().map(|a| self.fuel.replace(a, &[Zero.expr()], 0, by)).collect::<k::Result<_>>()?;
        let minors = e.minors.iter().map(|m| kshift(m, by)).collect::<Result<_>>()?;
        let fold = e.build(self.env, kshift(&e.motive, by)?, None, minors, at, by)?;
        kshift(&kbind(&doms, fold, true), fields - j)
    }

    /// Replace the calls in the arms. An argument that only served the
    /// proofs of the calls, such as what a condition said, goes with them.
    fn arms(&mut self, ctx: &mut Vec<KE>, e: &Elim, calls: &[Call]) -> Result<(KE, KE)> {
        let len = ctx.len();
        let fixed = e.params().iter().chain([&e.motive]).chain(&e.at)
            .chain(e.args.iter().filter(|a| !Self::callback(a, len, calls)));
        for x in fixed { ensure(!Self::calls_in(x, len, calls), "recursive call under unsupported binder")? }
        let mut arms = vec![];
        for (minor, mut ty) in e.minors.iter().zip(self.minor_types(e)?) {
            let mut fields = vec![];
            while let Pi(a, b) = &*ty {
                let j = fields.len();
                ctx.push(e.filled(&self.fuel.replace(a, std::slice::from_ref(&e.motive), 0, j)?, None, j)?);
                fields.push(a.clone());
                let next = b.clone();
                ty = next;
            }
            let q = fields.len();
            let body = head_beta(&kshift(minor, q)?.apps(vars(q, 0)))?;
            let at = ty.spine().1.iter().map(|a| self.fuel.replace(a, &[Zero.expr()], 0, q))
                .collect::<k::Result<Vec<_>>>()?;
            let family = kshift(&e.motive, q)?.apps(at);
            let args = e.args.iter().map(|a| kshift(a, q)).collect::<Result<Vec<_>>>()?;
            let tele = self.tele(ctx, family, &args, calls)?;
            let m = tele.doms.len();
            let body = kshift(&body, m)?.apps(tele.values.iter().map(|&(i, _)| kv(m - 1 - i)));
            let result = self.prove(ctx, &body, &tele.ty, &tele.calls);
            ctx.truncate(len);
            let (right, proof) = result?;
            // An inner match can hand an induction hypothesis on, unused.
            for (j, a) in fields.iter().enumerate() {
                ensure(!uses(a, j) || !uses(&right, m + q - 1 - j), "recursive call inside a structural recursion")?;
            }
            arms.push(Arm { fields, tele, right, proof });
        }

        // The result type for any value, and which arguments the new arms use.
        let (mut family, k) = (&e.motive, e.at.len());
        for _ in 0..k {
            let Lam(a, b) = &**family else { return Err("expected an eliminator's motive".into()) };
            ctx.push(a.clone());
            family = b;
        }
        let args = e.args.iter().map(|a| kshift(a, k)).collect::<Result<Vec<_>>>()?;
        let tele = self.tele(ctx, family.clone(), &args, calls);
        let at_doms = ctx[len..len + k].to_vec();
        ctx.truncate(len);
        let tele = tele?;
        let m = tele.doms.len();
        let mut needed = vec![false; m];
        mark_used(&tele.ty, &mut needed);
        for a in &arms { mark_used(&a.right, &mut needed); }
        let mut keep = vec![];
        for &(i, callback) in tele.values.iter().rev() {
            if !callback && needed[i] {
                keep.push(i);
                mark_used(&tele.doms[i], &mut needed[..i]);
            }
        }
        keep.reverse();
        // Leave out the other binders. `n` of them are in scope.
        let narrow = |t: &KE, n: usize| -> Result<KE> {
            let kept = keep.partition_point(|&i| i < n);
            if kept == n { return Ok(t.clone()) }
            let mut used = vec![false; n];
            mark_used(t, &mut used);
            let mut subst = vec![Zero.expr(); n];
            for (rank, &i) in keep[..kept].iter().enumerate() {
                subst[i] = kv(kept - rank - 1);
                used[i] = false;
            }
            ensure(!used.contains(&true), "recursive function used outside a call")?;
            Ok(k::Fuel::new(GAS).replace(t, &subst, kept, 0)?)
        };
        let kept_doms = |t: &Tele| keep.iter().map(|&i| narrow(&t.doms[i], i)).collect::<Result<Vec<_>>>();

        let result = kbind(&kept_doms(&tele)?, narrow(&tele.ty, m)?, false);
        let level = if e.rec.is_some() && keep.len() < m {
            let mut scope = ctx.clone();
            scope.extend(at_doms.iter().cloned());
            Some(sort_of(self.env, self.universes, &scope, &result)?)
        } else { None };
        let motive = kbind(&at_doms, result.clone(), true);
        let mut minors = vec![];
        for a in &arms {
            let fields = a.fields.iter().enumerate()
                .map(|(j, d)| e.filled(&self.fuel.replace(d, std::slice::from_ref(&motive), 0, j)?, level.as_ref(), j)).collect::<Result<Vec<_>>>()?;
            let body = kbind(&kept_doms(&a.tele)?, narrow(&a.right, m)?, true);
            minors.push(kbind(&fields, body, true));
        }

        // For any value and arguments, the old choice equals the new one.
        let at: Vec<_> = vars(k, m).collect();
        let equality = |old: KE, new: KE, ty: KE| {
            let old = old.apps(tele.values.iter().map(|&(i, _)| kv(m - 1 - i)));
            let new = new.apps(keep.iter().map(|&i| kv(m - 1 - i)));
            Id(ty, old, new).expr()
        };
        let recursive = |a: &Arm| a.fields.iter().enumerate().any(|(j, d)| uses(d, j));
        let family = if e.rec.is_some() && !arms.iter().any(recursive) {
            // Bind the two partially applied recursors *outside* the
            // motive's indices and arguments. Each carries all remaining
            // arms of a chain of matches. Shifting them here would make a
            // different copy of that suffix at every match.
            let old = e.build(self.env, e.motive.clone(), None, e.minors.clone(), vec![], 0)?;
            let new = e.build(self.env, motive.clone(), level.as_ref(), minors.clone(), vec![], 0)?;
            let old_ty = kbind(&at_doms, family.clone(), false);
            let new_ty = kbind(&at_doms, result, false);
            let n = k + m;
            let goal = equality(kv(n + 1).apps(at.clone()), kv(n).apps(at), self.fuel.shift(&tele.ty, 2, n)?);
            let doms = at_doms.iter().chain(&tele.doms).enumerate()
                .map(|(i, t)| self.fuel.shift(t, 2, i)).collect::<k::Result<Vec<_>>>()?;
            let goal = kbind(&doms[k..], goal, false);
            let body = kbind(&doms[..k], goal, true);
            kbind(&[old_ty, kshift(&new_ty, 1)?], body, true).apps([old, new])
        } else {
            let up = |ts: &[KE]| ts.iter().map(|t| kshift(t, k + m)).collect::<Result<Vec<_>>>();
            let old = e.build(self.env, kshift(&e.motive, k + m)?, None, up(&e.minors)?, at.clone(), k + m)?;
            let new = e.build(self.env, kshift(&motive, k + m)?, level.as_ref(), up(&minors)?, at, k + m)?;
            let goal = equality(old, new, tele.ty.clone());
            kbind(&at_doms, kbind(&tele.doms, goal, false), true)
        };
        let mut proofs = vec![];
        for a in &arms {
            let fields = a.fields.iter().enumerate()
                .map(|(j, d)| e.filled(&self.fuel.replace(d, std::slice::from_ref(&family), 0, j)?, None, j)).collect::<Result<Vec<_>>>()?;
            // The proof holds for any hypothesis, so also for what it computes.
            let mut body = kbind(&a.tele.doms, a.proof.clone(), true);
            if recursive(a) {
                let q = fields.len();
                let hyps = a.fields.iter().enumerate().map(|(j, d)| if uses(d, j) { self.hypothesis(e, d, j, q) }
                    else { Ok(kv(q - 1 - j)) }).collect::<Result<Vec<_>>>()?;
                body = self.fuel.replace(&body, &hyps, q, 0)?;
            }
            proofs.push(kbind(&fields, body, true));
        }

        let mut given = vec![];
        for (a, &(_, callback)) in e.args.iter().zip(&tele.values) {
            given.push(a.clone());
            if callback {
                let c = calls.iter().find(|c| *a == Self::at(ctx, c.f)).unwrap();
                given.push(Self::at(ctx, c.same));
            }
        }
        let right = e.build(self.env, motive, level.as_ref(), minors, e.at.clone(), 0)?
            .apps(keep.iter().map(|&i| given[i].clone()));
        let proof = e.build(self.env, family, None, proofs, e.at.clone(), 0)?.apps(given);
        Ok((right, proof))
    }
}
