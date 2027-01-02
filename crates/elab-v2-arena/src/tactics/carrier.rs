//! Preserve nominal goals until their producer has seen the carrier.
use super::*;
use heather_k1_nat::NatPrelude;
use heather_k1_omega::{cutsat::Cut, int::{Constraint, IntOrder, Linear}};
use heather_k1_tactics::RatIds;

impl Elab<'_, '_> {
    pub(super) fn rat_goal(&self, goal: &E) -> bool {
        constant(goal).is_some_and(|id| Some(id) == self.module.known("Rat::Same"))
    }

    pub(super) fn explicit_rat(&self, expected: Local) -> bool {
        let (crate::solve::Node::Global(same, _), args) = self.a.head_args(expected) else { return false };
        if Some(same) != self.module.known("Rat::Same") || args.len() != 2 { return false }
        self.module.known("Rat::mk").is_some_and(|mk|
            args.iter().all(|&x| matches!(self.a.head_args(x).0, crate::solve::Node::Global(id, _) if id == mk)))
    }

    pub(super) fn rat_ids(&self) -> Result<RatIds> {
        let id = |name| self.module.known(name).ok_or_else(|| err(format!("missing Rat operation {name}")));
        Ok(RatIds { same: id("Rat::Same")?, mk_rat: id("Rat::mk")?, int: id("Int")?,
            of_nat: id("OfNat")?, neg_succ: id("NegSucc")?, neg_of_nat: id("Int::neg_of_nat")? })
    }

    pub(super) fn carrier_proof(&mut self, name: &str, expected: Local, args: &[Node<Arg>], d: usize)
        -> Result<Option<Local>> {
        let goal = self.kernel_term(expected)?;
        if name == "cutsat" {
            let mut cuts = vec![];
            for arg in args {
                let (ty, _) = self.ty(arg.kind.value, d)?;
                cuts.push(Cut::Derive(self.kernel_term(ty)?));
            }
            return self.omega(&goal, &cuts).map(Some);
        }
        if !args.is_empty() && name != "le_unique" { return Ok(None) }
        if matches!(name, "le_unique" | "omega") && let Some(laws) = &self.state().omega {
            if let Id(ty, p, q) = &*goal && constant(ty) == Some(laws.le)
                && let [a, b] = ty.spine().1.as_slice() && args.is_empty() {
                let proof = Const(laws.le_unique(), vec![]).expr()
                    .apps([a.clone(), b.clone(), p.clone(), q.clone()]);
                return self.a.proof(self.module, &proof, &mut Default::default(), d).map(Some);
            }
            if name == "le_unique" { return Err(err("expected equality of two <= proofs")) }
        }
        if let Id(carrier, x, y) = &*goal
            && constant(carrier).is_some_and(|id| Some(id) == self.module.known("Int"))
            && let (App(f, a), App(g, b)) = (&**x, &**y)
            && f == g && constant(f).is_some_and(|id|
                ["OfNat", "NegSucc"].iter().any(|n| Some(id) == self.module.known(n))) {
            let inner = Id(Nat.expr(), a.clone(), b.clone()).expr();
            let target = self.a.proof(self.module, &inner, &mut Default::default(), d)?;
            let path = self.tactic_local(name, target, args, d)?;
            let path_k = self.kernel_term(path)?;
            let proof = heather_k1_tactics::cong(Nat.expr(), carrier.clone(), f.clone(),
                a.clone(), b.clone(), path_k)?;
            return self.a.proof(self.module, &proof, &mut Default::default(), d).map(Some);
        }
        if self.rat_goal(&goal) {
            // Keep the cross-multiplication path for two explicit
            // fractions, including modules with no symbolic Rat laws.
            let explicit = self.module.known("Rat::mk").is_some_and(|mk|
                goal.spine().1.iter().all(|x| constant(x) == Some(mk)));
            if explicit && !matches!(name, "ring" | "abel") {
                return self.tactic_local("ring", expected, args, d).map(Some);
            }
        }
        if let Some(le) = self.module.known("Int::Le") && constant(&goal) == Some(le)
            && let Some(int) = self.module.known("Int") {
            let ctx = self.domains()?;
            let state = self.state();
            let laws = state.omega.as_ref().ok_or("missing Int arithmetic")?;
            // The imported library can use either cross sums or constructor cases.
            if let Some(proof) = signed(self.module, laws, int, le, &ctx, &goal)? {
                return self.a.proof(self.module, &proof, &mut Default::default(), d).map(Some);
            }
            let decl = heather_k1_omega::prove_i_le(laws, self.module, int, le, &ctx, &goal, GAS)
                .map_err(|e| err(format!("Int order: {e:?}")))?;
            // Case splits can precede the hypothesis lambdas.
            let k::Decl::Def { body, .. } = decl else { return Err(err("expected Int proof")) };
            let proof = body.apps((0..ctx.len()).rev().map(var));
            return self.a.proof(self.module, &proof, &mut Default::default(), d).map(Some);
        }
        Ok(None)
    }
}

// IntOrder installs its own nominal block. Generate in an isolated prefix,
// relocate both blocks, then require conversion to the actual imported Int::Le.
fn signed(env: &dyn heather_k1_tactics::KernelEnv, laws: &NatPrelude, int: u32, le: u32, ctx: &[E], goal: &E)
    -> Result<Option<E>> {
    let vars = ctx.iter().take_while(|t| matches!(&***t, Const(i, _) if *i == int)).count();
    let relation = |t: &E, extra: usize| {
        let atom = |x: &E| match &**x {
            Var(i) => Some(Linear::Var(i.checked_sub(extra as u32)?)),
            App(f, n) => {
                let NatLit(n) = **n else { return None };
                match constant(f)?.checked_sub(int)? {
                    1 => Some(Linear::OfNat(n)),
                    2 => Some(Linear::NegSucc(n)),
                    _ => None,
                }
            }
            _ => None,
        };
        let (_, args) = t.spine();
        let [a, b] = args.as_slice() else { return None };
        if constant(t)? != le { return None }
        Some(Constraint::Le(atom(a)?, atom(b)?))
    };
    let Some(hyps) = ctx[vars..].iter().enumerate().map(|(i,t)| relation(t, i))
        .collect::<Option<Vec<_>>>() else { return Ok(None) };
    let Some(target) = relation(goal, hyps.len()) else { return Ok(None) };
    let mut scratch = k::Draft::default();
    let (nat, _) = NatPrelude::install_with_decls(&mut scratch)?;
    let first = scratch.len() as u32;
    let (order, _) = IntOrder::install(&mut scratch, &nat)
        .map_err(|e| err(format!("Int order: {e:?}")))?;
    let Ok(k::Decl::Def { body, .. }) = order.int_omega(&scratch, vars as u32, &hyps, &target, GAS)
        else { return Ok(None) };
    fn relocate(t: &E, first: u32, int: u32, nat: u32, fuel: &mut k::Fuel) -> k::Result<E> {
        fuel.tick()?;
        if let Const(i, levels) = &**t {
            let id = if *i >= first { int + (*i - first) } else { nat + *i };
            return Ok(Const(id, levels.clone()).expr())
        }
        Ok(t.map(fuel, |f, x, _| relocate(x, first, int, nat, f), |_, l| Ok(l.clone()))?.expr())
    }
    let body = relocate(&body, first, int, laws.add, &mut k::Fuel::new(GAS))?;
    let body = bind(ctx, body.apps((0..ctx.len()).rev().map(var)), true);
    let decl = k::Decl::Def { univ_params: 0, reducible: false, ty: bind(ctx, goal.clone(), false), body };
    Ok(checked_omega(env, ctx, decl).ok())
}
