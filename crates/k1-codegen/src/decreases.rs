//! Specialize checked first-order Nat unfolding equations. Only the computation
//! in the equation is compiled. The ordinary audit still visits both the
//! original Acc program and the opaque equation's proof (via erase_decls).
use super::*;

pub(super) struct Step {
    id: u32,
    arity: usize,
    measure: usize,
    body: Expr,
}

fn variables(n: usize, offset: usize) -> impl Iterator<Item = Expr> {
    (offset..offset + n).rev().map(|i| Var(i as u32).expr())
}

// Adjacency is only a lookup convention: `f`, `f#agrees`, then `f_eq`. Require a checked opaque equation
// f(xs) = body, where the body calls f. The calls that it can compile take a
// smaller argument each time, so the equation says what f is.
pub(super) fn equation(env: &Env, id: u32, body: &Expr) -> Option<(u32, Step)> {
    let mut wrapper = body;
    let mut n = 0;
    while let Lam(domain, inner) = &**wrapper {
        if **domain != Nat { return None }
        n += 1;
        wrapper = inner;
    }
    let (head, w) = wrapper.spine();
    let Const(rec, _) = **head else { return None };
    if n == 0 || w.len() != n + 7
        || !matches!(env.decl(rec).ok()?.kind, Kind::Rec { params: 2, indices: 1, prefix: 4, .. })
        || !w[6..6+n].iter().cloned().eq(variables(n, 0))
    {
        return None;
    }
    let Var(index) = *w[4] else { return None };
    let measure = n.checked_sub(index as usize + 1)?;
    let eq = id.checked_add(2)?;
    let entry = env.decl(eq).ok()?;
    if !matches!(entry.kind, Kind::Opaque) || entry.univ_params != 0 {
        return None;
    }
    let mut ty = &entry.ty;
    for _ in 0..n {
        let Pi(a, inner) = &**ty else { return None };
        if **a != Nat { return None }
        ty = inner;
    }
    let Id(b, lhs, rhs) = &**ty else { return None };
    let f = Const(id, vec![]).expr();
    if **b != Nat || *lhs != f.apps(variables(n, 0)) {
        return None;
    }
    if *rhs.spine().0 == f { return None }
    Some((eq, Step { id, arity: n, measure, body: rhs.clone() }))
}

#[derive(Clone, Copy)]
enum Binding {
    Data(usize),
    Unused,
}

fn binding(ctx: &[Binding], x: &Expr) -> Option<Binding> {
    let Var(i) = **x else { return None };
    ctx.iter().rev().nth(i as usize).copied()
}

// Matches can pass IHs from enclosing pattern matches through each branch.
// Track those aliases, rejecting any computational use of an IH or an
// unsaturated call.
impl Step {
    fn lower(
        &self,
        e: &Expr,
        ctx: &[Binding],
        depth: usize,
        smaller: &heather_k1::hash::HashSet<usize>,
        args: &[Binding],
        fuel: &mut Fuel,
    ) -> Result<Term> {
        use Binding::*;
        let unsupported = Error::Unsupported("decreases step");
        fuel.tick()?;
        let mut term = e;
        let mut locals = ctx.to_vec();
        let mut rest = args;
        while let Lam(_, body) = &**term {
            let Some((arg, tail)) = rest.split_first() else { return Err(unsupported) };
            locals.push(*arg);
            rest = tail;
            term = body;
        }
        let ctx = &locals;
        let (head, inputs) = term.spine();
        if let ElimNat(_, base, step, x) = &**head {
            let mut passed = inputs
                .iter()
                .map(|a| binding(ctx, a))
                .collect::<Option<Vec<_>>>()
                .ok_or(Error::Unsupported("decreases match arguments"))?;
            passed.extend(rest);
            let test_is_root_or_smaller = matches!(binding(ctx, x), Some(Data(i)) if i == self.measure || smaller.contains(&i));
            let test = self.lower(x, ctx, depth, smaller, &[], fuel)?;
            let zero = self.lower(base, ctx, depth, smaller, &passed, fuel)?;
            let mut next = vec![Data(depth), Unused];
            next.extend(passed);
            let mut next_smaller = smaller.clone();
            if test_is_root_or_smaller {
                next_smaller.insert(depth);
            }
            let succ = self.lower(step, ctx, depth + 1, &next_smaller, &next, fuel)?;
            return Ok(Box::new(Ir::NatCase { test, zero, succ }));
        }
        if !rest.is_empty() {
            return Err(unsupported);
        }
        Ok(Box::new(match &**term {
            Zero => Ir::Nat(0),
            NatLit(n) => Ir::Nat(*n),
            NatBig(_) => return Err(Error::Unsupported("number of 2^64 or more")),
            Succ(x) => Ir::Succ(self.lower(x, ctx, depth, smaller, &[], fuel)?),
            Var(_) if let Some(Data(i)) = binding(ctx, term) => Ir::Local(depth - 1 - i),
            App(..) if matches!(**head, Const(id, _) if id == self.id) && inputs.len() == self.arity => {
                // Only the measured argument must be a strict subterm. Evaluate
                // every argument in the old context.
                let Some(Data(i)) = binding(ctx, &inputs[self.measure]) else { return Err(unsupported) };
                if !smaller.contains(&i) {
                    return Err(unsupported);
                }
                let values = inputs.iter()
                    .map(|x| self.lower(x, ctx, depth, smaller, &[], fuel).map(|t| *t))
                    .collect::<Result<_>>()?;
                Ir::Recur(self.id, values)
            }
            _ => return Err(unsupported),
        }))
    }

    pub(super) fn compile(&self, fuel: &mut Fuel) -> Result<Term> {
        let ctx: Vec<_> = (0..self.arity).map(Binding::Data).collect();
        let mut term = self.lower(&self.body, &ctx, self.arity, &Default::default(), &[], fuel)?;
        // The global itself supplies the outermost lambda.
        for _ in 1..self.arity {
            term = Box::new(Ir::Lam(term));
        }
        Ok(term)
    }
}

#[test]
fn adjacent_reflexivity_is_not_an_unfolding_equation() {
    use heather_elab_v2_arena::Module;
    use heather_syntax_v2::parse_file;
    let mut module = Module::default();
    let mut batch = vec![];
    module.extend_with(&parse_file("
        fn walk(n: Nat, a: Nat) -> Nat decreases n {
            match n { Zero => a, Succ(k) => walk(k, Succ(a)) }
        }
    "), |d| batch.push(d)).unwrap();
    let id = module.lookup("walk").unwrap();
    let mut decls = module.reference_batch(0, &batch).unwrap();
    // Keep the real Acc wrapper and replace only the adjacent theorem
    // with a kernel-valid proof of walk(n,a) = walk(n,a).
    let lhs = Const(id, vec![]).expr().apps(variables(2, 0));
    let nat = Nat.expr();
    let refl = Refl(nat.clone(), lhs.clone()).expr();
    let equality = Id(nat.clone(), lhs.clone(), lhs).expr();
    *decls.last_mut().unwrap() = Decl::Def {
        univ_params: 0,
        ty: Pi(nat.clone(), Pi(nat.clone(), equality).expr()).expr(),
        body: Lam(nat.clone(), Lam(nat, refl).expr()).expr(),
        reducible: false,
    };
    let mut env = Env::default();
    for decl in decls {
        env.add(&decl, BUDGET).unwrap();
    }
    let Kind::Def(body) = &env.decl(id).unwrap().kind else { panic!() };
    assert!(equation(&env, id, body).is_none());
}
