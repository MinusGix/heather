//! Specialize checked unary Nat unfolding equations. Only the computation
//! in the equation is compiled. The ordinary audit still visits both the
//! original Acc program and the opaque equation's proof (via erase_decls).
use super::*;

// Match the whole equation, including the ignored proof binder. Adjacency
// is a lookup convention, never evidence for a rewrite.
pub(super) fn equation(env: &Env, id: u32, body: &Expr) -> Option<(u32, Expr)> {
    let Lam(n, wrapper) = &**body else { return None };
    if **n != Nat {
        return None;
    }
    let (head, args) = wrapper.spine();
    let Const(rec, _) = **head else { return None };
    if args.len() != 8
        || !matches!(env.decl(rec).ok()?.kind, Kind::Rec { params: 2, indices: 1, prefix: 4, .. })
    {
        return None;
    }
    let eq = id.checked_add(1)?;
    let entry = env.decl(eq).ok()?;
    if !matches!(entry.kind, Kind::Opaque) || entry.univ_params != 0 {
        return None;
    }
    let Pi(a, cod) = &*entry.ty else { return None };
    let Id(b, lhs, rhs) = &**cod else { return None };
    let f = Const(id, vec![]).expr();
    if **a != Nat || **b != Nat || *lhs != f.app(Var(0).expr()) {
        return None;
    }
    let (head, args) = rhs.spine();
    let Const(step, ls) = &**head else { return None };
    let [x, callback] = args.as_slice() else { return None };
    let Lam(y, inner) = &**callback else { return None };
    let Lam(_, call) = &**inner else { return None };
    if !ls.is_empty() || **x != Var(0) || **y != Nat || *call != f.app(Var(1).expr()) {
        return None;
    }
    let Kind::Def(step) = &env.decl(*step).ok()?.kind else { return None };
    let Lam(_, inner) = &**step else { return None };
    let Lam(_, body) = &**inner else { return None };
    Some((eq, body.clone()))
}

#[derive(Clone, Copy)]
enum Binding {
    Data(usize),
    Callback,
    Unused,
}

fn binding(ctx: &[Binding], x: &Expr) -> Option<Binding> {
    let Var(i) = **x else { return None };
    ctx.iter().rev().nth(i as usize).copied()
}

// Generalized matches pass the callback through each branch, sometimes
// preceded by IHs from enclosing pattern matches. Track those aliases,
// rejecting any computational use of an IH or an unsaturated callback.
fn lower(
    id: u32,
    e: &Expr,
    ctx: &[Binding],
    depth: usize,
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
        let test = lower(id, x, ctx, depth, &[], fuel)?;
        let zero = lower(id, base, ctx, depth, &passed, fuel)?;
        let mut next = vec![Data(depth), Unused];
        next.extend(passed);
        let succ = lower(id, step, ctx, depth + 1, &next, fuel)?;
        return Ok(Box::new(Ir::NatCase { test, zero, succ }));
    }
    if !rest.is_empty() {
        return Err(unsupported);
    }
    Ok(Box::new(match &**term {
        Zero => Ir::Nat(0),
        NatLit(n) => Ir::Nat(*n),
        Succ(x) => Ir::Succ(lower(id, x, ctx, depth, &[], fuel)?),
        Var(_) if let Some(Data(i)) = binding(ctx, term) => Ir::Local(depth - 1 - i),
        App(..) if matches!(binding(ctx, head), Some(Callback)) && inputs.len() == 2 => {
            Ir::Recur(id, lower(id, &inputs[0], ctx, depth, &[], fuel)?)
        }
        _ => return Err(unsupported),
    }))
}

pub(super) fn compile(id: u32, body: &Expr, fuel: &mut Fuel) -> Result<Term> {
    lower(id, body, &[Binding::Data(0), Binding::Callback], 1, &[], fuel)
}
