//! Experimental, pure, closed K1 programs. This is a strict tree IR, not
//! the spec's verified object format. Both engines check every Nat successor.
//! An error (including one in a strict, unused argument) is inconclusive.
//! Direct type applications specialize before erasure. Proof domains disappear
//! when transports reduce on Refl or sealed order evidence is irrelevant.
//! Empty elimination traps if reached. Nominal data, including
//! nominal proofs, always retain their tag. Saturate constructors, recursors,
//! projections and corecursors. Corecursors require a live state type.
//! Only projection runs a step. As elsewhere, indices and state are strict.
//! Execution limits nested frames in both engines. The interpreter also counts
//! expression traversal, which C inlines. Compilation still expects small terms.
#![forbid(unsafe_code)]

mod c99;
mod eval;
pub use eval::Value;
use heather_k1::{Decl, Env, Expr, FieldDecl, Fuel, Kind, Node::*};
use std::collections::{HashMap, HashSet};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Kernel(heather_k1::Error),
    Axiom(u32),
    Opaque(u32),
    Unsupported(&'static str),
    Trap,
    Overflow,
    DepthLimit,
    InvalidIr,
}

impl From<heather_k1::Error> for Error {
    fn from(e: heather_k1::Error) -> Self {
        Self::Kernel(e)
    }
}
type Result<T> = std::result::Result<T, Error>;
type Term = Box<Ir>;

/// Locals count live binders from the inside. Tags are K1 minor slots
/// within a block. A fold evaluates only the selected arm, then applies
/// it to fields and induction hypotheses.
#[derive(Debug, PartialEq, Eq)]
pub enum Ir {
    Trap,
    Unit,
    Nat(u64),
    Succ(Term),
    Local(usize),
    Let(Term, Term),
    Lam(Term),
    Call(Term, Term),
    Pair(Vec<Ir>),
    /// A shared table of suspended steps, then live indices and state.
    Corec(Vec<Ir>),
    /// Force one table entry and apply it to the current inputs.
    Proj(Term, usize),
    Field(Term, usize),
    Pack {
        tag: usize,
        fields: Vec<Ir>,
        recursive: Vec<usize>,
    },
    Fold {
        first: usize,
        arms: Vec<Ir>,
        has_telescope: bool,
        target: Term,
    },
    Iter {
        base: Term,
        step: Term,
        count: Term,
    },
}

#[derive(Debug)]
pub struct Program(Term);

impl Program {
    pub fn ir(&self) -> &Ir {
        &self.0
    }
}

const FRAME_LIMIT: usize = 128;
const BUDGET: u64 = 10_000_000;

/// Check the closed root and audit dependencies even under erased nodes.
pub fn erase(env: &Env, root: &Expr) -> Result<Program> {
    audited(env, root, &HashMap::new())
}

/// Replay checked declarations without changing reducibility. Unlike an Env,
/// the stream supplies bodies for auditing opaque dependencies under erased
/// terms. A live opaque call is still rejected.
pub fn erase_decls(decls: &[Decl], root: &Expr) -> Result<Program> {
    let mut env = Env::default();
    let mut bodies = HashMap::new();
    for decl in decls {
        let ids = env.add(decl, BUDGET)?;
        if let Decl::Def {
            reducible: false,
            body,
            ..
        } = decl
        {
            bodies.insert(ids.start, body.clone());
        }
    }
    audited(&env, root, &bodies)
}

fn audited(env: &Env, root: &Expr, bodies: &HashMap<u32, Expr>) -> Result<Program> {
    env.infer(0, root, BUDGET)?;
    let mut pending = vec![root.clone()];
    let mut seen = HashSet::new();
    while let Some(e) = pending.pop() {
        if !seen.insert(e.clone()) {
            continue;
        }
        if let Const(i, _) = *e {
            let entry = env.decl(i)?;
            pending.push(entry.ty.clone());
            match &entry.kind {
                Kind::Axiom => return Err(Error::Axiom(i)),
                Kind::Opaque => pending.push(bodies.get(&i).ok_or(Error::Opaque(i))?.clone()),
                Kind::Def(body) => pending.push(body.clone()),
                _ => {}
            }
        }
        e.map(
            &mut pending,
            |p, x, _| {
                p.push(x.clone());
                Ok(x.clone())
            },
            |_, l| Ok(l.clone()),
        )?;
    }
    Lower {
        env,
        ctx: vec![],
        live: vec![],
        fuel: Fuel::new(BUDGET),
    }
    .term(root)
    .map(Program)
}

struct Lower<'a> {
    env: &'a Env,
    ctx: Vec<Expr>,
    live: Vec<bool>,
    fuel: Fuel,
}

// Direct applications can specialize predicates such as CertifiedEntry's
// Valid : K → V → Sort. Its result determines whether a field occupies a
// slot, so substitute before lowering the constructor or its match arms.
fn type_family(mut ty: &Expr) -> bool {
    while let Pi(_, result) = &**ty {
        ty = result;
    }
    matches!(**ty, Sort(_))
}

// K1 order recurses on both Nats, returning only Unit or Empty.
fn order(ty: &Expr) -> bool {
    if let App(f, _) = &**ty
        && let ElimNat(_, base, step, _) = &**f
        && let Lam(_, zero) = &**base
        && matches!(**zero, Unit(_))
        && let Lam(_, ih) = &**step
        && let Lam(_, inner) = &**ih
        && let Lam(_, body) = &**inner
        && let ElimNat(_, stop, next, n) = &**body
        && matches!(**n, Var(0))
        && matches!(**stop, Empty(_))
        && let Lam(_, rec) = &**next
        && let Lam(_, call) = &**rec
        && let App(g, pred) = &**call
        && matches!(**g, Var(3))
        && matches!(**pred, Var(1))
    {
        return true;
    }
    false
}

impl Lower<'_> {
    fn head(&self, e: &Expr) -> Result<Expr> {
        Ok(self.env.whnf_in(0, &self.ctx, e, BUDGET)?)
    }

    // Env::infer accepts closed expressions. Abstract the local telescope
    // and peel the exact Pis added by lambda inference.
    fn ty(&self, e: &Expr) -> Result<Expr> {
        let closed = self
            .ctx
            .iter()
            .rev()
            .fold(e.clone(), |b, t| Lam(t.clone(), b).expr());
        let mut ty = self.env.infer(0, &closed, BUDGET)?;
        for _ in &self.ctx {
            let Pi(_, b) = &*ty else {
                return Err(Error::InvalidIr);
            };
            ty = b.clone();
        }
        self.head(&ty)
    }

    // Omega seals order as fst(pkg) with a public path raw = fst(pkg).
    // Check the raw family at generic arguments, never unfold the opaque
    // package or its laws. Unlike raw Unit/Empty, the sealed predicate
    // cannot reduce to a live type at a particular pair of indices.
    fn sealed_order(&self, ty: &Expr) -> Result<bool> {
        if let App(f, _) = &**ty
            && let App(op, _) = &**f
            && let Fst(pkg) = &**op
            && let Const(id, levels) = &**pkg
            && levels.is_empty()
            && matches!(self.env.decl(*id)?.kind, Kind::Opaque)
            && let Sigma(_, path) = &*self.env.decl(*id)?.ty
            && let Id(_, raw, x) = &**path
            && matches!(**x, Var(0))
            && let Const(i, ls) = &**raw
            && ls.is_empty()
            && let Kind::Def(body) = &self.env.decl(*i)?.kind
            && let Lam(_, inner) = &**body
            && let Lam(_, result) = &**inner
        {
            return Ok(order(result));
        }
        Ok(false)
    }

    fn nominal(&self, ty: &Expr) -> Result<bool> {
        Ok(matches!(&**ty.spine().0, Const(id, _)
            if matches!(self.env.decl(*id)?.kind, Kind::Ind | Kind::CoInd)))
    }

    // Never guess a layout for a type family stuck on runtime data.
    fn live(&self, ty: &Expr) -> Result<bool> {
        match &**ty {
            Sort(_) | Squash(_) | SEq(..) | Id(..) => Ok(false),
            Pi(a, b) if self.sealed_order(&self.head(a)?)? => {
                let mut ctx = self.ctx.clone();
                ctx.push(a.clone());
                let result = self.env.whnf_in(0, &ctx, b, BUDGET)?;
                // A refutation carries no data. Reject a stuck codomain
                // that might become Empty after substituting an index.
                match &*result {
                    Empty(_) => Ok(false),
                    Sort(_) | Squash(_) | SEq(..) | Id(..) | Nat | Unit(_)
                    | Pi(..) | Sigma(..) | SEmpty(_) => Ok(true),
                    _ if self.nominal(&result)? || self.sealed_order(&result)? => Ok(true),
                    _ => Err(Error::Unsupported("dynamic type")),
                }
            }
            Nat | Unit(_) | Pi(..) | Sigma(..) | Empty(_) | SEmpty(_) => Ok(true),
            _ if self.nominal(ty)? => Ok(true),
            // Indexed matches such as BitVec.head use Unit at zero and a
            // data type at successors. Both occupy one live Value slot.
            ElimNat(_, base, step, _)
                if matches!(**base, Unit(_))
                    && let Lam(_, inner) = &**step
                    && let Lam(_, body) = &**inner
                    && matches!(&**body.spine().0, Const(id, _) if matches!(self.env.decl(*id)?.kind, Kind::Ind)) =>
            {
                Ok(true)
            }
            _ if order(ty) => Ok(true),
            _ if self.sealed_order(ty)? => Ok(false),
            _ => Err(Error::Unsupported("dynamic type")),
        }
    }

    // The engines always pass an IH per recursive child. Check every
    // member's motive under fresh variables, including mutual siblings.
    fn motive(&mut self, m: &Expr) -> Result<()> {
        let depth = self.ctx.len();
        let mut t = self.head(m)?;
        while let Lam(domain, body) = &*t {
            self.ctx.push(domain.clone());
            t = self.head(body)?;
        }
        let live = self.live(&t)?;
        self.ctx.truncate(depth);
        if !live {
            return Err(Error::Unsupported("erased induction hypothesis"));
        }
        Ok(())
    }

    fn term(&mut self, e: &Expr) -> Result<Term> {
        self.fuel.enter()?;
        self.fuel.tick()?;
        let result = self.lower(e);
        self.fuel.leave();
        result.map(Box::new)
    }

    fn lower(&mut self, e: &Expr) -> Result<Ir> {
        let ty = self.ty(e)?;
        if !self.live(&ty)? {
            return Ok(Ir::Unit);
        }
        Ok(match &**e {
            Var(i) => {
                let n = self.live.len() - 1 - *i as usize;
                if !self.live[n] {
                    return Err(Error::InvalidIr);
                }
                Ir::Local(self.live[n + 1..].iter().filter(|x| **x).count())
            }
            Zero => Ir::Nat(0),
            NatLit(n) => Ir::Nat(*n),
            Succ(x) => Ir::Succ(self.term(x)?),
            Triv(_) => Ir::Unit,
            ElimNat(m, b, s, t) => {
                self.motive(m)?;
                Ir::Iter {
                    base: self.term(b)?,
                    step: self.term(s)?,
                    count: self.term(t)?,
                }
            }
            J(_, b, p) if matches!(&*self.head(p)?, Refl(..)) => *self.term(b)?,
            J(..) => return Err(Error::Unsupported("open J")),
            Pair(_, a, b) => {
                let mut fields = vec![];
                for x in [a, b] {
                    if self.live(&self.ty(x)?)? {
                        fields.push(*self.term(x)?)
                    }
                }
                Ir::Pair(fields)
            }
            Fst(p) | Snd(p) => {
                let sigma = self.ty(p)?;
                let Sigma(a, _) = &*sigma else {
                    return Err(Error::InvalidIr);
                };
                let second = matches!(&**e, Snd(_)) && self.live(&self.head(a)?)?;
                Ir::Field(self.term(p)?, usize::from(second))
            }
            Lam(t, b) => {
                let dom = self.head(t)?;
                if matches!(*dom, Sort(_)) {
                    return Err(Error::Unsupported("unspecialized type lambda"));
                }
                let keep = self.live(&dom)?;
                self.ctx.push(t.clone());
                self.live.push(keep);
                let body = self.term(b)?;
                self.ctx.pop();
                self.live.pop();
                if keep { Ir::Lam(body) } else { *body }
            }
            App(..) | Const(..) => {
                let ir = self.spine(e, &ty)?;
                // Applying an erased refutation cannot produce a value.
                if matches!(*ty, Empty(_)) { Ir::Trap } else { ir }
            }
            ElimEmpty(_, evidence) | ElimSEmpty(_, evidence) => {
                // Still reject live opaque dependencies of the contradiction.
                self.term(evidence)?;
                Ir::Trap
            }
            UnsquashEmpty(_) => Ir::Trap,
            _ => return Err(Error::Unsupported("live term")),
        })
    }

    fn successor(
        &mut self,
        target: &Expr,
        args: &[Expr],
        levels: &[heather_k1::LevelExpr],
        field: usize,
        tele: &[Expr],
        indices: &[Expr],
    ) -> Result<Ir> {
        // Bind the target once. Under the telescope, reuse its
        // table and compute fresh indices and a successor state.
        let ty = self.ty(target)?;
        self.ctx.push(ty);
        self.live.push(true);
        let mut actual = Vec::new();
        for arg in args {
            actual.push(self.fuel.shift(arg, 1, 0)?);
        }
        for (j, domain) in tele.iter().enumerate() {
            let t = self.fuel.levels(domain, levels)?;
            let t = self.fuel.replace(&t, &actual, 0, j)?;
            let keep = self.live(&self.head(&t)?)?;
            self.ctx.push(t);
            self.live.push(keep);
        }
        let mask = &self.live[self.live.len() - tele.len()..];
        let arity = mask.iter().filter(|x| **x).count();
        let local = || Box::new(Ir::Local(arity));
        let mut slots = vec![Ir::Field(local(), 0)];
        for index in indices {
            let t = self.fuel.levels(index, levels)?;
            let t = self.fuel.replace(&t, &actual, 0, tele.len())?;
            if self.live(&self.ty(&t)?)? {
                slots.push(*self.term(&t)?);
            }
        }
        let mut state = Ir::Proj(local(), field);
        for i in (0..arity).rev() {
            state = Ir::Call(Box::new(state), Box::new(Ir::Local(i)));
        }
        slots.push(state);
        let mut body = Ir::Corec(slots);
        for _ in 0..arity {
            body = Ir::Lam(Box::new(body));
        }
        self.ctx.truncate(self.ctx.len() - 1 - tele.len());
        self.live.truncate(self.ctx.len());
        Ok(body)
    }

    fn spine(&mut self, e: &Expr, ty: &Expr) -> Result<Ir> {
        let (h, args) = e.spine();
        if let Const(id, levels) = &**h {
            match &self.env.decl(*id)?.kind {
                Kind::Opaque => return Err(Error::Opaque(*id)),
                Kind::Def(body) => {
                    let body = self.fuel.levels(body, levels)?;
                    return Ok(*self.term(&body.apps(args))?);
                }
                Kind::Corec { params, fields } => {
                    let start = params + 1;
                    let end = start + fields;
                    if matches!(**ty, Pi(..)) {
                        return Err(Error::Unsupported("partial corecursor"));
                    }
                    let inputs = &args[end..];
                    let (state, indices) = inputs.split_last().ok_or(Error::InvalidIr)?;
                    if !self.live(&self.ty(state)?)? {
                        return Err(Error::Unsupported("erased corecursor state"));
                    }
                    // Suspend even the expression producing the step function.
                    let mut table = Vec::new();
                    for step in &args[start..end] {
                        let body = self.fuel.shift(step, 1, 0)?;
                        let thunk = Lam(Unit(heather_k1::LevelExpr::zero()).expr(), body).expr();
                        table.push(*self.term(&thunk)?);
                    }
                    let mut slots = vec![Ir::Pair(table)];
                    for input in indices {
                        if self.live(&self.ty(input)?)? {
                            slots.push(*self.term(input)?);
                        }
                    }
                    slots.push(*self.term(state)?);
                    return Ok(Ir::Corec(slots));
                }
                Kind::Proj {
                    target,
                    field,
                    shape,
                    ..
                } => {
                    let Some(x) = args.get(*target) else {
                        return Err(Error::Unsupported("partial projection"));
                    };
                    let source = self.term(x)?;
                    let result = match shape {
                        FieldDecl::Plain(_) => Ir::Proj(source, *field),
                        FieldDecl::Rec { tele, indices, .. } => {
                            let body =
                                self.successor(x, &args[..*target], levels, *field, tele, indices)?;
                            Ir::Let(source, Box::new(body))
                        }
                    };
                    return self.apply(result, &args[target + 1..]);
                }
                Kind::Ctor { rec, minor, fields } => {
                    let Kind::Rec { params, .. } = self.env.decl(*rec)?.kind else {
                        return Err(Error::InvalidIr);
                    };
                    if args.len() != params + fields.len() {
                        return Err(Error::Unsupported("partial constructor"));
                    }
                    let mut kept = vec![];
                    let mut recursive = vec![];
                    for (field, x) in fields.iter().zip(&args[params..]) {
                        if let FieldDecl::Rec { .. } = field {
                            recursive.push(kept.len());
                        }
                        if self.live(&self.ty(x)?)? {
                            kept.push(*self.term(x)?)
                        }
                    }
                    return Ok(Ir::Pack {
                        tag: *minor,
                        fields: kept,
                        recursive,
                    });
                }
                Kind::Rec {
                    first,
                    prefix,
                    indices,
                    params,
                } => {
                    let pos = prefix + indices;
                    if args.len() <= pos {
                        return Err(Error::Unsupported("partial recursor"));
                    }
                    // Constructors immediately precede the block's recursors.
                    let mut start = *prefix;
                    let mut has_telescope = false;
                    for i in (0..*first).rev() {
                        let Kind::Ctor { minor, ref fields, .. } = self.env.decl(i)?.kind else {
                            break;
                        };
                        has_telescope |= fields.iter().any(|field| {
                            matches!(field, FieldDecl::Rec { tele, .. } if !tele.is_empty())
                        });
                        start = minor;
                    }
                    for m in &args[*params..start] {
                        self.motive(m)?;
                    }
                    let mut arms = vec![];
                    for a in &args[start..*prefix] {
                        arms.push(*self.term(a)?)
                    }
                    let fold = Ir::Fold {
                        first: start,
                        has_telescope,
                        arms,
                        target: self.term(&args[pos])?,
                    };
                    return self.apply(fold, &args[pos + 1..]);
                }
                _ => return Err(Error::Unsupported("nominal type function")),
            }
        }
        if let Lam(t, b) = &**h
            && type_family(&self.head(t)?)
        {
            let body = self.fuel.sub(b, &args[0])?;
            return Ok(*self.term(&body.apps(args[1..].iter().cloned()))?);
        }
        let fun = self.term(h)?;
        self.apply(*fun, &args)
    }

    fn apply(&mut self, mut f: Ir, args: &[Expr]) -> Result<Ir> {
        for x in args {
            let ty = self.ty(x)?;
            if matches!(*ty, Sort(_)) {
                return Err(Error::Unsupported("indirect type application"));
            }
            if self.live(&ty)? {
                let arg = self.term(x)?;
                f = match f {
                    Ir::Lam(body) => Ir::Let(arg, body),
                    _ => Ir::Call(Box::new(f), arg),
                }
            }
        }
        Ok(f)
    }
}
