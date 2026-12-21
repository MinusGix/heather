//! Experimental, pure, closed K1 programs. This is a strict IR, not
//! the spec's verified object format. The default engines check every Nat successor.
//! An error (including one in a strict, unused argument) is inconclusive.
//! Direct type applications specialize before erasure. Proof domains disappear
//! when transports reduce on Refl or sealed order evidence is irrelevant.
//! Empty elimination traps if reached. Nominal data, including
//! nominal proofs, always retain their tag. Saturate constructors, recursors,
//! projections and corecursors. Corecursors require a live state type.
//! Only projection runs a step. As elsewhere, indices and state are strict.
//! Execution limits nested frames in both engines. The interpreter also counts
//! expression traversal, which C inlines. Compilation still expects small terms.
//!
//! [emit_lazy_bytes] is an opt-in call-by-need C backend for a subset of this
//! IR. It checks demanded arithmetic and uses a caller-owned copying heap.
#![forbid(unsafe_code)]

mod c99;
pub use c99::exports::{AbiType, C99Module, ExportSpec, emit_c99_module, infer_c_abi};
mod decreases;
mod eval;
mod lazy;
pub use lazy::emit_lazy_bytes;
pub use eval::Value;
use heather_k1::hash::{HashMap, HashSet};
use heather_k1::{Decl, Env, Expr, FieldDecl, Fuel, Kind, Node::*};
use std::collections::BTreeMap;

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
    /// Closed lambda body shared by declaration ID within this environment.
    Global(u32),
    /// Suspend a live function without allocating a proof slot.
    Thunk(Term),
    Force(Term),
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
    /// First-order Nat case. Only succ binds the predecessor.
    NatCase { test: Term, zero: Term, succ: Term },
    /// Saturated first-order Nat recursion, with no escaping stack bindings.
    /// C99 loops across result branches and pending successors. Other
    /// uses retain the frame limit, as does the strict interpreter.
    Recur(u32, Vec<Ir>),
    Iter {
        base: Term,
        step: Term,
        count: Term,
    },
}

#[derive(Debug)]
pub struct Program {
    root: Term,
    globals: BTreeMap<u32, Term>,
}

impl Program {
    pub fn ir(&self) -> &Ir {
        &self.root
    }
}

const FRAME_LIMIT: usize = 128;
const BUDGET: u64 = 10_000_000;

/// Check the closed root and audit dependencies even under erased nodes.
pub fn erase(env: &Env, root: &Expr) -> Result<Program> {
    audited(env, root, &HashMap::default())
}

/// Replay checked declarations without changing reducibility. Unlike an Env,
/// the stream supplies bodies for auditing opaque dependencies under erased
/// terms. A live opaque call is still rejected.
pub fn erase_decls(decls: &[Decl], root: &Expr) -> Result<Program> {
    let mut env = Env::default();
    let mut bodies = HashMap::default();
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
    let mut seen = HashSet::default();
    let mut equations = HashMap::default();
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
                Kind::Def(body) => {
                    pending.push(body.clone());
                    if let Some((eq,step)) = decreases::equation(env,i,body)
                        && bodies.contains_key(&eq)
                    {
                        pending.push(Const(eq,vec![]).expr());
                        equations.insert(i,step);
                    }
                }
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
    let mut lower = Lower {
        env,
        ctx: vec![],
        live: vec![],
        fuel: Fuel::new(BUDGET),
        pending: Vec::new(),
    };
    let root = lower.term(root)?;
    // Each closed definition starts with an empty telescope and depth,
    // sharing the same fuel budget. Enqueue only live references so that
    // erased dependencies are audited above but need no runtime layout.
    let mut globals = BTreeMap::new();
    while let Some((id, body)) = lower.pending.pop() {
        if let std::collections::btree_map::Entry::Vacant(slot) = globals.entry(id) {
            if let Some(step) = equations.get(&id) {
                slot.insert(step.compile(&mut lower.fuel)?);
                continue;
            }
            let Ir::Lam(code) = *lower.term(&body)? else {
                return Err(Error::InvalidIr);
            };
            slot.insert(code);
        }
    }
    // Keep a bare entry lambda in the same form as its direct expansion.
    let root = match *root {
        Ir::Global(id) if !equations.contains_key(&id) => Box::new(Ir::Lam(globals.remove(&id).ok_or(Error::InvalidIr)?)),
        _ => root,
    };
    Ok(Program { root, globals })
}

struct Lower<'a> {
    env: &'a Env,
    ctx: Vec<Expr>,
    live: Vec<bool>,
    fuel: Fuel,
    pending: Vec<(u32, Expr)>,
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
            if matches!(self.env.decl(*id)?.kind, Kind::Ind | Kind::Struct { .. } | Kind::CoInd)))
    }

    // BitVec.head and binary.Lt match an index and may then take
    // additional arguments. Each branch ends in a fixed live head.
    fn indexed_data(&self, ty: &Expr) -> Result<bool> {
        let (head, args) = ty.spine();
        let ElimNat(_, base, step, _) = &**head else { return Ok(false) };
        let Lam(_, inner) = &**step else { return Ok(false) };
        let Lam(_, next) = &**inner else { return Ok(false) };
        let (mut zero, mut succ) = (base, next);
        for _ in args {
            let (Lam(_, a), Lam(_, b)) = (&**zero, &**succ) else { return Ok(false) };
            (zero, succ) = (a, b);
        }
        Ok((matches!(**zero, Unit(_)) || self.nominal(zero)?) && self.nominal(succ)?)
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
            Pi(a, _) => {
                // A neutral domain may specialize to sealed order. In that
                // case even the function itself could disappear at a call.
                self.live(&self.head(a)?)?;
                Ok(true)
            }
            Nat | Unit(_) | Sigma(..) | Empty(_) | SEmpty(_) => Ok(true),
            _ if self.nominal(ty)? => Ok(true),
            _ if self.indexed_data(ty)? => Ok(true),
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
            NatBig(_) => return Err(Error::Unsupported("number of 2^64 or more")),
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
                if keep { Ir::Lam(body) } else { Ir::Thunk(body) }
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
        let mask = self.live[self.live.len() - tele.len()..].to_vec();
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
        let mut index = arity;
        for keep in &mask {
            state = if *keep {
                index -= 1;
                Ir::Call(Box::new(state), Box::new(Ir::Local(index)))
            } else {
                force(state)
            };
        }
        slots.push(state);
        let mut body = Ir::Corec(slots);
        for keep in mask.iter().rev() {
            body = if *keep { Ir::Lam(Box::new(body)) } else { Ir::Thunk(Box::new(body)) };
        }
        self.ctx.truncate(self.ctx.len() - 1 - tele.len());
        self.live.truncate(self.ctx.len());
        Ok(body)
    }

    fn shareable(&self, domain: &Expr) -> Result<bool> {
        let dom = self.head(domain)?;
        Ok(!type_family(&dom) && self.live(&dom)?)
    }

    fn spine(&mut self, e: &Expr, ty: &Expr) -> Result<Ir> {
        let (h, args) = e.spine();
        if let Const(id, levels) = &**h {
            match &self.env.decl(*id)?.kind {
                Kind::Opaque => return Err(Error::Opaque(*id)),
                Kind::Def(body) => {
                    // Only share ordinary closed lambdas. Type-family
                    // arguments must still specialize before erasure.
                    if levels.is_empty()
                        && let Lam(domain, _) = &**body
                        && self.shareable(domain)?
                    {
                        self.pending.push((*id, body.clone()));
                        return self.apply(Ir::Global(*id), h, &args, 0);
                    }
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
                        let body = self.arm(step, indices.len())?;
                        table.push(Ir::Thunk(Box::new(body)));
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
                Kind::StructProj { ctor, params, field } => {
                    let x = args.get(*params).ok_or(Error::Unsupported("partial projection"))?;
                    // Erased fields occupy no slot in the runtime tuple.
                    let mut slot = 0;
                    for j in 0..*field {
                        let prior = Const(ctor + 1 + j as u32, levels.clone()).expr()
                            .apps(args[..=*params].iter().cloned());
                        slot += usize::from(self.live(&self.ty(&prior)?)?);
                    }
                    let result = Ir::Field(self.term(x)?, slot);
                    return self.apply(result, h, &args, params + 1);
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
                    return self.apply(result, h, &args, target + 1);
                }
                Kind::Ctor { rec, minor, fields } => {
                    let params = match self.env.decl(*rec)?.kind {
                        Kind::Rec { params, .. } | Kind::Struct { params, .. } => params,
                        _ => return Err(Error::InvalidIr),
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
                    let mut counts = Vec::new();
                    for i in (0..*first).rev() {
                        let Kind::Ctor { minor, ref fields, .. } = self.env.decl(i)?.kind else {
                            break;
                        };
                        has_telescope |= fields.iter().any(|field| {
                            matches!(field, FieldDecl::Rec { tele, .. } if !tele.is_empty())
                        });
                        counts.push(fields.len());
                        start = minor;
                    }
                    for m in &args[*params..start] {
                        self.motive(m)?;
                    }
                    let mut arms = vec![];
                    for a in &args[start..*prefix] {
                        arms.push(self.arm(a, counts.pop().ok_or(Error::InvalidIr)?)?)
                    }
                    let fold = Ir::Fold {
                        first: start,
                        has_telescope,
                        arms,
                        target: self.term(&args[pos])?,
                    };
                    return self.apply(fold, h, &args, pos + 1);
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
        self.apply(*fun, h, &args, 0)
    }

    // Folds pass compact fields. Replay omitted applications only in the
    // selected arm, before its IHs, leaving any returned function suspended.
    fn arm(&mut self, a: &Expr, fields: usize) -> Result<Ir> {
        let mask = self.layout(a, fields)?;
        Ok(compact(*self.term(a)?, &mask))
    }

    fn layout(&mut self, a: &Expr, fields: usize) -> Result<Vec<bool>> {
        let mut ty = self.ty(a)?;
        let mut mask = Vec::new();
        for _ in 0..fields {
            let Pi(domain, result) = &*ty else {
                return Err(Error::Unsupported("dynamic function type"));
            };
            mask.push(self.live(&self.head(domain)?)?);
            self.ctx.push(domain.clone());
            ty = self.head(result)?;
        }
        self.ctx.truncate(self.ctx.len() - fields);
        Ok(mask)
    }

    fn apply(&mut self, mut f: Ir, h: &Expr, args: &[Expr], start: usize) -> Result<Ir> {
        let (prefix, args) = args.split_at(start);
        if args.is_empty() {
            return Ok(f);
        }
        // Classify the formal telescope under fresh variables. Substituting
        // actuals first would hide precisely the unstable layouts we reject.
        let layout = self.layout(&h.apps(prefix.iter().cloned()), args.len())?;
        for (x, keep) in args.iter().zip(layout) {
            let ty = self.ty(x)?;
            if matches!(*ty, Sort(_)) {
                return Err(Error::Unsupported("indirect type application"));
            }
            if keep != self.live(&ty)? {
                return Err(Error::Unsupported("argument layout"));
            }
            if keep {
                let arg = self.term(x)?;
                f = match f {
                    Ir::Lam(body) => Ir::Let(arg, body),
                    _ => Ir::Call(Box::new(f), arg),
                }
            } else {
                f = force(f);
            }
        }
        Ok(f)
    }
}

fn force(f: Ir) -> Ir {
    match f {
        Ir::Thunk(body) => *body,
        other => Ir::Force(Box::new(other)),
    }
}

// Usually the arm is a literal lambda. Eta-expand an indirect arm once
// if it needs an adapter between compact fields and source arguments.
fn compact(f: Ir, mask: &[bool]) -> Ir {
    let Some(last) = mask.iter().rposition(|keep| !keep) else { return f };
    if !mask[0] {
        return compact(force(f), &mask[1..]);
    }
    if let Ir::Lam(body) = f {
        return Ir::Lam(Box::new(compact(*body, &mask[1..])));
    }
    let prefix = &mask[..=last];
    let n = prefix.iter().filter(|x| **x).count();
    let mut body = Ir::Local(n);
    let mut index = n;
    for keep in prefix {
        body = if *keep {
            index -= 1;
            Ir::Call(Box::new(body), Box::new(Ir::Local(index)))
        } else {
            force(body)
        };
    }
    for _ in 0..n {
        body = Ir::Lam(Box::new(body));
    }
    Ir::Let(Box::new(f), Box::new(body))
}

// Iterating (i, _) => i from zero is saturating predecessor. Both
// discarded operands are values, so this also preserves strict faults.
fn predecessor(base: &Ir, step: &Ir) -> bool {
    matches!(base, Ir::Nat(0))
        && matches!(step, Ir::Lam(f) if matches!(&**f, Ir::Lam(x) if **x == Ir::Local(1)))
}

// A constant nullary constructor step cannot fault or observe the index
// or accumulator. One iteration suffices for every nonzero count.
fn constant_step(step: &Ir) -> bool {
    matches!(step, Ir::Lam(f) if matches!(&**f, Ir::Lam(x)
        if matches!(&**x, Ir::Pack { fields, .. } if fields.is_empty())))
}
