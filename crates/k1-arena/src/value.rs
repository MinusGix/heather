//! Lazy evaluation. A term is evaluated under an environment of delayed
//! arguments, and each delayed argument is evaluated at most once.
//!
//! Terms stay in the arena. Values, thunks and environments belong to one
//! transaction and are dropped together. Only a head and
//! the target of a saturated eliminator are ever demanded.
use super::*;

/// A term whose outermost shape is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct V(u32);
/// A delayed term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct T(u32);
/// An environment. Its newest entry stands for `Var(0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct N(u32);
/// Universe arguments. Zero leaves the declaration's own parameters alone.
pub(super) type Ls = u32;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Val {
    /// Unique within the transaction. No variable is ever reused.
    Var(u32),
    Const(u32, Ls),
    /// A constant or stuck head applied to `n` arguments in all.
    App { f: V, x: T, head: V, n: u32 },
    /// Pi, Sigma or Lam. The body sees one more variable than `env`.
    Bind { tag: Tag, dom: T, body: E, env: N },
    /// Universe leaves, Nat and Zero.
    Atom(Tag, LevelId),
    Lit(u64),
    /// Every other former, including eliminators stuck on their target.
    Node(Tag, [T; 4]),
}

/// How to compute a thunk. Kept after evaluation for writing terms back.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Src {
    Term(E, N),
    Node(Tag, [T; 4]),
    Done,
}
#[derive(Clone, Copy, Debug)]
struct Thunk {
    src: Src,
    val: Option<V>,
    /// The number of its spelling, or zero before it is needed.
    key: u32,
}
/// One layer of a term, over the numbers of its parts. Free variables are
/// unique, so a number means the same under any binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Node(Tag, [u32; 4]),
    Atom(Tag, u32),
    Const(u32, Ls),
    Lit(u64),
    Bound(u32),
    Only(T),
}
#[derive(Clone, Copy, Debug)]
struct Env {
    t: T,
    up: N,
    ls: Ls,
}
#[derive(Clone, Copy)]
enum Frame {
    Update(T),
    Arg(T),
    /// An eliminator waiting for the target among its operands.
    Elim(Tag, [T; 4]),
    /// A saturated recursor or projection waiting for its last argument.
    Rec(V),
    /// Discard the result and go on with another.
    Then(T),
}
enum State {
    Term(E, N),
    Force(T),
    Return(V),
}
use State::*;

const NONE: T = T(u32::MAX);
const PAD: [T; 4] = [NONE; 4];
/// Bound the memory of one declaration, counted in table rows.
const MAX_CELLS: usize = 1 << 26;
const MAX_FRAMES: usize = 1 << 22;

#[derive(Clone, Copy)]
pub(super) struct Local {
    /// The domain as a term in the context below this entry.
    pub term: E,
    pub var: u32,
    /// The environment below and including this entry.
    below: N,
    pub env: N,
}

/// Tables for one transaction.
#[derive(Default)]
pub(super) struct Values {
    vals: Vec<Val>,
    thunks: Vec<Thunk>,
    envs: Vec<Env>,
    lists: Vec<Vec<u32>>,
    roots: Vec<N>,
    list_ids: HashMap<Vec<u32>, Ls>,
    level_memo: HashMap<(u32, Ls), u32>,
    /// Closed terms don't depend on the environment, so share their work.
    closed: HashMap<(E, Ls), T>,
    keys: HashMap<Key, u32>,
    spelled: HashMap<(E, Ls), u32>,
    /// Induction hypotheses and corecursive observations as terms over the
    /// eliminator's arguments, by constructor or projection.
    templates: HashMap<u32, Arc<[Option<E>]>>,
    vars: Vec<T>,
    pub ctx: Vec<Local>,
    pub inferred: HashMap<E, T>,
    /// Closed functions, with the spelling of a type each was checked at.
    pub checked: HashSet<(E, u32)>,
    pub converted: HashSet<(V, V)>,
}

impl Values {
    pub fn new() -> Self {
        let mut v = Self::default();
        v.envs.push(Env { t: NONE, up: N(0), ls: 0 });
        v.lists.push(vec![]);
        v.roots.push(N(0));
        v
    }
    fn room(&self) -> Result<()> {
        if self.vals.len() + self.thunks.len() + self.envs.len() + self.keys.len() > MAX_CELLS {
            return Err(Error::Overflow);
        }
        Ok(())
    }
    pub fn val(&self, v: V) -> Val { self.vals[v.0 as usize] }
    pub fn value(&mut self, v: Val) -> Result<V> {
        self.room()?;
        self.vals.push(v);
        Ok(V(word(self.vals.len() - 1)?))
    }
    fn thunk(&mut self, src: Src, val: Option<V>) -> Result<T> {
        self.room()?;
        self.thunks.push(Thunk { src, val, key: 0 });
        Ok(T(word(self.thunks.len() - 1)?))
    }
    fn key(&mut self, k: Key) -> Result<u32> {
        self.room()?;
        let next = word(self.keys.len() + 1)?;
        Ok(*self.keys.entry(k).or_insert(next))
    }
    pub fn done(&mut self, v: Val) -> Result<T> {
        let v = self.value(v)?;
        self.thunk(Src::Done, Some(v))
    }
    pub fn known(&self, t: T) -> Option<V> { self.thunks[t.0 as usize].val }
    /// Delay a former whose operands are already delayed.
    pub fn node(&mut self, tag: Tag, xs: &[T]) -> Result<T> {
        let mut row = PAD;
        row[..xs.len()].copy_from_slice(xs);
        self.thunk(Src::Node(tag, row), None)
    }
    pub fn apply(&mut self, f: T, x: T) -> Result<T> { self.node(App, &[f, x]) }
    pub fn root(&self, ls: Ls) -> N { self.roots[ls as usize] }
    pub fn extend(&mut self, up: N, t: T) -> Result<N> {
        self.room()?;
        let ls = self.envs[up.0 as usize].ls;
        self.envs.push(Env { t, up, ls });
        Ok(N(word(self.envs.len() - 1)?))
    }
    fn lookup(&self, mut n: N, mut i: u32) -> Result<T> {
        loop {
            let e = self.envs[n.0 as usize];
            if e.t == NONE { return Err(Error::Unbound(i)); }
            if i == 0 { return Ok(e.t); }
            i -= 1;
            n = e.up;
        }
    }
    /// A variable of this type, distinct from every other.
    pub fn fresh(&mut self, ty: T) -> Result<T> {
        let v = word(self.vars.len())?;
        self.vars.push(ty);
        self.done(Val::Var(v))
    }
    pub fn var_ty(&self, v: u32) -> T { self.vars[v as usize] }
    pub fn env(&self) -> N { self.ctx.last().map_or(N(0), |l| l.env) }
    fn list(&mut self, ls: Vec<u32>) -> Result<Ls> {
        if ls.is_empty() { return Ok(0); }
        if let Some(&i) = self.list_ids.get(&ls) { return Ok(i); }
        let i = word(self.lists.len())?;
        self.list_ids.insert(ls.clone(), i);
        self.lists.push(ls);
        self.room()?;
        self.envs.push(Env { t: NONE, up: N(0), ls: i });
        self.roots.push(N(word(self.envs.len() - 1)?));
        Ok(i)
    }
    /// The arguments of an application, outermost last, and its head.
    pub fn spine(&self, mut v: V) -> (V, Vec<T>) {
        let mut xs = vec![];
        while let Val::App { f, x, .. } = self.val(v) {
            xs.push(x);
            v = f;
        }
        xs.reverse();
        (v, xs)
    }
}

impl Arena {
    // Recognize the paired countdown used by Nat comparisons:
    //   λ k ih m. ElimNat M z (λ j _. ih j) m
    // No unfolding, conversion or inspection of the discarded base.
    fn paired_step(&self, step: E) -> bool {
        let parts = |e, tag| {
            let n = self.node(e);
            (n.tag == tag).then(|| n.operands.map(E))
        };
        let closed = |e| self.node(e).loose_bvars == 0;
        let var = |e, i| {
            let n = self.node(e);
            n.tag == Var && n.operands[0] == i
        };
        let domain = |e| {
            matches!(parts(e, App), Some([f, x, ..]) if closed(f) && var(x, 0))
        };
        if let Some([_, ih, ..]) = parts(step, Lam)
            && let Some([ty, m, ..]) = parts(ih, Lam)
            && domain(ty)
            && let Some([dom, body, ..]) = parts(m, Lam)
            && closed(dom)
            && let Some([motive, base, next, arg]) = parts(body, ElimNat)
            && closed(motive) && closed(base) && var(arg, 0)
            && let Some([pred, inner, ..]) = parts(next, Lam)
            && closed(pred)
            && let Some([ty, result, ..]) = parts(inner, Lam)
            && domain(ty)
            && let Some([f, x, ..]) = parts(result, App)
        {
            return var(f, 3) && var(x, 1);
        }
        false
    }
}

impl Checker<'_> {
    /// A distant entry costs more than a near one.
    fn entry(&mut self, n: N, i: u32) -> Result<T> {
        self.f.charge(i as usize / 16)?;
        self.vm.lookup(n, i)
    }
    fn level_in(&mut self, l: u32, ls: Ls) -> Result<u32> {
        if ls == 0 || self.db.levels[l as usize].const_only() {
            return Ok(l);
        }
        if let Some(&r) = self.vm.level_memo.get(&(l, ls)) { return Ok(r); }
        let mut args = vec![];
        for &i in &self.vm.lists[ls as usize] {
            args.push(self.db.level_ref(i, &mut self.f)?.clone());
        }
        let r = self.db.level_ref(l, &mut self.f)?.subst_metered(&args, &mut self.f)?;
        let r = self.db.intern_level(&r)?.0;
        self.vm.level_memo.insert((l, ls), r);
        Ok(r)
    }
    pub(super) fn list_in(&mut self, args: Vec<u32>, ls: Ls) -> Result<Ls> {
        self.f.charge(args.len())?;
        let args = args.into_iter().map(|l| self.level_in(l, ls)).collect::<Result<_>>()?;
        self.vm.list(args)
    }

    pub(super) fn delay(&mut self, e: E, env: N) -> Result<T> {
        let n = self.db.node(e);
        if n.tag == Var {
            return self.entry(env, n.operands[0]);
        }
        if n.loose_bvars == 0 {
            let ls = self.vm.envs[env.0 as usize].ls;
            if let Some(&t) = self.vm.closed.get(&(e, ls)) { return Ok(t); }
            let t = self.vm.thunk(Src::Term(e, self.vm.root(ls)), None)?;
            self.vm.closed.insert((e, ls), t);
            return Ok(t);
        }
        self.vm.thunk(Src::Term(e, env), None)
    }
    /// The body of a binder with its variable standing for `x`.
    pub(super) fn close(&mut self, body: E, env: N, x: T) -> Result<T> {
        let env = if self.db.node(body).loose_bvars == 0 { env } else { self.vm.extend(env, x)? };
        self.delay(body, env)
    }
    /// The type of a constant at the given universe arguments.
    pub(super) fn const_ty(&mut self, id: u32, ls: Ls) -> Result<T> {
        let ty = self.db.prefix.get(id as usize).ok_or(Error::Unknown(id))?.ty;
        self.delay(ty, self.vm.root(ls))
    }

    pub(super) fn force(&mut self, t: T) -> Result<V> {
        match self.vm.known(t) {
            Some(v) => Ok(v),
            None => self.run(Force(t)),
        }
    }

    fn run(&mut self, mut state: State) -> Result<V> {
        let mut stack: Vec<Frame> = vec![];
        loop {
            self.f.tick()?;
            if stack.len() > MAX_FRAMES { return Err(Error::Depth); }
            state = match state {
                Force(t) => {
                    let Thunk { src, val, .. } = self.vm.thunks[t.0 as usize];
                    if let Some(v) = val {
                        Return(v)
                    } else {
                        stack.push(Frame::Update(t));
                        match src {
                            Src::Term(e, env) => Term(e, env),
                            Src::Node(App, [f, x, ..]) => {
                                stack.push(Frame::Arg(x));
                                Force(f)
                            }
                            Src::Node(tag, xs) => self.eliminate(tag, xs, &mut stack)?,
                            Src::Done => return Err(Error::InvalidBlock),
                        }
                    }
                }
                Term(e, env) => self.step(e, env, &mut stack)?,
                Return(v) => match stack.pop() {
                    None => return Ok(v),
                    Some(Frame::Update(t)) => {
                        self.vm.thunks[t.0 as usize].val = Some(v);
                        Return(v)
                    }
                    Some(Frame::Arg(x)) => self.apply_value(v, x, &mut stack)?,
                    Some(Frame::Then(t)) => Force(t),
                    Some(Frame::Elim(tag, xs)) => self.fire(tag, xs, v, &mut stack)?,
                    Some(Frame::Rec(app)) => match self.iota_value(app, v, &mut stack)? {
                        Some(next) => next,
                        None => Return(app),
                    },
                },
            };
        }
    }

    fn step(&mut self, e: E, env: N, stack: &mut Vec<Frame>) -> Result<State> {
        let n = self.db.node(e);
        let [a, b, ..] = n.operands.map(E);
        let ls = self.vm.envs[env.0 as usize].ls;
        Ok(match n.tag {
            Var => Force(self.entry(env, a.0)?),
            App => {
                let x = self.delay(b, env)?;
                stack.push(Frame::Arg(x));
                Term(a, env)
            }
            Lam if let Some(&Frame::Arg(x)) = stack.last() => {
                stack.pop();
                Term(b, self.vm.extend(env, x)?)
            }
            Lam | Pi | Sigma => {
                let dom = self.delay(a, env)?;
                Return(self.vm.value(Val::Bind { tag: n.tag, dom, body: b, env })?)
            }
            Const => {
                let entry = self.db.prefix.get(a.0 as usize).ok_or(Error::Unknown(a.0))?;
                let (params, body) = (entry.params, entry.body);
                let args = self.db.arguments(n);
                if args.len() != usize::from(params) { return Err(Error::Level); }
                let ls = if args.is_empty() { 0 } else { self.list_in(args.to_vec(), ls)? };
                match body {
                    Some(body) => Term(body, self.vm.root(ls)),
                    None => Return(self.vm.value(Val::Const(a.0, ls))?),
                }
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                let l = self.level_in(a.0, ls)?;
                Return(self.vm.value(Val::Atom(n.tag, LevelId(l)))?)
            }
            Nat | Zero => Return(self.vm.value(Val::Atom(n.tag, LevelId(0)))?),
            NatLit => Return(self.vm.value(Val::Lit(wide(a.0, b.0)))?),
            tag => {
                let mut xs = PAD;
                for (x, &i) in xs.iter_mut().zip(&n.operands[..tag.arity()]) {
                    *x = self.delay(E(i), env)?;
                }
                self.eliminate(tag, xs, stack)?
            }
        })
    }

    /// Demand the target of an eliminator. Other formers are values already.
    fn eliminate(&mut self, tag: Tag, xs: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        let target = match tag {
            Fst | Snd | UnsquashEmpty => xs[0],
            J | ElimSquash => xs[2],
            ElimNat => xs[3],
            _ => return Ok(Return(self.vm.value(Val::Node(tag, xs))?)),
        };
        stack.push(Frame::Elim(tag, xs));
        Ok(Force(target))
    }

    fn fire(&mut self, tag: Tag, xs: [T; 4], v: V, stack: &mut Vec<Frame>) -> Result<State> {
        let pred = match (tag, self.vm.val(v)) {
            (Fst, Val::Node(Pair, p)) => return Ok(Force(p[1])),
            (Snd, Val::Node(Pair, p)) => return Ok(Force(p[2])),
            (UnsquashEmpty, Val::Node(MkSquash, p)) => return Ok(Force(p[1])),
            (J, Val::Node(Refl, _)) => return Ok(Force(xs[1])),
            (ElimSquash, Val::Node(MkSquash, p)) => {
                stack.push(Frame::Arg(p[1]));
                return Ok(Force(xs[1]));
            }
            (ElimNat, Val::Atom(Zero, _) | Val::Lit(0)) => return Ok(Force(xs[1])),
            (ElimNat, Val::Lit(n)) => {
                // Subtraction and comparison walk two numbers down together,
                // calling `ih j` on the second. Skip to the end of the shorter.
                if let Some(&Frame::Arg(y)) = stack.last()
                    && let Src::Term(step, _) = self.vm.thunks[xs[2].0 as usize].src
                    && self.db.paired_step(step)
                {
                    let Some(m) = self.vm.known(y) else {
                        // The step demands it next in any case.
                        stack.push(Frame::Elim(tag, xs));
                        stack.push(Frame::Then(xs[3]));
                        return Ok(Force(y));
                    };
                    if let Val::Lit(m) = self.vm.val(m) && m > 0 {
                        let k = n.min(m);
                        let rest = self.vm.done(Val::Lit(n - k))?;
                        stack.pop();
                        stack.push(Frame::Arg(self.vm.done(Val::Lit(m - k))?));
                        return self.eliminate(tag, [xs[0], xs[1], xs[2], rest], stack);
                    }
                }
                self.vm.done(Val::Lit(n - 1))?
            }
            (ElimNat, Val::Node(Succ, p)) => p[0],
            // Stuck. The target is remembered, so this costs nothing again.
            _ => return Ok(Return(self.vm.value(Val::Node(tag, xs))?)),
        };
        let ih = self.vm.node(ElimNat, &[xs[0], xs[1], xs[2], pred])?;
        stack.push(Frame::Arg(ih));
        stack.push(Frame::Arg(pred));
        Ok(Force(xs[2]))
    }

    fn apply_value(&mut self, f: V, x: T, stack: &mut Vec<Frame>) -> Result<State> {
        let (head, n) = match self.vm.val(f) {
            Val::Bind { tag: Lam, body, env, .. } => return Ok(Term(body, self.vm.extend(env, x)?)),
            Val::App { head, n, .. } => (head, n + 1),
            _ => (f, 1),
        };
        let app = self.vm.value(Val::App { f, x, head, n })?;
        let Val::Const(id, _) = self.vm.val(head) else { return Ok(Return(app)) };
        // Only the last argument of a saturated eliminator is demanded.
        let target = match self.db.kinds.get(&id) {
            Some(Kind::Rec { prefix, indices, .. }) => prefix + indices,
            Some(Kind::StructProj { params: target, .. } | Kind::Proj { target, .. }) => *target,
            _ => return Ok(Return(app)),
        };
        if n as usize != target + 1 { return Ok(Return(app)); }
        stack.push(Frame::Rec(app));
        Ok(Force(x))
    }

    fn iota_value(&mut self, elim: V, target: V, stack: &mut Vec<Frame>) -> Result<Option<State>> {
        let head = match self.vm.val(target) {
            Val::App { head, .. } => head,
            _ => target,
        };
        let Val::Const(made, made_ls) = self.vm.val(head) else { return Ok(None) };
        let (eh, args) = self.vm.spine(elim);
        let Val::Const(id, ls) = self.vm.val(eh) else { return Err(Error::InvalidBlock) };
        let values = self.vm.spine(target).1;
        self.f.charge(args.len() + values.len())?;
        match (self.db.kinds.get(&id), self.db.kinds.get(&made)) {
            (Some(&Kind::StructProj { ctor, params, field }), _) if ctor == made =>
                Ok(Some(Force(*values.get(params + field).ok_or(Error::InvalidBlock)?))),
            (Some(&Kind::Proj { corec, field, target: pos, .. }), Some(&Kind::Corec { params, fields }))
                if corec == made =>
            {
                if values.len() != pos + fields + 2 { return Ok(None); }
                let prefix = params + 1 + fields;
                if let Some(e) = self.templates(id)?[0] {
                    let env = self.telescope(made_ls, &values)?;
                    return Ok(Some(Term(e, env)));
                }
                stack.extend(values[prefix..].iter().rev().map(|&x| Frame::Arg(x)));
                Ok(Some(Force(values[params + 1 + field])))
            }
            (Some(&Kind::Rec { params, prefix, .. }), Some(&Kind::Ctor { rec, minor, ref fields })) if rec == id => {
                if values.len() != params + fields.len() { return Ok(None); }
                let recursive = fields.iter().any(|f| matches!(f, FieldDecl::Rec { .. }));
                if recursive {
                    let templates = self.templates(made)?;
                    let env = self.telescope(ls, &args[..prefix])?;
                    let env = values[params..].iter().try_fold(env, |env, &x| self.vm.extend(env, x))?;
                    for &e in templates.iter().rev().flatten() {
                        let ih = self.delay(e, env)?;
                        stack.push(Frame::Arg(ih));
                    }
                }
                stack.extend(values[params..].iter().rev().map(|&x| Frame::Arg(x)));
                Ok(Some(Force(args[minor])))
            }
            _ => Ok(None),
        }
    }
    fn telescope(&mut self, ls: Ls, xs: &[T]) -> Result<N> {
        xs.iter().try_fold(self.vm.root(ls), |env, &x| self.vm.extend(env, x))
    }

    /// λ xs. builder (indices xs) (child xs), for each recursive field of a
    /// constructor, or for a recursive projection of a corecursor.
    fn templates(&mut self, id: u32) -> Result<Arc<[Option<E>]>> {
        if let Some(t) = self.vm.templates.get(&id) { return Ok(t.clone()); }
        let mut out = vec![];
        match self.db.kinds.get(&id) {
            Some(&Kind::Ctor { rec, ref fields, .. }) => {
                let fields = fields.clone();
                let Some(&Kind::Rec { first, params, prefix, .. }) = self.db.kinds.get(&rec) else {
                    return Err(Error::InvalidBlock);
                };
                let univ = self.db.prefix[rec as usize].params;
                let k = fields.len();
                for (j, field) in fields.iter().enumerate() {
                    // The arguments are the prefix, then every field.
                    let FieldDecl::Rec { member, tele, indices } = field else { out.push(None); continue };
                    let (n, a) = (prefix + k, tele.len());
                    let head = self.global(first + u32::from(*member), univ)?;
                    let mut body = self.apply_vars(head, n + a, 0, prefix)?;
                    for &t in indices {
                        let x = self.rebase(t, a, prefix - params, j, k - j)?;
                        body = self.app(body, x)?;
                    }
                    let child = self.variable(n + a - 1 - (prefix + j))?;
                    let child = self.apply_vars(child, n + a, n, a)?;
                    let body = self.app(body, child)?;
                    let tele = tele.iter().enumerate()
                        .map(|(i, &t)| self.rebase(t, i, prefix - params, j, k - j))
                        .collect::<Result<Vec<_>>>()?;
                    out.push(Some(self.bind(Lam, &tele, body)?));
                }
            }
            Some(Kind::Proj { corec, target, field, shape: FieldDecl::Rec { tele, indices, .. } }) => {
                let (corec, field, pos) = (*corec, *field, *target);
                let (tele, indices) = (tele.clone(), indices.clone());
                let Some(&Kind::Corec { params, fields }) = self.db.kinds.get(&corec) else {
                    return Err(Error::InvalidBlock);
                };
                // Parameters, state family, steps, indices, then the state.
                let (r, prefix, a) = (pos - params, params + 1 + fields, tele.len());
                let n = prefix + r + 1;
                let univ = self.db.prefix[corec as usize].params;
                let head = self.global(corec, univ)?;
                let mut body = self.apply_vars(head, n + a, 0, prefix)?;
                for &t in &indices {
                    let x = self.rebase(t, a, 1 + fields, r, 1)?;
                    body = self.app(body, x)?;
                }
                let step = self.variable(n + a - 1 - (params + 1 + field))?;
                let state = self.apply_vars(step, n + a, prefix, r + 1 + a)?;
                let body = self.app(body, state)?;
                let tele = tele.iter().enumerate()
                    .map(|(i, &t)| self.rebase(t, i, 1 + fields, r, 1))
                    .collect::<Result<Vec<_>>>()?;
                out.push(Some(self.bind(Lam, &tele, body)?));
            }
            _ => out.push(None),
        }
        let out: Arc<[Option<E>]> = out.into();
        self.vm.templates.insert(id, out.clone());
        Ok(out)
    }

    /// A quick yes when two delayed terms are the same term once their
    /// environments are substituted. No evaluation.
    pub(super) fn alike(&mut self, a: T, b: T) -> Result<bool> {
        if a == b || self.vm.known(a).is_some_and(|v| self.vm.known(b) == Some(v)) { return Ok(true); }
        Ok(self.spell(a)? == self.spell(b)?)
    }
    /// Number a term by its spelling. Equal numbers mean equal terms. A term
    /// too deep to number gets one of its own, so it only equals itself.
    pub(super) fn spell(&mut self, t: T) -> Result<u32> {
        let Thunk { src, val, key } = self.vm.thunks[t.0 as usize];
        if key != 0 { return Ok(key); }
        let key = if self.f.enter().is_err() {
            self.vm.key(Key::Only(t))?
        } else {
            let key = match src {
                Src::Term(e, env) => self.spell_in(e, env, 0)?,
                Src::Node(tag, xs) => self.spell_node(tag, xs)?,
                Src::Done => match val.map(|v| self.vm.val(v)) {
                    Some(Val::Lit(n)) => self.vm.key(Key::Lit(n))?,
                    Some(Val::Atom(tag, l)) => self.vm.key(Key::Atom(tag, l.0))?,
                    Some(Val::Const(id, ls)) => self.vm.key(Key::Const(id, ls))?,
                    Some(Val::Node(tag, xs)) => self.spell_node(tag, xs)?,
                    Some(Val::Bind { tag, dom, body, env }) => {
                        let xs = [self.spell(dom)?, self.spell_in(body, env, 1)?, 0, 0];
                        self.vm.key(Key::Node(tag, xs))?
                    }
                    _ => self.vm.key(Key::Only(t))?,
                },
            };
            self.f.leave();
            key
        };
        self.vm.thunks[t.0 as usize].key = key;
        Ok(key)
    }
    fn spell_node(&mut self, tag: Tag, xs: [T; 4]) -> Result<u32> {
        let mut out = [0; 4];
        for (y, &x) in out.iter_mut().zip(&xs[..tag.arity()]) { *y = self.spell(x)?; }
        self.vm.key(Key::Node(tag, out))
    }
    /// Variables below `cut` are bound inside the term being numbered.
    fn spell_in(&mut self, e: E, env: N, cut: u32) -> Result<u32> {
        let n = self.db.node(e);
        let [a, b, ..] = n.operands;
        if n.tag == Var && a >= cut {
            let t = self.entry(env, a - cut)?;
            return self.spell(t);
        }
        let ls = self.vm.envs[env.0 as usize].ls;
        let shared = n.loose_bvars <= cut;
        if shared && let Some(&k) = self.vm.spelled.get(&(e, ls)) { return Ok(k); }
        self.f.tick()?;
        if self.f.enter().is_err() {
            // Unique, and never reused for another occurrence.
            let t = self.vm.thunk(Src::Term(e, env), None)?;
            return self.vm.key(Key::Only(t));
        }
        let key = match n.tag {
            Var => Key::Bound(a),
            NatLit => Key::Lit(wide(a, b)),
            Const => {
                let args = self.db.arguments(n).to_vec();
                Key::Const(a, if args.is_empty() { 0 } else { self.list_in(args, ls)? })
            }
            Sort | Unit | Triv | Empty | SEmpty => Key::Atom(n.tag, self.level_in(a, ls)?),
            Nat | Zero => Key::Atom(n.tag, 0),
            tag => {
                let mut xs = [0; 4];
                for (i, x) in xs.iter_mut().enumerate().take(tag.arity()) {
                    *x = self.spell_in(E(n.operands[i]), env, cut + tag.binds(i))?;
                }
                Key::Node(tag, xs)
            }
        };
        self.f.leave();
        let key = self.vm.key(key)?;
        if shared { self.vm.spelled.insert((e, ls), key); }
        Ok(key)
    }

    /// Write a value back as a term in the current context, without
    /// evaluating anything inside it.
    pub(super) fn quote(&mut self, v: V) -> Result<E> { self.quote_value(v, &mut HashMap::new()) }
    pub(super) fn quote_delayed(&mut self, t: T) -> Result<E> { self.quote_thunk(t, &mut HashMap::new()) }

    fn quote_thunk(&mut self, t: T, memo: &mut HashMap<T, E>) -> Result<E> {
        if let Some(&e) = memo.get(&t) { return Ok(e); }
        self.f.enter()?;
        self.f.tick()?;
        let Thunk { src, val, .. } = self.vm.thunks[t.0 as usize];
        let e = match src {
            Src::Term(e, env) => self.substitute(e, env, 0, memo, &mut HashMap::new())?,
            Src::Node(tag, xs) => self.quote_node(tag, xs, memo)?,
            Src::Done => self.quote_value(val.ok_or(Error::InvalidBlock)?, memo)?,
        };
        self.f.leave();
        memo.insert(t, e);
        Ok(e)
    }
    fn quote_node(&mut self, tag: Tag, xs: [T; 4], memo: &mut HashMap<T, E>) -> Result<E> {
        let mut out = [E(0); 4];
        for (y, &x) in out.iter_mut().zip(&xs[..tag.arity()]) {
            *y = self.quote_thunk(x, memo)?;
        }
        self.db.make(tag, &out[..tag.arity()])
    }
    fn quote_value(&mut self, v: V, memo: &mut HashMap<T, E>) -> Result<E> {
        self.f.tick()?;
        match self.vm.val(v) {
            Val::Var(v) => {
                // Only context variables may leave the evaluator.
                let i = self.vm.ctx.binary_search_by_key(&v, |l| l.var).map_err(|_| Error::Unbound(v))?;
                self.db.var(word(self.vm.ctx.len() - 1 - i)?)
            }
            Val::Const(id, ls) => {
                let args = self.vm.lists[ls as usize].clone();
                self.db.push(Const, [id, 0, 0, 0], &args)
            }
            Val::App { .. } => {
                let (head, xs) = self.vm.spine(v);
                let mut e = self.quote_value(head, memo)?;
                for x in xs {
                    let x = self.quote_thunk(x, memo)?;
                    e = self.db.make(App, &[e, x])?;
                }
                Ok(e)
            }
            Val::Bind { tag, dom, body, env } => {
                let dom = self.quote_thunk(dom, memo)?;
                let body = self.substitute(body, env, 1, memo, &mut HashMap::new())?;
                self.db.make(tag, &[dom, body])
            }
            Val::Atom(Nat | Zero, _) => {
                let Val::Atom(tag, _) = self.vm.val(v) else { unreachable!() };
                self.db.make(tag, &[])
            }
            Val::Atom(tag, l) => self.db.at_level(tag, l),
            Val::Lit(n) => self.db.literal(n),
            Val::Node(tag, xs) => self.quote_node(tag, xs, memo),
        }
    }
    /// Replace the variables of `e` at or above `cut` by their entries.
    fn substitute(
        &mut self, e: E, env: N, cut: u32, memo: &mut HashMap<T, E>, done: &mut HashMap<(E, u32), E>,
    ) -> Result<E> {
        let ls = self.vm.envs[env.0 as usize].ls;
        let mut n = self.db.node(e);
        if ls == 0 && (n.loose_bvars <= cut || env == self.vm.env()) { return Ok(e); }
        if let Some(&r) = done.get(&(e, cut)) { return Ok(r); }
        self.f.enter()?;
        self.f.tick()?;
        let r = match n.tag {
            Var if n.operands[0] < cut => e,
            Var => {
                let t = self.entry(env, n.operands[0] - cut)?;
                let x = self.quote_thunk(t, memo)?;
                self.db.shift_metered(x, cut, 0, &mut self.f)?
            }
            Const => {
                let args = self.db.arguments(n).to_vec();
                let args = args.into_iter().map(|l| self.level_in(l, ls)).collect::<Result<Vec<_>>>()?;
                self.db.push(Const, [n.operands[0], 0, 0, 0], &args)?
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                let l = self.level_in(n.operands[0], ls)?;
                self.db.at_level(n.tag, LevelId(l))?
            }
            tag => {
                for (i, x) in n.operands[..tag.arity()].iter_mut().enumerate() {
                    *x = self.substitute(E(*x), env, cut + tag.binds(i), memo, done)?.0;
                }
                self.db.push(tag, n.operands, &[])?
            }
        };
        self.f.leave();
        done.insert((e, cut), r);
        Ok(r)
    }

    /// Enter a binder whose domain is a term in the current context.
    pub(super) fn enter_local(&mut self, term: E) -> Result<T> {
        let below = self.vm.env();
        let ty = self.delay(term, below)?;
        let var = word(self.vm.vars.len())?;
        let x = self.vm.fresh(ty)?;
        let env = self.vm.extend(below, x)?;
        self.vm.ctx.push(Local { term, var, below, env });
        Ok(x)
    }
    /// Match the evaluator's context to the checker's. Entries are only
    /// comparable when everything below them agrees too.
    pub(super) fn sync(&mut self) -> Result<()> {
        let same = self.vm.ctx.iter().zip(&self.ctx).take_while(|(l, e)| l.term == **e).count();
        self.vm.ctx.truncate(same);
        for i in same..self.ctx.len() {
            self.enter_local(self.ctx[i])?;
        }
        debug_assert!(self.vm.ctx.windows(2).all(|w| w[1].below == w[0].env));
        Ok(())
    }
}
