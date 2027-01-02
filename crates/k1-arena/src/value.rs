//! Lazy evaluation. A term is evaluated under an environment of delayed
//! arguments, and each delayed argument is evaluated at most once.
//!
//! Terms stay in the arena. Values, thunks and environments belong to one
//! transaction and are dropped together. Only a head and
//! the target of a saturated eliminator are ever demanded.
use super::*;
use words::{Want, Word, WordOp};

/// A term whose outermost shape is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct V(u32);
/// A delayed term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct T(pub(super) u32);
/// An environment. Its newest entry stands for `Var(0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct N(u32);
/// A known number, or a row of `big` for those of at least 2^64.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Num { Small(u64), Big(u32) }
pub(super) const ZERO: Num = Num::Small(0);
const ONE: Num = Num::Small(1);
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
    Lit(Num),
    /// This many successors of a delayed number, at least one.
    Plus(Num, T),
    /// Every other former, including eliminators stuck on their target.
    Node(Tag, [T; 4]),
    /// A machine word with every bit known.
    Word(Word),
}

/// How to compute a thunk. Kept after evaluation for writing terms back.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Src {
    Term(E, N),
    Node(Tag, [T; 4]),
    Done,
}

enum QuoteTask {
    Thunk(T),
    Val(V),
    Sub(E, N, u32),
    Finish(QuoteFinish),
}

enum QuoteFinish {
    MemoThunk(T),
    MemoSub(E, N, u32),
    Node(Tag),
    App(usize),
    Bind(Tag),
    Plus(Num),
    Shift(u32),
    SubNode(Tag, [u32; 4]),
}
#[derive(Clone, Copy, Debug)]
struct Thunk {
    src: Src,
    val: Option<V>,
    /// The number of its spelling, or zero before it is needed.
    key: u32,
}
/// A constant applied to delayed arguments.
#[derive(Clone)]
pub(super) struct Call {
    pub id: u32,
    pub ls: Ls,
    pub args: Arc<[T]>,
}
/// A constant or `ElimNat` applied to delayed arguments.
#[derive(Clone)]
pub(super) enum Head {
    Const(Call),
    ElimNat([T; 4], Arc<[T]>),
}
/// One layer of a term, over the numbers of its parts. Free variables are
/// unique, so a number means the same under any binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Node(Tag, [u32; 4]),
    Atom(Tag, u32),
    Const(u32, Ls),
    Lit(Num),
    Plus(Num, u32),
    Word(Word),
    Var(u32),
    Bound(u32),
    Only(T),
    OnlyVal(V),
}
#[derive(Clone, Copy, Debug)]
struct Env {
    t: T,
    up: N,
    ls: Ls,
    /// The first environment that extended this one.
    first: N,
}
#[derive(Clone, Copy)]
pub(super) enum Frame {
    Update(T),
    Arg(T),
    /// An eliminator waiting for the target among its operands.
    Elim(Tag, [T; 4]),
    /// A saturated recursor or projection waiting for its last argument.
    Rec(V),
    /// The same as a term in its environment, with that argument. Its other
    /// arguments aren't looked at before this one is known.
    Match(E, N, T),
    /// Discard the result and go on with another.
    Then(T),
    /// Add up a sum to its end, on behalf of the first thunk. The number
    /// found so far is in front of the second.
    Total(T, Num, T),
    /// A fast operation waiting for one of its arguments.
    Fast(u32, Op, [T; 4], u8),
    /// Working out all of `word`, having reached its tail `at`, or the lowest
    /// bit of that.
    Whole { family: u32, word: T, at: T, bit: bool },
}
pub(super) enum State {
    Term(E, N),
    Force(T),
    Return(V),
}
use State::*;

pub(super) const NONE: T = T(u32::MAX);
const PAD: [T; 4] = [NONE; 4];
/// Bound the memory of one declaration, counted in table rows.
const MAX_CELLS: usize = 1 << 26;
const MAX_FRAMES: usize = 1 << 22;
/// The most rows of a table to keep memory for between transactions.
const KEPT_ROWS: usize = 1 << 21;
/// The longest number, in 64-bit words.
const MAX_WORDS: usize = 1 << 14;

#[derive(Clone, Copy)]
pub(super) struct Local {
    /// The domain as a term in the context below this entry.
    pub term: E,
    pub var: u32,
    /// The environment below and including this entry.
    below: N,
    pub env: N,
}

/// The memory of the three longest tables. It is empty between transactions
/// and only spares them from asking the system for the same memory again.
#[derive(Default)]
pub(in super::super) struct Rows { vals: Vec<Val>, thunks: Vec<Thunk>, envs: Vec<Env> }

/// Tables for one transaction.
#[derive(Default)]
pub(super) struct Values {
    vals: Vec<Val>,
    thunks: Vec<Thunk>,
    envs: Vec<Env>,
    /// The environments that extended another after its [Env::first].
    extended: HashMap<(N, T), N>,
    lists: Vec<Vec<u32>>,
    roots: Vec<N>,
    list_ids: HashMap<Vec<u32>, Ls>,
    level_memo: HashMap<(u32, Ls), u32>,
    /// Closed terms don't depend on the environment, so share their work.
    closed: HashMap<(E, Ls), T>,
    /// Open calls, by the environment they are in, from the innermost variable
    /// that they mention. A call only looks up its own variables, and what is
    /// outside of an entry never changes. See section 6 of
    /// `docs/kernel/k1-fast-kernel-design.md`.
    pub open: HashMap<(E, N), T>,
    /// With [Arena::doubts], the calls that were found in another environment than
    /// their first. While they are looked at again, a call goes by all of its environment.
    pub reused: HashSet<(T, E, N, N)>,
    pub whole: bool,
    /// Persistent `whole = true` tables swapped in during `Arena::doubts` rechecks
    /// so millions of rechecks reuse capacity and exact `(e, full_env)` work.
    pub whole_open: HashMap<(E, N), T>,
    pub whole_spelled: HashMap<(E, N, u32), u32>,
    pub spelled_truncated: bool,
    /// Numbers of at least 2^64, each stored once.
    big: Vec<Arc<[u64]>>,
    big_ids: HashMap<Arc<[u64]>, u32>,
    big_words: usize,
    /// The parts a fast operation builds its answers from.
    pub parts: HashMap<u32, fast::Parts>,
    /// How many of those are being worked out, each for the one before.
    pub chain: u32,
    /// Functions that are a fast operation short of some arguments, with the
    /// ones it has.
    short: HashMap<V, (u32, Op, Vec<T>)>,
    /// Words with a bit that isn't known, and what gates give for each pair.
    pub partial: HashSet<T>,
    pub gates: HashMap<T, [T; 4]>,
    keys: HashMap<Key, u32>,
    /// The numbers of terms, by environment and by how many of their variables
    /// are bound inside the term being numbered. One that doesn't mention its
    /// environment is under the empty one.
    pub spelled: HashMap<(E, N, u32), u32>,
    /// Induction hypotheses and corecursive observations as terms over the
    /// eliminator's arguments, by constructor or projection.
    templates: HashMap<u32, Arc<[Option<E>]>>,
    vars: Vec<T>,
    pub ctx: Vec<Local>,
    /// Types so far. Closed terms are under environment 0. An open one is under
    /// the context from the innermost variable that it mentions. That fixes all
    /// variables that it mentions, with their types: no two variables share an
    /// environment, and what is outside of one never changes. See section 6 of
    /// `docs/kernel/k1-fast-kernel-design.md`.
    pub inferred: HashMap<(E, N), T>,
    /// With [Arena::doubts], the full environment where each `inferred` entry
    /// was first computed, so same-environment lookups skip redundant rechecks.
    pub first_inferred: HashMap<(E, N), N>,
    /// With [Arena::doubts], the terms in each context that were looked at again.
    pub rechecked: HashSet<(E, N)>,
    /// Closed functions, with the spelling of a type each was checked at.
    pub checked: HashSet<(E, u32)>,
    pub converted: HashSet<(V, V)>,
    /// Answers so far, by spelling. Without them, terms compared in a failed
    /// attempt would be compared again after unfolding, at every level.
    pub decided: HashMap<(u32, u32), bool>,
    /// Calls whose arguments took too long to compare.
    pub abandoned: HashSet<(u32, u32)>,
    calls: HashMap<T, Option<Head>>,
    val_keys: HashMap<V, u32>,
    pub(super) unfolded: HashMap<T, T>,
    pub(super) stuck_proj: HashSet<T>,
    pub(super) in_vm_eval: bool,
    pub(super) in_vm_recheck: bool,
    pub(super) recheck_same: HashSet<(T, T)>,
    pub(super) recheck_same_vals: HashSet<(V, V)>,
    pub(super) vm_bailed: HashSet<E>,
    pub(super) vm_thunk_bailed: HashSet<T>,
    pub(super) vm_rt: vm::VmRuntime,
}

impl Values {
    pub fn new(Rows { vals, thunks, envs }: Rows) -> Self {
        let mut v = Self { vals, thunks, envs, ..Self::default() };
        v.envs.push(Env { t: NONE, up: N(0), ls: 0, first: N(0) });
        v.lists.push(vec![]);
        v.roots.push(N(0));
        v
    }
    pub fn rows(self) -> Rows {
        fn empty<T>(mut rows: Vec<T>) -> Vec<T> {
            rows.clear();
            rows.shrink_to(KEPT_ROWS);
            rows
        }
        Rows { vals: empty(self.vals), thunks: empty(self.thunks), envs: empty(self.envs) }
    }
    fn room(&self) -> Result<()> {
        if self.vals.len() + self.thunks.len() + self.envs.len() + self.keys.len() + self.big_words > MAX_CELLS {
            return Err(Error::Overflow);
        }
        Ok(())
    }
    pub fn val(&self, v: V) -> Val { self.vals[v.0 as usize] }
    pub fn levels(&self, ls: Ls) -> &[u32] { &self.lists[ls as usize] }
    pub(super) fn thunk_src(&self, t: T) -> Src { self.thunks[t.0 as usize].src }
    pub(super) fn env_ls(&self, n: N) -> Ls { self.envs[n.0 as usize].ls }

    pub(super) fn fresh_thunk_from_src(&mut self, src: Src) -> Result<T> { self.thunk(src, None) }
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
    pub fn number(&mut self, n: Vec<u64>) -> Result<Num> {
        match n[..] {
            [] => return Ok(ZERO),
            [n] => return Ok(Num::Small(n)),
            _ => {}
        }
        if n.len() > MAX_WORDS { return Err(Error::Overflow); }
        if let Some(&i) = self.big_ids.get(&n[..]) { return Ok(Num::Big(i)); }
        self.big_words += n.len();
        self.room()?;
        let (i, n) = (word(self.big.len())?, Arc::<[u64]>::from(n));
        self.big_ids.insert(n.clone(), i);
        self.big.push(n);
        Ok(Num::Big(i))
    }
    pub fn number_slice(&mut self, mut n: &[u64]) -> Result<Num> {
        while let [rest @ .., 0] = n {
            n = rest;
        }
        match *n {
            [] => return Ok(ZERO),
            [w] => return Ok(Num::Small(w)),
            _ => {}
        }
        if n.len() > MAX_WORDS { return Err(Error::Overflow); }
        if let Some(&i) = self.big_ids.get(n) { return Ok(Num::Big(i)); }
        self.big_words += n.len();
        self.room()?;
        let (i, arc) = (word(self.big.len())?, Arc::<[u64]>::from(n));
        self.big_ids.insert(arc.clone(), i);
        self.big.push(arc);
        Ok(Num::Big(i))
    }
    pub(super) fn number_from_vm_heap(&mut self, off: usize) -> Result<Num> {
        let len = self.vm_rt.heap[off] as usize;
        let mut n = &self.vm_rt.heap[off + 1..off + 1 + len];
        while let [rest @ .., 0] = n {
            n = rest;
        }
        match *n {
            [] => return Ok(ZERO),
            [w] => return Ok(Num::Small(w)),
            _ => {}
        }
        if n.len() > MAX_WORDS { return Err(Error::Overflow); }
        if let Some(&i) = self.big_ids.get(n) { return Ok(Num::Big(i)); }
        let words_len = n.len();
        if self.vals.len() + self.thunks.len() + self.envs.len() + self.keys.len() + self.big_words + words_len > MAX_CELLS {
            return Err(Error::Overflow);
        }
        self.big_words += words_len;
        let (i, arc) = (word(self.big.len())?, Arc::<[u64]>::from(n));
        self.big_ids.insert(arc.clone(), i);
        self.big.push(arc);
        Ok(Num::Big(i))
    }
    pub fn words(&self, n: Num) -> Vec<u64> {
        match n {
            ZERO => vec![],
            Num::Small(n) => vec![n],
            Num::Big(i) => self.big[i as usize].to_vec(),
        }
    }
    /// A number value: its known successors, then what they are applied to.
    pub fn split(&self, v: V) -> Option<(Num, Option<T>)> {
        match self.val(v) {
            Val::Atom(Zero, _) => Some((ZERO, None)),
            Val::Lit(n) => Some((n, None)),
            Val::Plus(n, x) => Some((n, Some(x))),
            _ => None,
        }
    }
    /// The inverse of `split`, as a delayed term.
    pub fn joined(&mut self, n: Num, rest: Option<T>) -> Result<T> {
        match rest {
            Some(x) if n == ZERO => Ok(x),
            Some(x) => self.done(Val::Plus(n, x)),
            None => self.done(Val::Lit(n)),
        }
    }
    pub fn done(&mut self, v: Val) -> Result<T> {
        let v = self.value(v)?;
        self.settled(v)
    }
    /// A value as a delayed term.
    pub fn settled(&mut self, v: V) -> Result<T> { self.thunk(Src::Done, Some(v)) }
    /// Swap in an equal value.
    pub fn replace(&mut self, t: T, v: V) { self.thunks[t.0 as usize].val = Some(v); }
    pub fn known(&self, t: T) -> Option<V> { self.thunks[t.0 as usize].val }
    /// Record a value found through an unfolded copy.
    pub fn settle(&mut self, t: T, v: V) { self.thunks[t.0 as usize].val.get_or_insert(v); }
    pub(super) fn has_closed(&self, e: E, ls: Ls) -> bool { self.closed.contains_key(&(e, ls)) }
    /// Look up an already-evaluated closed term `(e, ls)` in the transaction cache.
    pub(super) fn closed_known(&self, e: E, ls: Ls) -> Option<T> {
        let &t = self.closed.get(&(e, ls))?;
        self.known(t).is_some().then_some(t)
    }
    /// Record an evaluated closed term `(e, ls) -> v` in the transaction cache.
    pub(super) fn settle_closed(&mut self, e: E, ls: Ls, v: V) -> Result<()> {
        if let Some(&t) = self.closed.get(&(e, ls)) {
            self.settle(t, v);
            return Ok(());
        }
        let root = self.root(ls);
        let t = self.thunk(Src::Term(e, root), Some(v))?;
        self.closed.insert((e, ls), t);
        Ok(())
    }
    /// Delay a former whose operands are already delayed.
    pub fn node(&mut self, tag: Tag, xs: &[T]) -> Result<T> {
        let mut row = PAD;
        row[..xs.len()].copy_from_slice(xs);
        self.thunk(Src::Node(tag, row), None)
    }
    pub fn apply(&mut self, f: T, x: T) -> Result<T> { self.node(App, &[f, x]) }
    pub fn root(&self, ls: Ls) -> N { self.roots[ls as usize] }
    /// The environment that adds an entry to another. A function called twice
    /// with the same arguments gets the same one, and so shares what its body
    /// evaluates to.
    pub fn extend(&mut self, up: N, t: T) -> Result<N> {
        let Env { ls, first, .. } = self.envs[up.0 as usize];
        if first != N(0) {
            if self.envs[first.0 as usize].t == t { return Ok(first); }
            if let Some(&n) = self.extended.get(&(up, t)) { return Ok(n); }
        }
        self.room()?;
        let n = N(word(self.envs.len())?);
        self.envs.push(Env { t, up, ls, first: N(0) });
        if first == N(0) { self.envs[up.0 as usize].first = n; } else { self.extended.insert((up, t), n); }
        Ok(n)
    }
    /// An environment without its innermost `i` entries.
    fn outside(&self, mut n: N, i: u32) -> Result<N> {
        for _ in 0..i {
            let e = self.envs[n.0 as usize];
            if e.t == NONE { return Err(Error::Unbound(i)); }
            n = e.up;
        }
        Ok(n)
    }
    pub(super) fn lookup(&self, mut n: N, mut i: u32) -> Result<T> {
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
    /// The context from its variable `i` outwards.
    pub fn env_from(&self, i: u32) -> Result<N> {
        self.ctx.iter().nth_back(i as usize).map(|l| l.env).ok_or(Error::Unbound(i))
    }
    fn list(&mut self, ls: Vec<u32>) -> Result<Ls> {
        if ls.is_empty() { return Ok(0); }
        if let Some(&i) = self.list_ids.get(&ls) { return Ok(i); }
        let i = word(self.lists.len())?;
        self.list_ids.insert(ls.clone(), i);
        self.lists.push(ls);
        self.room()?;
        self.envs.push(Env { t: NONE, up: N(0), ls: i, first: N(0) });
        self.roots.push(N(word(self.envs.len() - 1)?));
        Ok(i)
    }
    /// The argument of an application with this many after it.
    pub fn argument(&self, mut v: V, after: usize) -> Option<T> {
        for _ in 0..after {
            let Val::App { f, .. } = self.val(v) else { return None };
            v = f;
        }
        match self.val(v) { Val::App { x, .. } => Some(x), _ => None }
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
    fn parts(&self, e: E, tag: Tag) -> Option<[E; 4]> {
        let n = self.node(e);
        (n.tag == tag).then(|| n.operands.map(E))
    }
    fn is_var(&self, e: E, i: u32) -> bool {
        self.parts(e, Var).is_some_and(|[x, ..]| x.0 == i)
    }
    // Recognize the step of addition: λ _ ih. Succ ih.
    pub(super) fn succ_step(&self, step: E) -> bool {
        self.parts(step, Lam)
            .and_then(|[_, ih, ..]| self.parts(ih, Lam))
            .and_then(|[_, body, ..]| self.parts(body, Succ))
            .is_some_and(|[x, ..]| self.is_var(x, 0))
    }
    // Recognize the definition of addition: λ x y. ElimNat _ y (λ _ ih. Succ ih) x.
    fn is_add_def(&self, id: u32) -> bool {
        let Some(entry) = self.prefix.get(id as usize) else { return false };
        let Some(body) = entry.body else { return false };
        if entry.params != 0 { return false; }
        let lam = |e| self.parts(e, Lam).map(|[_, b, ..]| b);
        lam(body)
            .and_then(lam)
            .and_then(|e| self.parts(e, ElimNat))
            .is_some_and(|[_, base, step, target]| {
                self.is_var(base, 0) && self.succ_step(step) && self.is_var(target, 1)
            })
    }
    // Recognize a step that adds a loop-invariant term on every iteration:
    //   λ _ ih. add c ih   or   λ _ ih. ElimNat _ ih (λ _ ih'. Succ ih') c
    // where `add` is syntactic addition and `c` mentions neither binder.
    pub(super) fn add_step(&self, step: E) -> Option<E> {
        let lam = |e| self.parts(e, Lam).map(|[_, body, ..]| body);
        let body = lam(step).and_then(lam)?;
        let c = if let Some([_, base, inner, target]) = self.parts(body, ElimNat) {
            (self.is_var(base, 0) && self.succ_step(inner)).then_some(target)?
        } else {
            let [f, ih, ..] = self.parts(body, App)?;
            if !self.is_var(ih, 0) { return None; }
            let [g, c, ..] = self.parts(f, App)?;
            let n = self.node(g);
            if n.tag != Const || !self.arguments(n).is_empty() || !self.is_add_def(n.operands[0]) {
                return None;
            }
            c
        };
        (self.node(c).free & 0b11 == 0).then_some(c)
    }
    // Recognize a paired countdown, used by subtraction and comparisons:
    //   λ k ih m. ElimNat M z (λ j _. ih j) m
    // While both numbers are positive only `ih j` survives, whatever the
    // base z is. No unfolding or conversion.
    pub(super) fn paired_step(&self, step: E) -> bool {
        let lam = |e| self.parts(e, Lam).map(|[_, body, ..]| body);
        lam(step).and_then(lam).and_then(lam)
            .and_then(|body| self.parts(body, ElimNat))
            .filter(|&[.., arg]| self.is_var(arg, 0))
            .and_then(|[_, _, next, _]| lam(next).and_then(lam))
            .and_then(|result| self.parts(result, App))
            .is_some_and(|[f, x, ..]| self.is_var(f, 3) && self.is_var(x, 1))
    }
}

impl Checker<'_> {
    /// A distant entry costs more than a near one.
    fn entry(&mut self, n: N, i: u32) -> Result<T> {
        self.f.charge(i as usize / 16)?;
        self.vm.lookup(n, i)
    }
    pub(super) fn level_in(&mut self, l: u32, ls: Ls) -> Result<u32> {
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
        if n.tag != App { return self.vm.thunk(Src::Term(e, env), None); }
        // A call is worked out once, also below variables that it doesn't mention.
        let i = if self.vm.whole { 0 } else { n.innermost() };
        self.f.charge(i as usize / 16)?;
        let place = (e, self.vm.outside(env, i)?);
        if let Some(&t) = self.vm.open.get(&place) {
            if self.db.doubts.is_some() && let Src::Term(_, first) = self.vm.thunks[t.0 as usize].src && first != env {
                self.vm.reused.insert((t, e, first, env));
            }
            return Ok(t);
        }
        let t = self.vm.thunk(Src::Term(e, env), None)?;
        self.vm.open.insert(place, t);
        Ok(t)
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
            None => {
                if let Some(v) = self.try_vm_force(t, false)? {
                    return Ok(v);
                }
                self.run(Force(t), vec![])
            }
        }
    }

    /// Force a term and sum any chained `Val::Plus` / `Succ` layers into a single literal.
    pub(super) fn force_nat(&mut self, t: T) -> Result<V> {
        if self.vm.known(t).is_none()
            && let Some(v) = self.try_vm_force(t, true)?
        {
            return Ok(v);
        }
        self.run(Force(t), vec![Frame::Total(t, ZERO, t)])
    }

    /// Whether a delayed term is written as a hole or a call of one.
    pub(super) fn written_hole(&mut self, t: T) -> Result<bool> {
        let mut at = t;
        loop {
            self.f.tick()?;
            at = match self.vm.thunks[at.0 as usize] {
                Thunk { src: Src::Term(mut e, env), .. } => {
                    while self.db.node(e).tag == App { e = E(self.db.node(e).operands[0]); }
                    let n = self.db.node(e);
                    if n.tag != Var { return Ok(false); }
                    self.entry(env, n.operands[0])?
                }
                Thunk { src: Src::Node(App, [f, ..]), .. } => f,
                Thunk { val: Some(v), .. } => return Ok(self.is_hole(v)),
                _ => return Ok(false),
            };
        }
    }

    /// Read a delayed term as a constant or `ElimNat` and its arguments. This
    /// applies functions written out in place, and evaluates nothing.
    pub(super) fn as_head(&mut self, t: T) -> Result<Option<Head>> {
        if let Some(c) = self.vm.calls.get(&t) { return Ok(c.clone()); }
        // The next argument is last.
        let (mut at, mut args) = (t, vec![]);
        let head = 'found: loop {
            self.f.tick()?;
            let Thunk { src, val, .. } = self.vm.thunks[at.0 as usize];
            let (mut e, mut env) = match src {
                Src::Term(e, env) => (e, env),
                Src::Node(App, [f, x, ..]) => { args.push(x); at = f; continue }
                Src::Node(ElimNat, xs) => {
                    args.reverse();
                    break 'found Some(Head::ElimNat(xs, args.into()));
                }
                Src::Done => match val.map(|v| (v, self.vm.val(v))) {
                    Some((_, Val::Const(id, ls))) => {
                        args.reverse();
                        break 'found Some(Head::Const(Call { id, ls, args: args.into() }));
                    }
                    Some((_, Val::Node(ElimNat, xs))) => {
                        args.reverse();
                        break 'found Some(Head::ElimNat(xs, args.into()));
                    }
                    Some((mut v, Val::App { .. })) => {
                        while let Val::App { f, x, .. } = self.vm.val(v) {
                            self.f.tick()?;
                            args.push(x);
                            v = f;
                        }
                        match self.vm.val(v) {
                            Val::Const(id, ls) => {
                                args.reverse();
                                break 'found Some(Head::Const(Call { id, ls, args: args.into() }));
                            }
                            Val::Node(ElimNat, xs) => {
                                args.reverse();
                                break 'found Some(Head::ElimNat(xs, args.into()));
                            }
                            _ => break 'found None,
                        }
                    }
                    Some((v, Val::Bind { tag: Lam, body, env, .. })) if !self.vm.short.contains_key(&v) => {
                        let Some(x) = args.pop() else { break 'found None };
                        (body, self.vm.extend(env, x)?)
                    }
                    _ => break 'found None,
                },
                _ => break 'found None,
            };
            loop {
                self.f.tick()?;
                let n = self.db.node(e);
                let [a, b, c, d] = n.operands.map(E);
                match n.tag {
                    Var => { at = self.entry(env, a.0)?; continue 'found }
                    App => { args.push(self.delay(b, env)?); e = a }
                    Lam => {
                        let Some(x) = args.pop() else { break 'found None };
                        env = self.vm.extend(env, x)?;
                        e = b;
                    }
                    Const => {
                        let levels = self.db.arguments(n).to_vec();
                        let ls = if levels.is_empty() { 0 } else { self.list_in(levels, self.vm.envs[env.0 as usize].ls)? };
                        args.reverse();
                        break 'found Some(Head::Const(Call { id: a.0, ls, args: args.into() }));
                    }
                    ElimNat => {
                        let xs = [
                            self.delay(a, env)?,
                            self.delay(b, env)?,
                            self.delay(c, env)?,
                            self.delay(d, env)?,
                        ];
                        args.reverse();
                        break 'found Some(Head::ElimNat(xs, args.into()));
                    }
                    _ => break 'found None,
                }
            }
        };
        self.vm.calls.insert(t, head.clone());
        Ok(head)
    }
    /// Read a delayed term as a constant and its arguments.
    pub(super) fn as_applied(&mut self, t: T) -> Result<Option<Call>> {
        Ok(match self.as_head(t)? {
            Some(Head::Const(c)) => Some(c),
            _ => None,
        })
    }
    /// The body of a definition applied to the arguments of this call.
    pub(super) fn unfold(&mut self, t: T, call: &Call) -> Result<Option<T>> {
        if self.db.fast.contains_key(&call.id) { return Ok(None); }
        if let Some(&u) = self.vm.unfolded.get(&t) { return Ok(Some(u)); }
        self.count_opened(call.id);
        self.f.charge(call.args.len() + 1)?;
        let entry = &self.db.prefix[call.id as usize];
        let (params, body) = (entry.params, entry.body.ok_or(Error::InvalidBlock)?);
        if self.vm.lists[call.ls as usize].len() != usize::from(params) { return Err(Error::Level); }
        let mut u = self.delay(body, self.vm.root(call.ls))?;
        for &x in &*call.args { u = self.vm.apply(u, x)?; }
        self.vm.unfolded.insert(t, u);
        Ok(Some(u))
    }

    pub(super) fn run(&mut self, mut state: State, mut stack: Vec<Frame>) -> Result<V> {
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
                    Some(Frame::Total(t, n, rest)) => self.add_up(t, n, rest, v, &mut stack)?,
                    Some(Frame::Fast(id, op, xs, i)) => self.fire_fast(id, op, xs, i, v, &mut stack)?,
                    Some(frame @ Frame::Whole { .. }) => self.walk(frame, v, &mut stack)?,
                    Some(Frame::Elim(tag, xs)) => self.fire(tag, xs, v, &mut stack)?,
                    Some(Frame::Rec(app)) => match self.iota_value(app, v, &mut stack)? {
                        Some(next) => next,
                        None => Return(app),
                    },
                    Some(Frame::Match(e, env, t)) => self.choose(e, env, t, v, &mut stack)?,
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
            App => self.enter_call(e, env, stack)?,
            Lam if let Some(&Frame::Arg(x)) = stack.last() => {
                stack.pop();
                Term(b, self.vm.extend(env, x)?)
            }
            Lam | Pi | Sigma => {
                let dom = self.delay(a, env)?;
                Return(self.vm.value(Val::Bind { tag: n.tag, dom, body: b, env })?)
            }
            Const if let Some(&op) = self.db.fast.get(&a.0) => { self.count_opened(a.0); self.start_fast(a.0, op, stack)? }
            Const => {
                let entry = self.db.prefix.get(a.0 as usize).ok_or(Error::Unknown(a.0))?;
                let (params, body) = (entry.params, entry.body);
                let args = self.db.arguments(n);
                if args.len() != usize::from(params) { return Err(Error::Level); }
                let ls = if args.is_empty() { 0 } else { self.list_in(args.to_vec(), ls)? };
                match body {
                    Some(body) => { self.count_opened(a.0); Term(body, self.vm.root(ls)) }
                    None => Return(self.vm.value(Val::Const(a.0, ls))?),
                }
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                let l = self.level_in(a.0, ls)?;
                Return(self.vm.value(Val::Atom(n.tag, LevelId(l)))?)
            }
            Nat | Zero => Return(self.vm.value(Val::Atom(n.tag, LevelId(0)))?),
            NatLit => Return(self.vm.value(Val::Lit(Num::Small(wide(a.0, b.0))))?),
            NatBig => Return(self.big_value(n)?),
            tag => {
                let mut xs = PAD;
                for (x, &i) in xs.iter_mut().zip(&n.operands[..tag.arity()]) {
                    *x = self.delay(E(i), env)?;
                }
                self.eliminate(tag, xs, stack)?
            }
        })
    }

    /// The head of a call and how many arguments it has.
    fn call_of(&self, mut e: E) -> (Node, usize) {
        let (mut n, mut args) = (self.db.node(e), 0);
        while n.tag == App {
            (e, args) = (E(n.operands[0]), args + 1);
            n = self.db.node(e);
        }
        (n, args)
    }
    /// A call without its last arguments, this many of them.
    fn before(&self, mut e: E, after: usize) -> E {
        for _ in 0..after { e = E(self.db.node(e).operands[0]); }
        e
    }
    /// The only argument that a recursor or projection demands.
    pub(super) fn target_of(&self, id: u32) -> Option<usize> {
        match self.db.kinds.get(&id)? {
            Kind::Rec { prefix, indices, .. } => Some(prefix + indices),
            Kind::StructProj { params: target, .. } | Kind::Proj { target, .. } => Some(*target),
            _ => None,
        }
    }

    fn enter_call(&mut self, mut e: E, env: N, stack: &mut Vec<Frame>) -> Result<State> {
        let (head, args) = self.call_of(e);
        self.f.charge(args)?;
        let target = if head.tag == Const { self.target_of(head.operands[0]) } else { None };
        for left in (0..args).rev() {
            let n = self.db.node(e);
            let x = self.delay(E(n.operands[1]), env)?;
            if target == Some(left) {
                stack.push(Frame::Match(e, env, x));
                return Ok(Force(x));
            }
            stack.push(Frame::Arg(x));
            e = E(n.operands[0]);
            // Put a long match that mentions no variables together once.
            if left >= 4 && target.is_some_and(|t| left <= t) && self.db.node(e).loose_bvars == 0 {
                return Ok(Force(self.delay(e, env)?));
            }
        }
        Ok(Term(e, env))
    }

    /// Go on with the arm of a match that the target `v` takes, or with the
    /// field that is projected.
    fn choose(&mut self, e: E, env: N, t: T, v: V, stack: &mut Vec<Frame>) -> Result<State> {
        let target = self.open(v)?;
        let made = match self.vm.val(target) { Val::App { head, .. } => head, _ => target };
        let (head, n) = self.call_of(e);
        let id = head.operands[0];
        if let Val::Const(made, _) = self.vm.val(made) {
            let values = self.vm.spine(target).1;
            self.f.charge(n + values.len())?;
            match (self.db.kinds.get(&id), self.db.kinds.get(&made)) {
                (Some(&Kind::StructProj { ctor, params, field }), _) if ctor == made =>
                    return Ok(Force(*values.get(params + field).ok_or(Error::InvalidBlock)?)),
                (Some(&Kind::Rec { params, prefix, .. }), Some(&Kind::Ctor { rec, minor, ref fields }))
                    if rec == id && values.len() == params + fields.len() =>
                {
                    let recursive = fields.iter().any(|f| matches!(f, FieldDecl::Rec { .. }));
                    if recursive {
                        let ls = self.db.arguments(head).to_vec();
                        let ls = self.list_in(ls, self.vm.envs[env.0 as usize].ls)?;
                        let (mut at, mut xs) = (self.before(e, n - prefix), vec![NONE; prefix]);
                        for x in xs.iter_mut().rev() {
                            let n = self.db.node(at);
                            *x = self.delay(E(n.operands[1]), env)?;
                            at = E(n.operands[0]);
                        }
                        self.hypotheses(made, ls, &xs, &values[params..], stack)?;
                    }
                    stack.extend(values[params..].iter().rev().map(|&x| Frame::Arg(x)));
                    let arm = E(self.db.node(self.before(e, n - 1 - minor)).operands[1]);
                    return Ok(if self.db.node(arm).tag == Lam { Term(arm, env) } else { Force(self.delay(arm, env)?) });
                }
                _ => {}
            }
        }
        // Stuck, or a corecursor. Write the call out as a value.
        let mut xs = vec![t];
        let mut at = E(self.db.node(e).operands[0]);
        for _ in 1..n {
            let n = self.db.node(at);
            xs.push(self.delay(E(n.operands[1]), env)?);
            at = E(n.operands[0]);
        }
        let ls = self.db.arguments(head).to_vec();
        let ls = self.list_in(ls, self.vm.envs[env.0 as usize].ls)?;
        let head = self.vm.value(Val::Const(id, ls))?;
        let mut app = head;
        for (i, &x) in xs.iter().rev().enumerate() {
            app = self.vm.value(Val::App { f: app, x, head, n: i as u32 + 1 })?;
        }
        Ok(self.iota_value(app, v, stack)?.unwrap_or(Return(app)))
    }

    /// Put what the recursion gives for the fields of a constructor on the stack.
    fn hypotheses(&mut self, made: u32, ls: Ls, prefix: &[T], fields: &[T], stack: &mut Vec<Frame>) -> Result<()> {
        let templates = self.templates(made)?;
        let env = self.telescope(ls, prefix)?;
        let env = fields.iter().try_fold(env, |env, &x| self.vm.extend(env, x))?;
        for &e in templates.iter().rev().flatten() {
            let ih = self.delay(e, env)?;
            stack.push(Frame::Arg(ih));
        }
        Ok(())
    }

    /// Demand the target of an eliminator. Other formers are values already.
    fn eliminate(&mut self, tag: Tag, xs: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        let target = match tag {
            Fst | Snd | UnsquashEmpty => xs[0],
            J | ElimSquash => xs[2],
            ElimNat => xs[3],
            Succ => return Ok(Return(self.vm.value(Val::Plus(ONE, xs[0]))?)),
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
            (ElimNat, _) if let Some((n, rest)) = self.vm.split(v) => {
                if n == ZERO { return Ok(Force(xs[1])); }
                if let Src::Term(step, step_env) = self.vm.thunks[xs[2].0 as usize].src {
                    // Each step only adds one, so take them all together.
                    if self.db.succ_step(step) {
                        // Add up the first number before going on. Otherwise
                        // doubling a sum over and over walks it every time.
                        if let Some(x) = rest
                            && self.vm.known(x).is_none_or(|v| self.vm.split(v).is_some())
                        {
                            stack.push(Frame::Elim(tag, xs));
                            return self.total(xs[3], stack);
                        }
                        let base = match rest {
                            None => xs[1],
                            Some(x) => self.vm.node(ElimNat, &[xs[0], xs[1], xs[2], x])?,
                        };
                        return Ok(Return(self.sum(n, base)?));
                    }
                    // Each step adds the same known number `m`, so take all `n` steps at once.
                    if let Some(c) = self.db.add_step(step)
                        && let Some(next) = self.fire_add_step(xs, step_env, c, n, rest, stack)?
                    {
                        return Ok(next);
                    }
                    if let Some(&Frame::Arg(y)) = stack.last() && self.db.paired_step(step) {
                        if self.vm.known(y).is_none() {
                            // The step demands it next in any case.
                            stack.push(Frame::Elim(tag, xs));
                            stack.push(Frame::Then(xs[3]));
                            return Ok(Force(y));
                        }
                        // Skip to the end of the shorter.
                        let (n, rest) = self.gathered(xs[3])?.unwrap_or((n, rest));
                        if let Some((m, other)) = self.gathered(y)? && m != ZERO {
                            let k = if self.compare(n, m)?.is_lt() { n } else { m };
                            let (n, m) = (self.minus(n, k)?, self.minus(m, k)?);
                            let (x, y) = (self.vm.joined(n, rest)?, self.vm.joined(m, other)?);
                            stack.pop();
                            stack.push(Frame::Arg(y));
                            return self.eliminate(tag, [xs[0], xs[1], xs[2], x], stack);
                        }
                    }
                }
                match n {
                    Num::Small(k) if k >= 64 => {
                        self.db.unary_nat_steps += 1;
                        self.db.unary_nat_max_lit = self.db.unary_nat_max_lit.max(k);
                    }
                    Num::Big(_) => {
                        self.db.unary_nat_steps += 1;
                        self.db.unary_nat_max_lit = u64::MAX;
                    }
                    _ => {}
                }
                let n = self.minus(n, ONE)?;
                self.vm.joined(n, rest)?
            }
            // Stuck. The target is remembered, so this costs nothing again.
            _ => return Ok(Return(self.vm.value(Val::Node(tag, xs))?)),
        };
        let ih = self.vm.node(ElimNat, &[xs[0], xs[1], xs[2], pred])?;
        stack.push(Frame::Arg(ih));
        stack.push(Frame::Arg(pred));
        Ok(Force(xs[2]))
    }
    /// Collapse `n` steps of `λ _ ih. add c ih` when `c` evaluates to a known numeral `m`.
    fn fire_add_step(
        &mut self, xs: [T; 4], step_env: N, c: E, n: Num, rest: Option<T>, stack: &mut Vec<Frame>,
    ) -> Result<Option<State>> {
        let cn = self.db.node(c);
        let addend = match cn.tag {
            Zero => Some(ZERO),
            NatLit => Some(Num::Small(wide(cn.operands[0], cn.operands[1]))),
            NatBig => {
                self.f.charge(self.db.arguments(cn).len())?;
                Some(self.vm.number(self.db.words(cn))?)
            }
            _ => {
                let ct = if cn.tag == Var {
                    match cn.operands[0].checked_sub(2) {
                        Some(i) => Some(self.entry(step_env, i)?),
                        None => None,
                    }
                } else if cn.loose_bvars == 0 {
                    let ls = self.vm.envs[step_env.0 as usize].ls;
                    Some(self.delay(c, self.vm.root(ls))?)
                } else {
                    None
                };
                if let Some(ct) = ct {
                    let cv = match self.vm.known(ct) {
                        Some(cv) if !matches!(self.vm.val(cv), Val::Plus(_, inner) if self.vm.known(inner).is_none_or(|v| self.vm.split(v).is_some())) => cv,
                        _ => {
                            stack.push(Frame::Elim(ElimNat, xs));
                            stack.push(Frame::Then(xs[3]));
                            return self.total(ct, stack).map(Some);
                        }
                    };
                    match self.vm.split(cv) {
                        Some((m, None)) => Some(m),
                        _ => None,
                    }
                } else {
                    None
                }
            }
        };
        let Some(m) = addend else { return Ok(None) };
        if let Some(x) = rest
            && self.vm.known(x).is_none_or(|v| self.vm.split(v).is_some())
        {
            stack.push(Frame::Elim(ElimNat, xs));
            return self.total(xs[3], stack).map(Some);
        }
        let base = match rest {
            None => xs[1],
            Some(x) => self.vm.node(ElimNat, &[xs[0], xs[1], xs[2], x])?,
        };
        if m == ZERO { return Ok(Some(Force(base))); }
        let delta = self.times(n, m)?;
        Ok(Some(Return(self.sum(delta, base)?)))
    }

    /// A number as far as it is worked out: how many successors, and of what.
    /// The sum is remembered. In `range(256)` each number is one more than the
    /// one before, so otherwise a comparison counts down one by one, every time.
    fn gathered(&mut self, x: T) -> Result<Option<(Num, Option<T>)>> {
        let split = |vm: &Values, x| vm.known(x).and_then(|v| vm.split(v));
        let Some((first, mut rest)) = split(&self.vm, x) else { return Ok(None) };
        let mut n = first;
        while let Some(y) = rest && let Some((m, next)) = split(&self.vm, y) {
            self.f.tick()?;
            (n, rest) = (self.plus(n, m)?, next);
        }
        if n != first {
            let sum = self.vm.value(match rest { Some(y) => Val::Plus(n, y), None => Val::Lit(n) })?;
            self.vm.replace(x, sum);
        }
        Ok(Some((n, rest)))
    }

    /// Arithmetic on large numbers pays by size before computing.
    fn big(&mut self, a: Num, b: Num, product: bool) -> Result<(Vec<u64>, Vec<u64>)> {
        let (a, b) = (self.vm.words(a), self.vm.words(b));
        if a.len() + b.len() > MAX_WORDS + 1 { return Err(Error::Overflow); }
        self.f.charge(if product { a.len() * b.len() } else { a.len() + b.len() })?;
        Ok((a, b))
    }
    fn big_value(&mut self, n: Node) -> Result<V> {
        self.f.charge(self.db.arguments(n).len())?;
        let n = self.vm.number(self.db.words(n))?;
        self.vm.value(Val::Lit(n))
    }
    pub(super) fn compare(&mut self, a: Num, b: Num) -> Result<std::cmp::Ordering> {
        if let (Num::Small(a), Num::Small(b)) = (a, b) { return Ok(a.cmp(&b)); }
        let (a, b) = self.big(a, b, false)?;
        Ok(crate::nat::cmp(&a, &b))
    }
    fn plus(&mut self, a: Num, b: Num) -> Result<Num> {
        if let (Num::Small(a), Num::Small(b)) = (a, b) && let Some(n) = a.checked_add(b) {
            return Ok(Num::Small(n));
        }
        let (a, b) = self.big(a, b, false)?;
        self.vm.number(crate::nat::add(&a, &b))
    }
    /// `b` is at most `a`.
    pub(super) fn minus(&mut self, a: Num, b: Num) -> Result<Num> {
        if let (Num::Small(a), Num::Small(b)) = (a, b) {
            return a.checked_sub(b).map(Num::Small).ok_or(Error::InvalidBlock);
        }
        let (a, b) = self.big(a, b, false)?;
        self.vm.number(crate::nat::sub(&a, &b).ok_or(Error::InvalidBlock)?)
    }
    pub(super) fn times(&mut self, a: Num, b: Num) -> Result<Num> {
        if let (Num::Small(a), Num::Small(b)) = (a, b) && let Some(n) = a.checked_mul(b) {
            return Ok(Num::Small(n));
        }
        let (a, b) = self.big(a, b, true)?;
        self.vm.number(crate::nat::mul(&a, &b))
    }
    /// `b` isn't 0.
    pub(super) fn divide(&mut self, a: Num, b: Num) -> Result<(Num, Num)> {
        if let (Num::Small(a), Num::Small(b)) = (a, b) && b != 0 {
            return Ok((Num::Small(a / b), Num::Small(a % b)));
        }
        let (a, b) = self.big(a, b, true)?;
        // Long division multiplies, subtracts and corrects.
        if b.len() > 1 { self.f.charge(3 * a.len() * b.len())?; }
        let (q, r) = crate::nat::divide(&a, &b).ok_or(Error::InvalidBlock)?;
        Ok((self.vm.number(q)?, self.vm.number(r)?))
    }
    /// `2^n` directly by bit placement.
    pub(super) fn pow2(&mut self, n: u64) -> Result<Num> {
        if n < 64 { return Ok(Num::Small(1u64 << n)); }
        let Some(words) = (n / 64).checked_add(1).and_then(|w| usize::try_from(w).ok()).filter(|&w| w <= MAX_WORDS) else {
            return Err(Error::Overflow);
        };
        self.f.charge(words)?;
        let mut out = vec![0; words];
        out[words - 1] = 1u64 << (n % 64);
        self.vm.number(out)
    }
    /// `n + x` without looking into `x`.
    fn sum(&mut self, n: Num, x: T) -> Result<V> {
        let v = match self.vm.known(x).and_then(|v| self.vm.split(v)) {
            Some((m, None)) => Val::Lit(self.plus(n, m)?),
            Some((m, Some(x))) => Val::Plus(self.plus(n, m)?, x),
            None => Val::Plus(n, x),
        };
        self.vm.value(v)
    }

    /// Demand all of a number, not only its first successor.
    fn total(&mut self, x: T, stack: &mut Vec<Frame>) -> Result<State> {
        stack.push(Frame::Total(x, ZERO, x));
        Ok(Force(x))
    }
    fn add_up(&mut self, x: T, n: Num, rest: T, v: V, stack: &mut Vec<Frame>) -> Result<State> {
        let sum = match self.vm.split(v) {
            Some((m, Some(rest))) => {
                stack.push(Frame::Total(x, self.plus(n, m)?, rest));
                return Ok(Force(rest));
            }
            _ if n == ZERO => return Ok(Return(v)),
            Some((m, None)) => Val::Lit(self.plus(n, m)?),
            None => Val::Plus(n, rest),
        };
        // Remember the answer, so that no sum is walked twice.
        let v = self.vm.value(sum)?;
        self.vm.thunks[x.0 as usize].val = Some(v);
        Ok(Return(v))
    }
    /// Without all its arguments it's an ordinary function, but remember
    /// which, so that it's still fast when the rest arrive.
    fn start_fast(&mut self, id: u32, op: Op, stack: &mut Vec<Frame>) -> Result<State> {
        if let Some(xs) = op.take(stack) { return self.fast_step(id, op, xs, 0, stack); }
        let mut e = self.db.prefix[id as usize].body.ok_or(Error::InvalidBlock)?;
        let (mut env, mut xs) = (self.vm.root(0), vec![]);
        loop {
            let Node { tag: Lam, operands: [dom, body, ..], .. } = self.db.node(e) else {
                return Ok(Term(e, env));
            };
            let Some(&Frame::Arg(x)) = stack.last() else {
                let dom = self.delay(E(dom), env)?;
                let v = self.vm.value(Val::Bind { tag: Lam, dom, body: E(body), env })?;
                self.vm.short.insert(v, (id, op, xs));
                return Ok(Return(v));
            };
            stack.pop();
            xs.push(x);
            (e, env) = (E(body), self.vm.extend(env, x)?);
        }
    }
    /// Work out the next argument of a fast operation, or finish.
    fn fast_step(&mut self, id: u32, op: Op, xs: [T; 4], i: u8, stack: &mut Vec<Frame>) -> Result<State> {
        let next = match (op.wants().get(usize::from(i)), op) {
            (Some(&(at, Want::Number)), _) => { stack.push(Frame::Fast(id, op, xs, i)); return self.total(xs[at], stack) }
            (Some(&(at, Want::Word)), Op::Word(family, _)) => {
                stack.push(Frame::Fast(id, op, xs, i));
                return Ok(self.whole(xs[at], family, stack));
            }
            (Some(&(at, _)), _) => Some(xs[at]),
            (None, Op::Word(family, WordOp::Zip)) => self.next_case(family, xs)?,
            (None, _) => None,
        };
        if let Some(t) = next {
            stack.push(Frame::Fast(id, op, xs, i));
            return Ok(Force(t));
        }
        self.finish_fast(id, op, xs, stack)
    }
    fn finish_fast(&mut self, id: u32, op: Op, xs: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        if let Op::Word(family, op) = op {
            return Ok(match self.compute_word(family, op, xs)? {
                Some(v) => Return(v),
                None => self.unfold_fast(id, op.arity(), xs, stack)?,
            });
        }
        let known = |x: T| self.vm.known(x).and_then(|v| self.vm.split(v)).map(|p| p.0).ok_or(Error::InvalidBlock);
        let (a, b) = (known(xs[0])?, known(xs[op.arity() - 1])?);
        self.compute(id, op, a, b, stack)
    }
    fn fire_fast(&mut self, id: u32, op: Op, xs: [T; 4], i: u8, v: V, stack: &mut Vec<Frame>) -> Result<State> {
        let Some(&(_, want)) = op.wants().get(usize::from(i)) else {
            // A case of a gate. `compute_word` checks that it's known.
            return self.fast_step(id, op, xs, i, stack);
        };
        if let Op::Word(family, word) = op {
            if !self.has(want, family, v) { return self.unfold_fast(id, op.arity(), xs, stack); }
            // The definition ignores the rest when there are no bits.
            if i == 0 && self.no_bits(v) { return self.finish_fast(id, Op::Word(family, word), xs, stack); }
            return self.fast_step(id, op, xs, i + 1, stack);
        }
        if op == Op::DivMod && i == 1 && let Some((n, Some(_))) = self.vm.known(xs[0]).and_then(|v| self.vm.split(v)) {
            // The remainder of a stuck number is only compared with `d - 1`,
            // which decides nothing unless that is 0.
            let stuck = n != ZERO && matches!(self.vm.split(v), Some((d, _)) if !matches!(d, Num::Small(0 | 1)));
            return if stuck { self.divide_stuck(id, xs, stack) } else { self.unfold_fast(id, op.arity(), xs, stack) };
        }
        if op == Op::Mul && i == 1 && let Some((n, Some(rest))) = self.vm.known(xs[0]).and_then(|v| self.vm.split(v)) {
            // `mul (n + rest) m` steps `n` times adding `m`, giving `n * m + mul rest m`.
            if n != ZERO && let Some((m, None)) = self.vm.split(v) {
                return self.mul_stuck(id, n, rest, m, xs[1], stack);
            }
            return self.unfold_fast(id, op.arity(), xs, stack);
        }
        match self.vm.split(v) {
            // The definition decides these at once, and may ignore the rest.
            // But it counts down the first number of a product by zero, and
            // the exponent of a power of zero.
            Some((ZERO, None)) if i == 0 || !matches!(op, Op::Mul | Op::Pow) => self.unfold_fast(id, op.arity(), xs, stack),
            Some((_, None)) => self.fast_step(id, op, xs, i + 1, stack),
            Some((n, _)) if matches!(op, Op::DivMod | Op::Mul) && i == 0 && n != ZERO => self.fast_step(id, op, xs, i + 1, stack),
            _ => self.unfold_fast(id, op.arity(), xs, stack),
        }
    }
    /// Collapse `mul (n + rest) m` for stuck `rest` and known `m` in one go.
    fn mul_stuck(&mut self, id: u32, n: Num, rest: T, m: Num, y: T, stack: &mut Vec<Frame>) -> Result<State> {
        if m == ZERO {
            return self.unfold_fast(id, 2, [rest, y, rest, rest], stack);
        }
        let p = self.times(n, m)?;
        let f = self.db.constant(id, &[])?;
        let f = self.delay(f, self.vm.root(0))?;
        let base = self.vm.apply(f, rest)?;
        let base = self.vm.apply(base, y)?;
        Ok(Return(self.vm.value(Val::Plus(p, base))?))
    }
    /// Take one step of `divmod (n + x) d`, where `x` is stuck.
    fn divide_stuck(&mut self, id: u32, xs: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        let mut e = self.db.prefix[id as usize].body.ok_or(Error::InvalidBlock)?;
        let mut env = self.vm.root(0);
        for x in [xs[0], xs[1]] {
            let Node { tag: Lam, operands: [_, body, ..], .. } = self.db.node(e) else { return Err(Error::InvalidBlock) };
            (e, env) = (E(body), self.vm.extend(env, x)?);
        }
        let Node { tag: ElimNat, operands, .. } = self.db.node(e) else { return Err(Error::InvalidBlock) };
        let mut row = [xs[0]; 4];
        for (x, &i) in row.iter_mut().zip(&operands[..3]) { *x = self.delay(E(i), env)?; }
        self.step_once(row, stack)
    }
    /// One step of a division that would go down to a stuck number, and find
    /// every step stuck on the one below. So say that of the next one now.
    /// `justify` checks that a step looks at the last.
    ///
    /// The same term then has two forms: stopped before a step, and after it.
    /// `stepped` leads from one to the other.
    fn step_once(&mut self, mut row: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        let n = self.vm.known(row[3]).and_then(|v| self.vm.split(v));
        let Some((n, rest @ Some(_))) = n else { return Err(Error::InvalidBlock) };
        let n = self.minus(n, ONE)?;
        row[3] = self.vm.joined(n, rest)?;
        let last = self.vm.node(ElimNat, &row)?;
        let v = self.vm.value(Val::Node(ElimNat, row))?;
        self.vm.settle(last, v);
        stack.push(Frame::Arg(last));
        stack.push(Frame::Arg(row[3]));
        Ok(Force(row[2]))
    }
    /// The next form of a division that `step_once` stopped.
    pub(super) fn stepped(&mut self, v: V) -> Result<Option<V>> {
        let Val::Node(ElimNat, row) = self.vm.val(v) else { return Ok(None) };
        let n = self.vm.known(row[3]).and_then(|v| self.vm.split(v));
        if n.is_none_or(|(n, _)| n == ZERO) { return Ok(None); }
        let mut stack = vec![];
        let state = self.step_once(row, &mut stack)?;
        self.run(state, stack).map(Some)
    }
    /// Unfold the definition as usual.
    fn unfold_fast(&mut self, id: u32, arity: usize, xs: [T; 4], stack: &mut Vec<Frame>) -> Result<State> {
        stack.extend(xs[..arity].iter().rev().map(|&x| Frame::Arg(x)));
        let body = self.db.prefix[id as usize].body.ok_or(Error::InvalidBlock)?;
        Ok(Term(body, self.vm.root(0)))
    }

    fn apply_value(&mut self, f: V, x: T, stack: &mut Vec<Frame>) -> Result<State> {
        if let Some((id, op, xs)) = self.vm.short.get(&f) {
            stack.push(Frame::Arg(x));
            stack.extend(xs.iter().rev().map(|&x| Frame::Arg(x)));
            return self.start_fast(*id, *op, stack);
        }
        let (head, n) = match self.vm.val(f) {
            Val::Bind { tag: Lam, body, env, .. } => return Ok(Term(body, self.vm.extend(env, x)?)),
            Val::App { head, n, .. } => (head, n + 1),
            _ => (f, 1),
        };
        let app = self.vm.value(Val::App { f, x, head, n })?;
        let Val::Const(id, _) = self.vm.val(head) else { return Ok(Return(app)) };
        // Only the last argument of a saturated eliminator is demanded.
        if self.target_of(id).is_none_or(|target| n as usize != target + 1) { return Ok(Return(app)); }
        stack.push(Frame::Rec(app));
        Ok(Force(x))
    }

    fn iota_value(&mut self, elim: V, target: V, stack: &mut Vec<Frame>) -> Result<Option<State>> {
        let target = self.open(target)?;
        let head = match self.vm.val(target) {
            Val::App { head, .. } => head,
            _ => target,
        };
        let Val::Const(made, made_ls) = self.vm.val(head) else { return Ok(None) };
        let Val::App { head, n, .. } = self.vm.val(elim) else { return Err(Error::InvalidBlock) };
        let Val::Const(id, ls) = self.vm.val(head) else { return Err(Error::InvalidBlock) };
        let values = self.vm.spine(target).1;
        self.f.charge(n as usize + values.len())?;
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
                    let given = self.vm.spine(elim).1;
                    self.hypotheses(made, ls, &given[..prefix], &values[params..], stack)?;
                }
                stack.extend(values[params..].iter().rev().map(|&x| Frame::Arg(x)));
                Ok(Some(Force(self.vm.argument(elim, n as usize - 1 - minor).ok_or(Error::InvalidBlock)?)))
            }
            _ => Ok(None),
        }
    }
    pub(super) fn telescope(&mut self, ls: Ls, xs: &[T]) -> Result<N> {
        xs.iter().try_fold(self.vm.root(ls), |env, &x| self.vm.extend(env, x))
    }

    /// λ xs. builder (indices xs) (child xs), for each recursive field of a
    /// constructor, or for a recursive projection of a corecursor.
    pub(super) fn templates(&mut self, id: u32) -> Result<Arc<[Option<E>]>> {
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
            self.vm.spelled_truncated = true;
            self.vm.key(Key::Only(t))?
        } else {
            let key = match src {
                Src::Term(e, env) => self.spell_in(e, env, 0)?,
                Src::Node(tag, xs) => self.spell_node(tag, xs)?,
                Src::Done => match val {
                    Some(v) => self.spell_val(v)?,
                    None => self.vm.key(Key::Only(t))?,
                },
            };
            self.f.leave();
            key
        };
        self.vm.thunks[t.0 as usize].key = key;
        Ok(key)
    }
    fn spell_val(&mut self, v: V) -> Result<u32> {
        if let Some(&key) = self.vm.val_keys.get(&v) { return Ok(key); }
        let key = if self.f.enter().is_err() {
            self.vm.spelled_truncated = true;
            self.vm.key(Key::OnlyVal(v))?
        } else {
            let key = match self.vm.val(v) {
                Val::Var(i) => self.vm.key(Key::Var(i))?,
                Val::Const(id, ls) => self.vm.key(Key::Const(id, ls))?,
                Val::App { f, x, .. } => {
                    let xs = [self.spell_val(f)?, self.spell(x)?, 0, 0];
                    self.vm.key(Key::Node(App, xs))?
                }
                Val::Lit(n) => self.vm.key(Key::Lit(n))?,
                Val::Plus(n, x) => { let x = self.spell(x)?; self.vm.key(Key::Plus(n, x))? }
                Val::Word(w) => self.vm.key(Key::Word(w))?,
                Val::Atom(tag, l) => self.vm.key(Key::Atom(tag, l.0))?,
                Val::Node(tag, xs) => self.spell_node(tag, xs)?,
                Val::Bind { tag, dom, body, env } => {
                    let xs = [self.spell(dom)?, self.spell_in(body, env, 1)?, 0, 0];
                    self.vm.key(Key::Node(tag, xs))?
                }
            };
            self.f.leave();
            key
        };
        self.vm.val_keys.insert(v, key);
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
        let place = if n.loose_bvars <= cut { (e, self.vm.root(ls), 0) } else { (e, env, cut) };
        if let Some(&k) = self.vm.spelled.get(&place) { return Ok(k); }
        self.f.tick()?;
        if self.f.enter().is_err() {
            // Unique, and never reused for another occurrence.
            self.vm.spelled_truncated = true;
            let t = self.vm.thunk(Src::Term(e, env), None)?;
            return self.vm.key(Key::Only(t));
        }
        let key = match n.tag {
            Var => Key::Bound(a),
            NatLit => Key::Lit(Num::Small(wide(a, b))),
            NatBig => Key::Lit(self.vm.number(self.db.words(n))?),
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
        self.vm.spelled.insert(place, key);
        Ok(key)
    }

    /// Write a value back as a term in the current context, without
    /// evaluating anything inside it.
    pub(super) fn quote(&mut self, v: V) -> Result<E> { self.quote_root(QuoteTask::Val(v)) }
    pub(super) fn quote_delayed(&mut self, t: T) -> Result<E> { self.quote_root(QuoteTask::Thunk(t)) }

    /// Iterative readback so deep values (such as 4096-byte pages built by the
    /// bytecode VM as `Src::Done` chains) neither overflow the Rust stack nor
    /// trip `Fuel::enter`. Still charges `self.f.tick()` per node and bounds
    /// the worklist by `MAX_FRAMES`.
    fn quote_root(&mut self, root: QuoteTask) -> Result<E> {
        let mut memo: HashMap<T, E> = HashMap::default();
        let mut done: HashMap<(E, N, u32), E> = HashMap::default();
        let mut tasks = vec![root];
        let mut out: Vec<E> = Vec::new();
        while let Some(task) = tasks.pop() {
            if tasks.len() > MAX_FRAMES { return Err(Error::Depth); }
            match task {
                QuoteTask::Thunk(t) => {
                    if let Some(&e) = memo.get(&t) {
                        out.push(e);
                        continue;
                    }
                    self.f.tick()?;
                    tasks.push(QuoteTask::Finish(QuoteFinish::MemoThunk(t)));
                    let Thunk { src, val, .. } = self.vm.thunks[t.0 as usize];
                    match src {
                        Src::Term(e, env) => tasks.push(QuoteTask::Sub(e, env, 0)),
                        Src::Node(tag, xs) => {
                            tasks.push(QuoteTask::Finish(QuoteFinish::Node(tag)));
                            for &x in xs[..tag.arity()].iter().rev() {
                                tasks.push(QuoteTask::Thunk(x));
                            }
                        }
                        Src::Done => tasks.push(QuoteTask::Val(val.ok_or(Error::InvalidBlock)?)),
                    }
                }
                QuoteTask::Val(v) => {
                    self.f.tick()?;
                    match self.vm.val(v) {
                        Val::Var(v) => {
                            // Only context variables may leave the evaluator.
                            let i = self.vm.ctx.binary_search_by_key(&v, |l| l.var).map_err(|_| Error::Unbound(v))?;
                            out.push(self.db.var(word(self.vm.ctx.len() - 1 - i)?)?);
                        }
                        Val::Const(id, ls) => {
                            let args = self.vm.lists[ls as usize].clone();
                            out.push(self.db.push(Const, [id, 0, 0, 0], &args)?);
                        }
                        Val::App { .. } => {
                            let (head, xs) = self.vm.spine(v);
                            tasks.push(QuoteTask::Finish(QuoteFinish::App(xs.len())));
                            for x in xs.into_iter().rev() {
                                tasks.push(QuoteTask::Thunk(x));
                            }
                            tasks.push(QuoteTask::Val(head));
                        }
                        Val::Bind { tag, dom, body, env } => {
                            tasks.push(QuoteTask::Finish(QuoteFinish::Bind(tag)));
                            tasks.push(QuoteTask::Sub(body, env, 1));
                            tasks.push(QuoteTask::Thunk(dom));
                        }
                        Val::Atom(Nat | Zero, _) => {
                            let Val::Atom(tag, _) = self.vm.val(v) else { unreachable!() };
                            out.push(self.db.make(tag, &[])?);
                        }
                        Val::Atom(tag, l) => out.push(self.db.at_level(tag, l)?),
                        Val::Lit(n) => out.push(self.db.number(&self.vm.words(n))?),
                        // Show one successor, and keep the rest as a sum.
                        Val::Plus(n, x) => {
                            tasks.push(QuoteTask::Finish(QuoteFinish::Plus(n)));
                            tasks.push(QuoteTask::Thunk(x));
                        }
                        Val::Node(tag, xs) => {
                            tasks.push(QuoteTask::Finish(QuoteFinish::Node(tag)));
                            for &x in xs[..tag.arity()].iter().rev() {
                                tasks.push(QuoteTask::Thunk(x));
                            }
                        }
                        Val::Word(w) => out.push(self.quote_word(w)?),
                    }
                }
                QuoteTask::Sub(e, env, cut) => {
                    let ls = self.vm.envs[env.0 as usize].ls;
                    let n = self.db.node(e);
                    if ls == 0 && (n.loose_bvars <= cut || env == self.vm.env()) {
                        out.push(e);
                        continue;
                    }
                    if let Some(&r) = done.get(&(e, env, cut)) {
                        out.push(r);
                        continue;
                    }
                    self.f.tick()?;
                    match n.tag {
                        Var if n.operands[0] < cut => {
                            done.insert((e, env, cut), e);
                            out.push(e);
                        }
                        Var => {
                            let t = self.entry(env, n.operands[0] - cut)?;
                            tasks.push(QuoteTask::Finish(QuoteFinish::MemoSub(e, env, cut)));
                            tasks.push(QuoteTask::Finish(QuoteFinish::Shift(cut)));
                            tasks.push(QuoteTask::Thunk(t));
                        }
                        Const => {
                            let args = self.db.arguments(n).to_vec();
                            let args = args.into_iter().map(|l| self.level_in(l, ls)).collect::<Result<Vec<_>>>()?;
                            let r = self.db.push(Const, [n.operands[0], 0, 0, 0], &args)?;
                            done.insert((e, env, cut), r);
                            out.push(r);
                        }
                        Sort | Unit | Triv | Empty | SEmpty => {
                            let l = self.level_in(n.operands[0], ls)?;
                            let r = self.db.at_level(n.tag, LevelId(l))?;
                            done.insert((e, env, cut), r);
                            out.push(r);
                        }
                        tag => {
                            tasks.push(QuoteTask::Finish(QuoteFinish::MemoSub(e, env, cut)));
                            tasks.push(QuoteTask::Finish(QuoteFinish::SubNode(tag, n.operands)));
                            for (i, &x) in n.operands[..tag.arity()].iter().enumerate().rev() {
                                tasks.push(QuoteTask::Sub(E(x), env, cut + tag.binds(i)));
                            }
                        }
                    }
                }
                QuoteTask::Finish(fin) => match fin {
                    QuoteFinish::MemoThunk(t) => {
                        let e = *out.last().ok_or(Error::InvalidBlock)?;
                        memo.insert(t, e);
                    }
                    QuoteFinish::MemoSub(e, env, cut) => {
                        let r = *out.last().ok_or(Error::InvalidBlock)?;
                        done.insert((e, env, cut), r);
                    }
                    QuoteFinish::Node(tag) => {
                        let arity = tag.arity();
                        let start = out.len() - arity;
                        let e = self.db.make(tag, &out[start..])?;
                        out.truncate(start);
                        out.push(e);
                    }
                    QuoteFinish::App(argc) => {
                        let start = out.len() - argc;
                        let mut e = out[start - 1];
                        for &x in &out[start..] {
                            e = self.db.make(App, &[e, x])?;
                        }
                        out.truncate(start - 1);
                        out.push(e);
                    }
                    QuoteFinish::Bind(tag) => {
                        let body = out.pop().ok_or(Error::InvalidBlock)?;
                        let dom = out.pop().ok_or(Error::InvalidBlock)?;
                        out.push(self.db.make(tag, &[dom, body])?);
                    }
                    QuoteFinish::Plus(n) => {
                        let x = out.pop().ok_or(Error::InvalidBlock)?;
                        let n = self.minus(n, ONE)?;
                        let x = if n == ZERO { x } else {
                            let n = self.db.number(&self.vm.words(n))?;
                            self.db.sum(n, x)?
                        };
                        out.push(self.db.make(Succ, &[x])?);
                    }
                    QuoteFinish::Shift(cut) => {
                        let x = out.pop().ok_or(Error::InvalidBlock)?;
                        out.push(self.db.shift_metered(x, cut, 0, &mut self.f)?);
                    }
                    QuoteFinish::SubNode(tag, mut ops) => {
                        let arity = tag.arity();
                        let start = out.len() - arity;
                        for (dst, &src) in ops[..arity].iter_mut().zip(&out[start..]) {
                            *dst = src.0;
                        }
                        out.truncate(start);
                        out.push(self.db.push(tag, ops, &[])?);
                    }
                },
            }
        }
        debug_assert_eq!(out.len(), 1);
        out.pop().ok_or(Error::InvalidBlock)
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
