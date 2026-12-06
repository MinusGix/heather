//! The untrusted evaluator: closed core terms, run with their types erased.
//!
//! The kernel's evaluator is a conversion checker's: it keeps a neutral
//! spelling beside every unfolded call, evaluates the motives eliminators
//! carry, and holds every value it made until the query ends. A tool that
//! only wants a program's *answer* (the optimizer's walks, `heather eval`)
//! pays for all of that and reads none of it. This machine runs the same
//! terms as an interpreter would: types, levels and proofs erased
//! ([`Code`]), call by need as the kernel is, with arena-allocated `Copy`
//! handles for code, thunks and environments so evaluation does zero per-step
//! heap allocation or reference counting.
//!
//! **Nothing here is trusted and nothing the kernel checks depends on it.**
//! A caller either has its answer checked afterwards (the optimizer's plans
//! are replayed by a checked function) or presents it as an evaluation. The
//! machine answers [`Stuck`] where it does not know a form, and a caller
//! falls back to the kernel's evaluator.
//!
//! Numbers are machine words here, where core `Nat` functions are recursors
//! the kernel runs by classifying their folds. The library's arithmetic is
//! named by the caller ([`Prim`], [`Prims`]) and run directly; each named
//! definition is first compared with its own body on small numbers, and one
//! that disagrees is run as written.

use heather_kernel::rc::Rc as Shared;
use heather_kernel::term::{self, GlobalBinding, GlobalCtx, GlobalRef, GlobalVar, Term};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default, Clone, Copy)]
struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0 ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.write_u64(u64::from(i));
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

const SMALL_NATS: u32 = 64;
const UNIT_THUNK: Thunk = Thunk(0);
const COMPACT_THRESHOLD: usize = 2_000_000;

/// Why a run stopped without an answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stuck(pub String);

type Res<T> = Result<T, Stuck>;

fn stuck<T>(why: impl Into<String>) -> Res<T> {
    Err(Stuck(why.into()))
}

/// A value of the wrong form met where `wanted` was read.
fn met<T>(wanted: &str, found: Val) -> Res<T> {
    let found = match found {
        Val::Nat(_) | Val::BigNat(_) => "a number",
        Val::Clo(..) | Val::Ih(_) => "a function",
        Val::Pair(..) => "a pair",
        Val::Inl(_) | Val::Inr(_) => "a sum",
        Val::Sup(..) => "a tree",
        Val::Unit => "a unit or something erased",
    };
    stuck(format!("{wanted} was expected and {found} met"))
}

/// A tree former's eliminator: what its children are, and so what the
/// induction hypothesis reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tree {
    /// `W`: the children are a function of a position.
    Function,
    /// `Wf` and `IWf`: the children are a tuple, read at a `Fin`.
    Tuple,
}

/// A library definition over numbers the machine runs directly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Prim {
    Add,
    /// Truncated at zero.
    Sub,
    Mul,
    Half,
    Twice,
    /// The number's last binary digit.
    LowBit,
    /// Zero where the divisor is.
    Div,
    /// The number itself where the divisor is zero.
    Mod,
    Min,
    Max,
    /// Two-valued: the answers are the definition's own at small numbers.
    Equal,
    LessOrEqual,
    Less,
    /// Two-valued, of one number: whether it is odd.
    Odd,
}

impl Prim {
    fn arity(self) -> usize {
        match self {
            Prim::Half | Prim::Twice | Prim::LowBit | Prim::Odd => 1,
            _ => 2,
        }
    }

    fn two_valued(self) -> bool {
        matches!(self, Prim::Equal | Prim::LessOrEqual | Prim::Less | Prim::Odd)
    }

    fn number(self, a: u128, b: u128) -> Option<u128> {
        match self {
            Prim::Add => a.checked_add(b),
            Prim::Sub => Some(a.saturating_sub(b)),
            Prim::Mul => a.checked_mul(b),
            Prim::Half => Some(a / 2),
            Prim::Twice => a.checked_mul(2),
            Prim::LowBit => Some(a % 2),
            Prim::Div => Some(a.checked_div(b).unwrap_or(0)),
            Prim::Mod => Some(a.checked_rem(b).unwrap_or(a)),
            Prim::Min => Some(a.min(b)),
            Prim::Max => Some(a.max(b)),
            Prim::Equal | Prim::LessOrEqual | Prim::Less | Prim::Odd => None,
        }
    }

    fn holds(self, a: u128, b: u128) -> bool {
        match self {
            Prim::Equal => a == b,
            Prim::LessOrEqual => a <= b,
            Prim::Less => a < b,
            Prim::Odd => a % 2 == 1,
            _ => false,
        }
    }
}

/// The definitions run directly, by position in Ψ.
pub type Prims = HashMap<usize, Prim>;

/// Arena index into [`Machine::code_arena`].
#[derive(Clone, Copy, PartialEq, Eq)]
struct CodeId(u32);

/// An erased term stored contiguously in [`Machine::code_arena`]. Local
/// variables are de Bruijn indices as in core; every binder core has that a
/// value is put for is kept, and nothing else.
#[derive(Clone, Copy)]
enum Code {
    Var(u32),
    Lam(CodeId),
    App(CodeId, CodeId),
    /// A definition of 0 arguments (`at` in Ψ, `link` in `Machine::links`).
    Global0(u32, u32),
    /// A definition of 1 argument (inline, no `code_args` lookup).
    Global1(u32, CodeId, u32),
    /// A definition of 2 arguments (inline, no `code_args` lookup).
    Global2(u32, CodeId, CodeId, u32),
    /// A definition of 3+ arguments stored in `code_args[args_start..+args_len]`.
    GlobalN { at: u32, args_start: u32, args_len: u16, link: u32 },
    /// A primitive arithmetic call (`known` in `Machine::prim_known[known_idx]`:
    /// 0 not asked yet, 1 yes, 2 no).
    Prim1 { prim: Prim, at: u32, a0: CodeId, known_idx: u32 },
    Prim2 { prim: Prim, at: u32, a0: CodeId, a1: CodeId, known_idx: u32 },
    Nat(u64),
    BigNat(u32),
    Succ(CodeId),
    /// `step` under the predecessor and the recursive answer.
    ElimNat { base: CodeId, step: CodeId, scrut: CodeId, owner: u32 },
    Pair(CodeId, CodeId),
    Fst(CodeId),
    Snd(CodeId),
    Inl(CodeId),
    Inr(CodeId),
    /// Each arm under the payload.
    Case { left: CodeId, right: CodeId, scrut: CodeId },
    Sup(CodeId, CodeId),
    /// `step` under the label, the children and the induction hypothesis.
    Elim { tree: Tree, step: CodeId, scrut: CodeId, owner: u32 },
    /// `body` under `bound`.
    Let { bound: CodeId, body: CodeId },
    /// The sealed proof of the theorem at this position of Ψ, run where a
    /// call of the theorem was asked for: noted as opened, then run.
    Opened(u32, CodeId),
    /// `⟨⟩`, and every type, level and proof.
    Unit,
    Stuck(&'static str),
}

/// Cached link target for a [`Code::Global*`] call site.
#[derive(Default, Clone, Copy)]
struct LinkEntry {
    body: Option<CodeId>,
    value: Option<Thunk>,
}

/// Arena index into [`Machine::envs`] (`0` is empty, `i >= 1` is `envs[i - 1]`).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Env(u32);

impl Env {
    const EMPTY: Env = Env(0);
}

#[derive(Clone, Copy)]
struct EnvNode {
    value: Thunk,
    rest: Env,
}

/// A value to its head: components are read when asked for.
#[derive(Clone, Copy)]
enum Val {
    Nat(u64),
    BigNat(u32),
    Clo(CodeId, Env),
    Pair(Thunk, Thunk),
    Inl(Thunk),
    Inr(Thunk),
    Sup(Thunk, Thunk),
    Unit,
    /// An induction hypothesis: index into `Machine::ih_arena`.
    Ih(u32),
}

#[derive(Clone, Copy)]
struct IhCell {
    step: CodeId,
    env: Env,
    children: Thunk,
    tree: Tree,
}

/// A value not yet asked for, computed once (arena handle into [`Machine`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Thunk(u32);

#[derive(Clone, Copy)]
enum State {
    Lazy(CodeId, Env),
    /// Closed global definition (`at` in Ψ) evaluated in empty environment.
    Closed(u32),
    /// An `elim_Nat` at a number: the recursive answer a step is handed.
    NatRec(CodeId, Env, u64),
    /// Rare `elim_Nat` past `u64::MAX`: index into `Machine::nat_rec_big`.
    NatRecBig(u32),
    Busy,
    /// Temporary forwarding pointer written in `old_thunks` during Cheney compaction.
    Forwarded(u32),
    Done(Val),
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(std::mem::size_of::<Thunk>() == 4);
    assert!(std::mem::size_of::<Env>() == 4);
    assert!(std::mem::size_of::<EnvNode>() == 8);
    assert!(std::mem::size_of::<Val>() == 16);
    assert!(std::mem::size_of::<State>() == 24);
    assert!(std::mem::size_of::<Code>() <= 24);
};

/// The stack a run is first asked for, halved while the process cannot have
/// it (an address-space limit counts a stack whole) down to [`LEAST_STACK`].
const STACK: usize = 1 << 30;
const LEAST_STACK: usize = 32 << 20;

/// The stack one level of nesting is allowed for: several times the frames
/// a level takes, since a value dropped at the end unwinds through its
/// components the same way.
const LEVEL: usize = 2048;

/// Pre-allocated `Code::App(Var(1), Var(0))` used by [`Machine::apply`].
const APPLY_CODE_ID: CodeId = CodeId(2);

/// A run over one Ψ: what it erased, and the closed definitions it has
/// evaluated, kept for the reads that follow.
pub struct Machine {
    psi: GlobalCtx,
    prims: Prims,
    code_arena: RefCell<Vec<Code>>,
    code_args: RefCell<Vec<CodeId>>,
    code_big_nats: RefCell<Vec<u128>>,
    links: RefCell<Vec<LinkEntry>>,
    prim_known: RefCell<Vec<u8>>,
    thunks: RefCell<Vec<State>>,
    envs: RefCell<Vec<EnvNode>>,
    next_compact_thunks: Cell<usize>,
    next_compact_envs: Cell<usize>,
    ih_arena: RefCell<Vec<IhCell>>,
    big_nats: RefCell<Vec<u128>>,
    nat_rec_big: RefCell<Vec<(CodeId, Env, u128)>>,
    codes: RefCell<FastMap<usize, CodeId>>,
    closed: RefCell<FastMap<usize, Thunk>>,
    erased: RefCell<FastMap<(usize, usize), CodeId>>,
    /// Terms built while erasing, kept so no address in `erased` is reused.
    kept: RefCell<Vec<Shared<Term>>>,
    /// A two-valued definition's answers, or `None` where it is run as
    /// written; a number-valued one's entry says only whether it is trusted.
    checked: RefCell<FastMap<usize, Option<(Val, Val)>>>,
    written: Cell<bool>,
    steps: Cell<u64>,
    fuel: Cell<u64>,
    depth: Cell<u32>,
    /// The definition entered last, for a stuck run's report.
    last: Cell<usize>,
    /// Past half the nesting allowed: how often each definition was the
    /// last entered as the run nested further.
    deep: RefCell<FastMap<usize, u32>>,
    /// How deep a run nests before it answers [`Stuck`].
    deepest: u32,
    /// The positions of the sealed proofs this run opened, reported to the
    /// caller's thread as the kernel's own openings are
    /// (`heather_kernel::unseal`).
    opened: RefCell<std::collections::BTreeSet<usize>>,
}

fn initial_thunks() -> Vec<State> {
    let mut thunks = Vec::with_capacity(256);
    thunks.push(State::Done(Val::Unit));
    for n in 0..SMALL_NATS {
        thunks.push(State::Done(Val::Nat(u64::from(n))));
    }
    thunks
}

type Job = Box<dyn FnOnce(&mut Machine) + Send>;

/// A machine kept between runs, on a thread of its own with the stack deep
/// recursion needs: what it erased and the closed definitions it evaluated
/// stay for the next run. Its runs must be over one Ψ as it grows: each
/// run's Ψ the one before with bindings added at the end, which is what a
/// forked elaborator defining modules gives. Constants are addressed from
/// the start of Ψ, so what was kept reads the same in the longer one.
pub struct Session {
    jobs: Option<std::sync::mpsc::Sender<Job>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Session {
    /// A session whose runs take at most `fuel` steps each.
    pub fn new(prims: Prims, fuel: u64) -> Result<Session, Stuck> {
        let mut stack = STACK;
        loop {
            let (jobs, queue) = std::sync::mpsc::channel::<Job>();
            let prims = prims.clone();
            let spawned = std::thread::Builder::new().stack_size(stack).spawn(move || {
                let mut code_arena = Vec::with_capacity(256);
                code_arena.push(Code::Var(1));
                code_arena.push(Code::Var(0));
                code_arena.push(Code::App(CodeId(0), CodeId(1)));
                debug_assert_eq!(code_arena.len() - 1, APPLY_CODE_ID.0 as usize);
                let mut machine = Machine {
                    psi: GlobalCtx::new(Vec::new()),
                    prims,
                    code_arena: RefCell::new(code_arena),
                    code_args: RefCell::default(),
                    code_big_nats: RefCell::default(),
                    links: RefCell::default(),
                    prim_known: RefCell::default(),
                    thunks: RefCell::new(initial_thunks()),
                    envs: RefCell::new(Vec::with_capacity(256)),
                    next_compact_thunks: Cell::new(COMPACT_THRESHOLD),
                    next_compact_envs: Cell::new(COMPACT_THRESHOLD),
                    ih_arena: RefCell::default(),
                    big_nats: RefCell::default(),
                    nat_rec_big: RefCell::default(),
                    codes: RefCell::default(),
                    closed: RefCell::default(),
                    erased: RefCell::default(),
                    kept: RefCell::default(),
                    checked: RefCell::default(),
                    written: Cell::new(false),
                    steps: Cell::new(0),
                    fuel: Cell::new(fuel),
                    depth: Cell::new(0),
                    last: Cell::new(usize::MAX),
                    deep: RefCell::default(),
                    deepest: (stack / LEVEL) as u32,
                    opened: RefCell::default(),
                };
                for job in queue {
                    job(&mut machine);
                }
            });
            match spawned {
                Ok(thread) => return Ok(Session { jobs: Some(jobs), thread: Some(thread) }),
                Err(_) if stack > LEAST_STACK => stack /= 2,
                Err(_) => return stuck("no stack for the run"),
            }
        }
    }

    /// `run` on the machine over `psi`. Values do not leave: `run` reads
    /// what it wants out of them.
    pub fn run<R: Send + 'static>(&self, psi: GlobalCtx, run: impl FnOnce(&Machine) -> R + Send + 'static) -> Result<R, Stuck> {
        let (answer, answered) = std::sync::mpsc::channel();
        let job: Job = Box::new(move |machine| {
            machine.maybe_compact_roots(&mut []);
            machine.psi = psi;
            machine.steps.set(0);
            machine.depth.set(0);
            machine.last.set(usize::MAX);
            machine.deep.borrow_mut().clear();
            machine.opened.borrow_mut().clear();
            let out = run(machine);
            let opened: Vec<usize> = std::mem::take(&mut *machine.opened.borrow_mut()).into_iter().collect();
            let _ = answer.send((out, opened));
        });
        let sent = self.jobs.as_ref().is_some_and(|jobs| jobs.send(job).is_ok());
        match sent.then(|| answered.recv().ok()).flatten() {
            Some((out, opened)) => {
                // What the run computed depends on the proofs it opened, as
                // a kernel evaluation that opened them would: whoever reuses
                // a judgment made from the answer must see them.
                heather_kernel::unseal::observe(&opened);
                Ok(out)
            }
            None => stuck("the machine's thread ended"),
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        drop(self.jobs.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// `run` on a machine of its own over `psi`.
pub fn with_machine<R: Send + 'static>(psi: &GlobalCtx, prims: &Prims, fuel: u64, run: impl FnOnce(&Machine) -> R + Send + 'static) -> Result<R, Stuck> {
    Session::new(prims.clone(), fuel)?.run(psi.clone(), run)
}

impl Machine {
    /// Compact the thunk/env arenas when they exceed [`COMPACT_THRESHOLD`],
    /// preserving only `roots` plus cached `closed` / `checked` entries and
    /// updating `roots` in place. Must be called outside any active evaluation
    /// with every live external [`Thunk`] listed in `roots`.
    pub fn maybe_compact_roots(&self, roots: &mut [Thunk]) {
        if self.thunks.borrow().len() <= self.next_compact_thunks.get()
            && self.envs.borrow().len() <= self.next_compact_envs.get()
        {
            return;
        }
        self.compact_with_roots(roots);
        self.next_compact_thunks.set(self.thunks.borrow().len().saturating_mul(2).max(COMPACT_THRESHOLD));
        self.next_compact_envs.set(self.envs.borrow().len().saturating_mul(2).max(COMPACT_THRESHOLD));
    }

    /// Zero-allocation Cheney copying compaction: writes forwarding pointers
    /// directly into `old_thunks` / `old_envs` and scans `new_thunks` /
    /// `new_envs` linearly in place. Reclaims dead intermediate values with
    /// zero auxiliary hash tables or worklists.
    fn compact_with_roots(&self, roots: &mut [Thunk]) {
        const ENV_FORWARDED: Thunk = Thunk(u32::MAX);

        let mut old_thunks = std::mem::replace(&mut *self.thunks.borrow_mut(), initial_thunks());
        let mut old_envs = std::mem::take(&mut *self.envs.borrow_mut());
        let old_ih = std::mem::take(&mut *self.ih_arena.borrow_mut());
        let old_big_nats = std::mem::take(&mut *self.big_nats.borrow_mut());
        let old_nat_rec_big = std::mem::take(&mut *self.nat_rec_big.borrow_mut());

        for link in self.links.borrow_mut().iter_mut() {
            link.value = None;
        }

        let mut new_thunks_guard = self.thunks.borrow_mut();
        let mut new_envs_guard = self.envs.borrow_mut();
        let mut new_ih_guard = self.ih_arena.borrow_mut();
        let mut new_big_nats_guard = self.big_nats.borrow_mut();
        let mut new_nat_rec_big_guard = self.nat_rec_big.borrow_mut();
        let new_thunks: &mut Vec<State> = &mut new_thunks_guard;
        let new_envs: &mut Vec<EnvNode> = &mut new_envs_guard;
        let new_ih: &mut Vec<IhCell> = &mut new_ih_guard;
        let new_big_nats: &mut Vec<u128> = &mut new_big_nats_guard;
        let new_nat_rec_big: &mut Vec<(CodeId, Env, u128)> = &mut new_nat_rec_big_guard;

        #[inline(always)]
        fn copy_thunk(t: Thunk, old_thunks: &mut [State], new_thunks: &mut Vec<State>) -> Thunk {
            if t.0 <= SMALL_NATS {
                return t;
            }
            let slot = &mut old_thunks[t.0 as usize];
            if let State::Forwarded(mapped) = *slot {
                return Thunk(mapped);
            }
            let id = new_thunks.len() as u32;
            new_thunks.push(*slot);
            *slot = State::Forwarded(id);
            Thunk(id)
        }

        #[inline(always)]
        fn copy_env(e: Env, old_envs: &mut [EnvNode], new_envs: &mut Vec<EnvNode>) -> Env {
            if e.0 == 0 {
                return Env::EMPTY;
            }
            let slot = &mut old_envs[(e.0 - 1) as usize];
            if slot.value == ENV_FORWARDED {
                return slot.rest;
            }
            let id = (new_envs.len() + 1) as u32;
            new_envs.push(*slot);
            *slot = EnvNode { value: ENV_FORWARDED, rest: Env(id) };
            Env(id)
        }

        let remap_val = |v: Val,
                         old_thunks: &mut [State],
                         old_envs: &mut [EnvNode],
                         new_thunks: &mut Vec<State>,
                         new_envs: &mut Vec<EnvNode>,
                         new_ih: &mut Vec<IhCell>,
                         new_big_nats: &mut Vec<u128>|
         -> Val {
            match v {
                Val::Nat(n) => Val::Nat(n),
                Val::Unit => Val::Unit,
                Val::BigNat(i) => {
                    let idx = new_big_nats.len() as u32;
                    new_big_nats.push(old_big_nats[i as usize]);
                    Val::BigNat(idx)
                }
                Val::Clo(c, e) => Val::Clo(c, copy_env(e, old_envs, new_envs)),
                Val::Pair(a, b) => Val::Pair(
                    copy_thunk(a, old_thunks, new_thunks),
                    copy_thunk(b, old_thunks, new_thunks),
                ),
                Val::Inl(a) => Val::Inl(copy_thunk(a, old_thunks, new_thunks)),
                Val::Inr(a) => Val::Inr(copy_thunk(a, old_thunks, new_thunks)),
                Val::Sup(a, b) => Val::Sup(
                    copy_thunk(a, old_thunks, new_thunks),
                    copy_thunk(b, old_thunks, new_thunks),
                ),
                Val::Ih(i) => {
                    let old = old_ih[i as usize];
                    let idx = new_ih.len() as u32;
                    new_ih.push(IhCell {
                        step: old.step,
                        env: copy_env(old.env, old_envs, new_envs),
                        children: copy_thunk(old.children, old_thunks, new_thunks),
                        tree: old.tree,
                    });
                    Val::Ih(idx)
                }
            }
        };

        let mut scan_t = new_thunks.len();
        let mut scan_e = 0usize;

        for t in roots.iter_mut() {
            *t = copy_thunk(*t, &mut old_thunks, new_thunks);
        }
        for t in self.closed.borrow_mut().values_mut() {
            *t = copy_thunk(*t, &mut old_thunks, new_thunks);
        }
        for entry in self.checked.borrow_mut().values_mut() {
            if let Some((yes, no)) = entry {
                *yes = remap_val(*yes, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
                *no = remap_val(*no, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
            }
        }

        while scan_t < new_thunks.len() || scan_e < new_envs.len() {
            while scan_t < new_thunks.len() {
                let st = new_thunks[scan_t];
                let mapped = match st {
                    State::Lazy(c, e) => State::Lazy(c, copy_env(e, &mut old_envs, new_envs)),
                    State::Closed(at) => State::Closed(at),
                    State::NatRec(c, e, n) => State::NatRec(c, copy_env(e, &mut old_envs, new_envs), n),
                    State::NatRecBig(i) => {
                        let (c, e, n) = old_nat_rec_big[i as usize];
                        let idx = new_nat_rec_big.len() as u32;
                        new_nat_rec_big.push((c, copy_env(e, &mut old_envs, new_envs), n));
                        State::NatRecBig(idx)
                    }
                    State::Busy | State::Forwarded(_) => st,
                    State::Done(v) => State::Done(remap_val(
                        v, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats,
                    )),
                };
                new_thunks[scan_t] = mapped;
                scan_t += 1;
            }
            while scan_e < new_envs.len() {
                let node = new_envs[scan_e];
                new_envs[scan_e] = EnvNode {
                    value: copy_thunk(node.value, &mut old_thunks, new_thunks),
                    rest: copy_env(node.rest, &mut old_envs, new_envs),
                };
                scan_e += 1;
            }
        }
    }

    /// The position in Ψ of the definition the run entered last: where a
    /// stuck run was, near enough to name.
    pub fn last_entered(&self) -> Option<usize> {
        let deep = self.deep.borrow();
        match deep.iter().max_by_key(|(_, count)| **count) {
            Some((at, _)) => Some(*at),
            None => Some(self.last.get()).filter(|at| *at != usize::MAX),
        }
    }

    /// The steps taken so far.
    pub fn steps(&self) -> u64 {
        self.steps.get()
    }

    /// From here on, `steps` more steps: a run that answers a host one
    /// request at a time bounds each answer, not the conversation.
    pub fn allow(&self, steps: u64) {
        self.fuel.set(self.steps.get().saturating_add(steps));
    }

    // ---- arenas -----------------------------------------------------------

    #[inline(always)]
    fn alloc_code(&self, code: Code) -> CodeId {
        let mut arena = self.code_arena.borrow_mut();
        let id = arena.len() as u32;
        arena.push(code);
        CodeId(id)
    }

    #[inline(always)]
    fn code_at(&self, id: CodeId) -> Code {
        self.code_arena.borrow()[id.0 as usize]
    }

    #[inline(always)]
    fn alloc_thunk(&self, state: State) -> Thunk {
        let mut thunks = self.thunks.borrow_mut();
        let id = thunks.len() as u32;
        thunks.push(state);
        Thunk(id)
    }

    #[inline(always)]
    fn push_env(&self, rest: Env, value: Thunk) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value, rest });
        Env(envs.len() as u32)
    }

    #[inline(always)]
    fn push_env2(&self, rest: Env, first: Thunk, second: Thunk) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value: first, rest });
        let mid = Env(envs.len() as u32);
        envs.push(EnvNode { value: second, rest: mid });
        Env(envs.len() as u32)
    }

    #[inline(always)]
    fn push_env3(&self, rest: Env, a: Thunk, b: Thunk, c: Thunk) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value: a, rest });
        let m1 = Env(envs.len() as u32);
        envs.push(EnvNode { value: b, rest: m1 });
        let m2 = Env(envs.len() as u32);
        envs.push(EnvNode { value: c, rest: m2 });
        Env(envs.len() as u32)
    }

    #[inline(always)]
    fn nat_val(&self, n: u128) -> Val {
        if n <= u64::MAX as u128 {
            Val::Nat(n as u64)
        } else {
            let mut big = self.big_nats.borrow_mut();
            let idx = big.len() as u32;
            big.push(n);
            Val::BigNat(idx)
        }
    }

    #[inline(always)]
    fn val_nat(&self, v: Val) -> Option<u128> {
        match v {
            Val::Nat(n) => Some(u128::from(n)),
            Val::BigNat(i) => Some(self.big_nats.borrow()[i as usize]),
            _ => None,
        }
    }

    #[inline(always)]
    fn done_nat(&self, n: u128) -> Thunk {
        if n < u128::from(SMALL_NATS) {
            Thunk(1 + n as u32)
        } else {
            let v = self.nat_val(n);
            self.alloc_thunk(State::Done(v))
        }
    }

    #[inline(always)]
    fn done_nat_u64(&self, n: u64) -> Thunk {
        if n < u64::from(SMALL_NATS) {
            Thunk(1 + n as u32)
        } else {
            self.alloc_thunk(State::Done(Val::Nat(n)))
        }
    }

    // ---- erasure ----------------------------------------------------------

    /// The position in Ψ a reference read under a prefix of `prefix`
    /// bindings names.
    fn position(&self, var: GlobalVar, prefix: usize) -> Option<usize> {
        match var.view() {
            GlobalRef::Const(p) => Some(p as usize),
            GlobalRef::Var(i) => prefix.checked_sub(1 + i as usize),
        }
    }

    fn body(&self, at: usize) -> Res<CodeId> {
        if let Some(&code) = self.codes.borrow().get(&at) {
            return Ok(code);
        }
        let binding = self.psi.reference(at).and_then(|var| self.psi.lookup(var));
        let code = match binding {
            Some((_, GlobalBinding::Tm { body: Some(body), .. })) => self.erase(body, at),
            // A theorem whose statement carries data keeps its proof sealed
            // (docs/kernel/theorem-witness-unfolding-design.md §3, §6). This
            // machine has no neutral to leave its call as, and needs none: a
            // call is run only when its value is asked for, which is an
            // elimination's asking (or a reader's, which reads data), so the
            // proof runs where the kernel's evaluator would open it, and a
            // proof only passed along is never forced. The opening is noted
            // ([`Code::Opened`]) and reported to the caller.
            Some((_, GlobalBinding::Tm { body: None, .. })) => match self.psi.sealed_proof(at) {
                Some(proof) => {
                    let inner = self.erase(proof, at);
                    self.alloc_code(Code::Opened(at as u32, inner))
                }
                None => self.alloc_code(Code::Stuck("a declaration without a body")),
            },
            _ => self.alloc_code(Code::Unit),
        };
        self.codes.borrow_mut().insert(at, code);
        Ok(code)
    }

    fn erase(&self, t: &Shared<Term>, prefix: usize) -> CodeId {
        let key = (Shared::as_ptr(t) as usize, prefix);
        if let Some(&code) = self.erased.borrow().get(&key) {
            return code;
        }
        let node = self.erase_new(t, prefix);
        let id = self.alloc_code(node);
        self.erased.borrow_mut().insert(key, id);
        id
    }

    fn erase_built(&self, t: Term, prefix: usize) -> CodeId {
        let t = Shared::new(t);
        self.kept.borrow_mut().push(Shared::clone(&t));
        self.erase(&t, prefix)
    }

    fn alloc_link(&self) -> u32 {
        let mut links = self.links.borrow_mut();
        let id = links.len() as u32;
        links.push(LinkEntry::default());
        id
    }

    fn alloc_prim_known(&self) -> u32 {
        let mut known = self.prim_known.borrow_mut();
        let id = known.len() as u32;
        known.push(0);
        id
    }

    fn erase_new(&self, t: &Shared<Term>, prefix: usize) -> Code {
        let e = |t: &Shared<Term>| self.erase(t, prefix);
        match &**t {
            Term::Var(v) => Code::Var(v.0),
            Term::Zero => Code::Nat(0),
            Term::NatLit(n) => match n.as_u128() {
                Some(n) if n <= u64::MAX as u128 => Code::Nat(n as u64),
                Some(n) => {
                    let mut big = self.code_big_nats.borrow_mut();
                    let idx = big.len() as u32;
                    big.push(n);
                    Code::BigNat(idx)
                }
                None => Code::Stuck("a numeral past 128 bits"),
            },
            Term::Succ(p) => Code::Succ(e(p)),
            Term::ElimNat { base, step, scrut, .. } => {
                Code::ElimNat { base: e(base), step: e(step), scrut: e(scrut), owner: prefix as u32 }
            }
            Term::J { case, .. } => return self.erase_new(case, prefix),
            Term::Squash { tm, .. } => return self.erase_new(tm, prefix),
            Term::ElimSquash { case, scrut, .. } => Code::Let { bound: e(scrut), body: e(case) },
            Term::VecLit { level, elem, zero, one, width, bits } => {
                let chain = self.erase_built(term::vec_lit_chain(level, elem, zero, one, *width, *bits), prefix);
                let var0 = self.alloc_code(Code::Var(0));
                Code::Let { bound: chain, body: var0 }
            }
            Term::VecItems { level, elem, items, from } => match term::vec_items_live(items, *from) {
                Some(live) => {
                    let chain = self.erase_built(term::vec_items_chain(level, elem, live), prefix);
                    let var0 = self.alloc_code(Code::Var(0));
                    Code::Let { bound: chain, body: var0 }
                }
                None => Code::Stuck("a vector literal read past its end"),
            },
            Term::Pair { fst, snd, .. } | Term::PairAt { fst, snd, .. } => Code::Pair(e(fst), e(snd)),
            Term::Fst { pair, .. } | Term::FstAt { pair } => Code::Fst(e(pair)),
            Term::Snd { pair, .. } | Term::SndAt { pair } => Code::Snd(e(pair)),
            Term::Inl { val, .. } | Term::InlAt { val, .. } => Code::Inl(e(val)),
            Term::Inr { val, .. } | Term::InrAt { val, .. } => Code::Inr(e(val)),
            Term::Case { case_l, case_r, scrut, .. } => Code::Case { left: e(case_l), right: e(case_r), scrut: e(scrut) },
            Term::Sup { label, children, .. } | Term::Supf { label, children, .. } | Term::Supi { label, children, .. } => {
                Code::Sup(e(label), e(children))
            }
            Term::ElimW { step, scrut, .. } => Code::Elim { tree: Tree::Function, step: e(step), scrut: e(scrut), owner: prefix as u32 },
            Term::ElimWf { step, scrut, .. } | Term::ElimIWf { step, scrut, .. } => {
                Code::Elim { tree: Tree::Tuple, step: e(step), scrut: e(scrut), owner: prefix as u32 }
            }
            Term::Lam { body, .. } => Code::Lam(e(body)),
            Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => Code::App(e(fun), e(arg)),
            Term::ULam { body, .. } | Term::CtxLam { body, .. } | Term::TyLam { body, .. } => return self.erase_new(body, prefix),
            Term::UApp { fun, .. } | Term::CtxApp { fun, .. } | Term::TyApp { fun, .. } => return self.erase_new(fun, prefix),
            Term::GlobalTm { var, subst } => {
                let Some(at) = self.position(*var, prefix) else { return Code::Stuck("a global out of scope") };
                let args: Vec<CodeId> = subst.terms.iter().map(e).collect();
                match self.prims.get(&at) {
                    Some(&prim) if args.len() == prim.arity() => {
                        let known_idx = self.alloc_prim_known();
                        match args.as_slice() {
                            &[a0] => Code::Prim1 { prim, at: at as u32, a0, known_idx },
                            &[a0, a1] => Code::Prim2 { prim, at: at as u32, a0, a1, known_idx },
                            _ => unreachable!("prim arity is 1 or 2"),
                        }
                    }
                    // A definition that is a function of its numbers: the
                    // same, under as many binders.
                    Some(&prim) if args.is_empty() => {
                        let arity = prim.arity() as u32;
                        let known_idx = self.alloc_prim_known();
                        let prim_code = if arity == 1 {
                            let v0 = self.alloc_code(Code::Var(0));
                            Code::Prim1 { prim, at: at as u32, a0: v0, known_idx }
                        } else {
                            let v1 = self.alloc_code(Code::Var(1));
                            let v0 = self.alloc_code(Code::Var(0));
                            Code::Prim2 { prim, at: at as u32, a0: v1, a1: v0, known_idx }
                        };
                        let mut code = prim_code;
                        for _ in 0..arity {
                            let id = self.alloc_code(code);
                            code = Code::Lam(id);
                        }
                        code
                    }
                    _ => {
                        let link = self.alloc_link();
                        match args.as_slice() {
                            [] => Code::Global0(at as u32, link),
                            &[a0] => Code::Global1(at as u32, a0, link),
                            &[a0, a1] => Code::Global2(at as u32, a0, a1, link),
                            slice => {
                                let Ok(args_len) = u16::try_from(slice.len()) else {
                                    return Code::Stuck("a global with too many arguments");
                                };
                                let mut buf = self.code_args.borrow_mut();
                                let args_start = buf.len() as u32;
                                buf.extend_from_slice(slice);
                                Code::GlobalN { at: at as u32, args_start, args_len, link }
                            }
                        }
                    }
                }
            }
            Term::Triv { .. } | Term::Refl { .. } | Term::SRefl { .. } => Code::Unit,
            Term::TmNat
            | Term::TmPi { .. }
            | Term::TmTy(_)
            | Term::TmId { .. }
            | Term::TmSEq { .. }
            | Term::TmSEmpty { .. }
            | Term::TmSquash { .. }
            | Term::TmSigma { .. }
            | Term::TmUnit { .. }
            | Term::TmEmpty { .. }
            | Term::TmSum { .. }
            | Term::TmW { .. }
            | Term::TmVec { .. }
            | Term::TmFin { .. }
            | Term::TmWf { .. }
            | Term::TmDVec { .. }
            | Term::TmIWf { .. }
            | Term::TmM { .. } => Code::Unit,
            Term::ElimEmpty { .. } | Term::ElimSEmpty { .. } | Term::UnsquashEmpty { .. } => {
                Code::Stuck("a case that cannot happen was reached")
            }
            Term::Corec { .. } | Term::Out { .. } => Code::Stuck("codata"),
            Term::BoxTy(_)
            | Term::BoxTm(_)
            | Term::LetBoxTy { .. }
            | Term::LetBoxTm { .. }
            | Term::ElimCodeTy { .. }
            | Term::ElimCodeTm { .. } => Code::Stuck("quoted code"),
        }
    }

    // ---- the machine ------------------------------------------------------

    #[inline(always)]
    fn tick(&self) -> Res<()> {
        let steps = self.steps.get() + 1;
        self.steps.set(steps);
        if steps > self.fuel.get() { stuck("the run passed its step bound") } else { Ok(()) }
    }

    #[inline(always)]
    fn lookup(&self, mut env: Env, mut left: u32) -> Res<Thunk> {
        let envs = self.envs.borrow();
        loop {
            if env.0 == 0 {
                return stuck("a variable outside its environment");
            }
            let node = envs[(env.0 - 1) as usize];
            if left == 0 {
                return Ok(node.value);
            }
            left -= 1;
            env = node.rest;
        }
    }

    /// `code` in `env`, for when it is read.
    #[inline]
    fn delay(&self, code: CodeId, env: Env) -> Res<Thunk> {
        Ok(match self.code_at(code) {
            Code::Var(i) => self.lookup(env, i)?,
            Code::Nat(n) => self.done_nat_u64(n),
            Code::BigNat(i) => {
                let n = self.code_big_nats.borrow()[i as usize];
                self.done_nat(n)
            }
            Code::Unit => UNIT_THUNK,
            Code::Lam(body) => self.alloc_thunk(State::Done(Val::Clo(body, env))),
            Code::Global0(at, link) => self.linked_closed(at as usize, link),
            _ => self.alloc_thunk(State::Lazy(code, env)),
        })
    }

    #[inline]
    fn linked_closed(&self, at: usize, link: u32) -> Thunk {
        if let Some(t) = self.links.borrow()[link as usize].value {
            return t;
        }
        let t = self.closed(at);
        self.links.borrow_mut()[link as usize].value = Some(t);
        t
    }

    #[inline]
    fn linked_body(&self, at: usize, link: u32) -> Res<CodeId> {
        if let Some(body) = self.links.borrow()[link as usize].body {
            return Ok(body);
        }
        let body = self.body(at)?;
        self.links.borrow_mut()[link as usize].body = Some(body);
        Ok(body)
    }

    /// A definition of no arguments: one value for the whole run.
    fn closed(&self, at: usize) -> Thunk {
        if let Some(&thunk) = self.closed.borrow().get(&at) {
            return thunk;
        }
        let thunk = self.alloc_thunk(State::Closed(at as u32));
        self.closed.borrow_mut().insert(at, thunk);
        thunk
    }

    /// The value of a thunk, computed the first time.
    #[inline]
    fn force_id(&self, thunk: Thunk) -> Res<Val> {
        let state = {
            let mut thunks = self.thunks.borrow_mut();
            let slot = &mut thunks[thunk.0 as usize];
            if let State::Done(value) = *slot {
                return Ok(value);
            }
            std::mem::replace(slot, State::Busy)
        };
        // A run that stops leaves the thunk as it was: a session's later
        // runs may read it again.
        let value = match state {
            State::Lazy(code, env) => self.eval(code, env),
            State::Closed(at) => self.body(at as usize).and_then(|body| self.eval(body, Env::EMPTY)),
            State::NatRec(node, env, n) => self.elim_nat(node, env, u128::from(n)),
            State::NatRecBig(i) => {
                let (node, env, n) = self.nat_rec_big.borrow()[i as usize];
                self.elim_nat(node, env, n)
            }
            State::Busy => return stuck("a value that reads itself"),
            State::Done(_) | State::Forwarded(_) => unreachable!("handled above"),
        };
        match value {
            Ok(value) => {
                self.thunks.borrow_mut()[thunk.0 as usize] = State::Done(value);
                Ok(value)
            }
            Err(why) => {
                self.thunks.borrow_mut()[thunk.0 as usize] = state;
                Err(why)
            }
        }
    }

    fn alloc_nat_rec(&self, node: CodeId, env: Env, n: u128) -> Thunk {
        if n <= u64::MAX as u128 {
            self.alloc_thunk(State::NatRec(node, env, n as u64))
        } else {
            let mut big = self.nat_rec_big.borrow_mut();
            let idx = big.len() as u32;
            big.push((node, env, n));
            drop(big);
            self.alloc_thunk(State::NatRecBig(idx))
        }
    }

    fn elim_nat(&self, node: CodeId, env: Env, n: u128) -> Res<Val> {
        let Code::ElimNat { base, step, .. } = self.code_at(node) else { return stuck("not an elim_Nat") };
        if n == 0 {
            return self.eval(base, env);
        }
        let prev = n - 1;
        let rec = self.alloc_nat_rec(node, env, prev);
        let next_env = self.push_env2(env, self.done_nat(prev), rec);
        self.eval(step, next_env)
    }

    #[inline(always)]
    fn nat_of(&self, code: CodeId, env: Env) -> Res<u128> {
        let v = self.eval(code, env)?;
        match self.val_nat(v) {
            Some(n) => Ok(n),
            None => met("a number", v),
        }
    }

    /// The step of a tree's eliminator at `scrut`, and the environment it
    /// runs in.
    #[inline]
    fn elim_tree(&self, tree: Tree, step: CodeId, env: Env, scrut: Val) -> Res<(CodeId, Env)> {
        let Val::Sup(label, children) = scrut else { return met("a tree", scrut) };
        let ih_idx = {
            let mut ih = self.ih_arena.borrow_mut();
            let idx = ih.len() as u32;
            ih.push(IhCell { step, env, children, tree });
            idx
        };
        let ih = self.alloc_thunk(State::Done(Val::Ih(ih_idx)));
        Ok((step, self.push_env3(env, label, children, ih)))
    }

    /// The child an induction hypothesis is asked about.
    fn child(&self, cell: IhCell, which: Thunk) -> Res<Val> {
        match cell.tree {
            Tree::Function => match self.force_id(cell.children)? {
                Val::Clo(body, env) => self.eval(body, self.push_env(env, which)),
                _ => stuck("a tree's children were expected to be a function"),
            },
            Tree::Tuple => {
                let mut index = self.force_id(which)?;
                let mut tuple = self.force_id(cell.children)?;
                loop {
                    let Val::Pair(first, rest) = tuple else { return stuck("a tree's children were expected to be a tuple") };
                    match index {
                        Val::Inl(_) => return self.force_id(first),
                        Val::Inr(next) => {
                            index = self.force_id(next)?;
                            tuple = self.force_id(rest)?;
                        }
                        _ => return stuck("a position among a tree's children was expected"),
                    }
                }
            }
        }
    }

    #[inline]
    fn eval(&self, code: CodeId, env: Env) -> Res<Val> {
        let depth = self.depth.get();
        if depth >= self.deepest {
            return stuck("the run nested too deeply");
        }
        self.depth.set(depth + 1);
        if depth >= self.deepest / 2 {
            *self.deep.borrow_mut().entry(self.last.get()).or_default() += 1;
        }
        let out = self.eval_loop(code, env);
        self.depth.set(depth);
        out
    }

    fn eval_loop(&self, mut code: CodeId, mut env: Env) -> Res<Val> {
        loop {
            self.tick()?;
            match self.code_at(code) {
                Code::Var(i) => return self.force_id(self.lookup(env, i)?),
                Code::Lam(body) => return Ok(Val::Clo(body, env)),
                Code::App(fun, arg) => {
                    let fun = self.eval(fun, env)?;
                    let arg = self.delay(arg, env)?;
                    match fun {
                        Val::Clo(body, closed) => {
                            code = body;
                            env = self.push_env(closed, arg);
                        }
                        Val::Ih(ih_idx) => {
                            let cell = self.ih_arena.borrow()[ih_idx as usize];
                            let child = self.child(cell, arg)?;
                            let (next_code, next_env) = self.elim_tree(cell.tree, cell.step, cell.env, child)?;
                            code = next_code;
                            env = next_env;
                        }
                        other => return met("a function", other),
                    }
                }
                Code::Global0(at, link) => {
                    return self.force_id(self.linked_closed(at as usize, link));
                }
                Code::Global1(at, a0, link) => {
                    let t0 = self.delay(a0, env)?;
                    let body = self.linked_body(at as usize, link)?;
                    self.last.set(at as usize);
                    code = body;
                    env = self.push_env(Env::EMPTY, t0);
                }
                Code::Global2(at, a0, a1, link) => {
                    let t0 = self.delay(a0, env)?;
                    let t1 = self.delay(a1, env)?;
                    let body = self.linked_body(at as usize, link)?;
                    self.last.set(at as usize);
                    code = body;
                    env = self.push_env2(Env::EMPTY, t0, t1);
                }
                Code::GlobalN { at, args_start, args_len, link } => {
                    let start = args_start as usize;
                    let end = start + args_len as usize;
                    let mut callee = Env::EMPTY;
                    for idx in start..end {
                        let arg_code = self.code_args.borrow()[idx];
                        let t = self.delay(arg_code, env)?;
                        callee = self.push_env(callee, t);
                    }
                    let body = self.linked_body(at as usize, link)?;
                    self.last.set(at as usize);
                    code = body;
                    env = callee;
                }
                Code::Prim1 { prim, at, a0, known_idx } => {
                    let mut known = self.prim_known.borrow()[known_idx as usize];
                    if known == 0 && !self.written.get() {
                        known = if self.trusted(prim, at as usize)? { 1 } else { 2 };
                        self.prim_known.borrow_mut()[known_idx as usize] = known;
                    }
                    let a = self.nat_of(a0, env)?;
                    if self.written.get() || known != 1 {
                        return self.written_at(at as usize, &[a]);
                    }
                    return self.prim(prim, at as usize, a, 0);
                }
                Code::Prim2 { prim, at, a0, a1, known_idx } => {
                    let mut known = self.prim_known.borrow()[known_idx as usize];
                    if known == 0 && !self.written.get() {
                        known = if self.trusted(prim, at as usize)? { 1 } else { 2 };
                        self.prim_known.borrow_mut()[known_idx as usize] = known;
                    }
                    let a = self.nat_of(a0, env)?;
                    let b = self.nat_of(a1, env)?;
                    if self.written.get() || known != 1 {
                        return self.written_at(at as usize, &[a, b]);
                    }
                    return self.prim(prim, at as usize, a, b);
                }
                Code::Nat(n) => return Ok(Val::Nat(n)),
                Code::BigNat(i) => {
                    let n = self.code_big_nats.borrow()[i as usize];
                    return Ok(self.nat_val(n));
                }
                Code::Succ(pred) => {
                    return match self.nat_of(pred, env)?.checked_add(1) {
                        Some(n) => Ok(self.nat_val(n)),
                        None => stuck("a number past 128 bits"),
                    };
                }
                Code::ElimNat { base, step, scrut, owner } => {
                    self.last.set(owner as usize);
                    let n = self.nat_of(scrut, env)?;
                    if n == 0 {
                        code = base;
                    } else {
                        let prev = n - 1;
                        let rec = self.alloc_nat_rec(code, env, prev);
                        env = self.push_env2(env, self.done_nat(prev), rec);
                        code = step;
                    }
                }
                Code::Pair(first, second) => {
                    return Ok(Val::Pair(self.delay(first, env)?, self.delay(second, env)?));
                }
                Code::Fst(pair) => {
                    return match self.eval(pair, env)? {
                        Val::Pair(first, _) => self.force_id(first),
                        other => met("a pair", other),
                    };
                }
                Code::Snd(pair) => {
                    return match self.eval(pair, env)? {
                        Val::Pair(_, second) => self.force_id(second),
                        other => met("a pair", other),
                    };
                }
                Code::Inl(value) => return Ok(Val::Inl(self.delay(value, env)?)),
                Code::Inr(value) => return Ok(Val::Inr(self.delay(value, env)?)),
                Code::Case { left, right, scrut } => {
                    match self.eval(scrut, env)? {
                        Val::Inl(value) => {
                            code = left;
                            env = self.push_env(env, value);
                        }
                        Val::Inr(value) => {
                            code = right;
                            env = self.push_env(env, value);
                        }
                        other => return met("a sum", other),
                    }
                }
                Code::Sup(label, children) => {
                    return Ok(Val::Sup(self.delay(label, env)?, self.delay(children, env)?));
                }
                Code::Elim { tree, step, scrut, owner } => {
                    self.last.set(owner as usize);
                    let scrut = self.eval(scrut, env)?;
                    let (next_code, next_env) = self.elim_tree(tree, step, env, scrut)?;
                    code = next_code;
                    env = next_env;
                }
                Code::Let { bound, body } => {
                    let val = self.delay(bound, env)?;
                    code = body;
                    env = self.push_env(env, val);
                }
                Code::Opened(at, proof) => {
                    self.opened.borrow_mut().insert(at as usize);
                    code = proof;
                }
                Code::Unit => return Ok(Val::Unit),
                Code::Stuck(why) => return stuck(why),
            }
        }
    }

    // ---- named arithmetic -------------------------------------------------

    /// The definition at `at` as written, at two numbers.
    fn as_written(&self, at: usize, arity: usize, a: u128, b: u128) -> Res<Val> {
        let was = self.written.replace(true);
        let out = self.written_at(at, &[a, b][..arity]);
        self.written.set(was);
        out
    }

    /// A definition's body at numbers: as many as its context has are its
    /// environment, and it is applied to the rest.
    fn written_at(&self, at: usize, numbers: &[u128]) -> Res<Val> {
        self.last.set(at);
        let taken = match self.psi.reference(at).and_then(|var| self.psi.lookup(var)) {
            Some((_, GlobalBinding::Tm { ctx, .. })) => ctx.len().min(numbers.len()),
            _ => 0,
        };
        let mut env = Env::EMPTY;
        for &n in &numbers[..taken] {
            env = self.push_env(env, self.done_nat(n));
        }
        let mut value = self.eval(self.body(at)?, env)?;
        for &n in &numbers[taken..] {
            let Val::Clo(body, closed) = value else { return stuck("a function was expected") };
            value = self.eval(body, self.push_env(closed, self.done_nat(n)))?;
        }
        Ok(value)
    }

    /// Whether two values are the same data, read to the bottom: only for
    /// the small answers of a two-valued definition.
    fn alike(&self, a: Val, b: Val, budget: &mut u32) -> Res<bool> {
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        let both = |x: Thunk, y: Thunk, budget: &mut u32| -> Res<bool> {
            self.alike(self.force_id(x)?, self.force_id(y)?, budget)
        };
        Ok(match (a, b) {
            (Val::Nat(x), Val::Nat(y)) => x == y,
            (Val::BigNat(x), Val::BigNat(y)) => {
                let big = self.big_nats.borrow();
                big[x as usize] == big[y as usize]
            }
            (Val::Unit, Val::Unit) => true,
            (Val::Inl(x), Val::Inl(y)) | (Val::Inr(x), Val::Inr(y)) => both(x, y, budget)?,
            (Val::Pair(x, p), Val::Pair(y, q)) | (Val::Sup(x, p), Val::Sup(y, q)) => {
                both(x, y, budget)? && both(p, q, budget)?
            }
            _ => false,
        })
    }

    /// Whether the definition at `at` does on small numbers what `prim`
    /// does, found once; with a two-valued one's two answers kept.
    fn trusted(&self, prim: Prim, at: usize) -> Res<bool> {
        if let Some(known) = self.checked.borrow().get(&at) {
            return Ok(known.is_some());
        }
        // While it is being compared, the definition runs as written.
        self.checked.borrow_mut().insert(at, None);
        const SAMPLES: [(u128, u128); 9] = [(0, 0), (0, 1), (1, 0), (1, 1), (3, 2), (2, 5), (7, 7), (12, 4), (9, 10)];
        let run = |a, b| self.as_written(at, prim.arity(), a, b);
        let verdict = if prim.two_valued() {
            let (yes, no) = match prim {
                Prim::Equal => (run(0, 0), run(0, 1)),
                Prim::LessOrEqual => (run(0, 0), run(1, 0)),
                Prim::Odd => (run(1, 0), run(0, 0)),
                _ => (run(0, 1), run(0, 0)),
            };
            match (yes, no) {
                (Ok(yes), Ok(no)) if !self.alike(yes, no, &mut 64)? => {
                    let mut agrees = true;
                    for (a, b) in SAMPLES {
                        let want = if prim.holds(a, b) { yes } else { no };
                        agrees &= matches!(run(a, b), Ok(got) if self.alike(got, want, &mut 64)?);
                    }
                    agrees.then_some((yes, no))
                }
                _ => None,
            }
        } else {
            let agrees = SAMPLES.iter().all(|&(a, b)| {
                matches!(run(a, b), Ok(v) if self.val_nat(v).is_some_and(|got| prim.number(a, b) == Some(got)))
            });
            agrees.then_some((Val::Unit, Val::Unit))
        };
        let trusted = verdict.is_some();
        self.checked.borrow_mut().insert(at, verdict);
        Ok(trusted)
    }

    fn prim(&self, prim: Prim, at: usize, a: u128, b: u128) -> Res<Val> {
        if prim.two_valued() {
            let checked = self.checked.borrow();
            let Some(Some((yes, no))) = checked.get(&at) else { return stuck("a named definition that was not compared") };
            return Ok(if prim.holds(a, b) { *yes } else { *no });
        }
        match prim.number(a, b) {
            Some(n) => Ok(self.nat_val(n)),
            None => stuck("a number past 128 bits"),
        }
    }

    // ---- reading answers --------------------------------------------------

    /// Drops the value kept for the definition at `at`: for an answer that
    /// was read out and that nothing later reads, so that it is not held
    /// for the session.
    pub fn forget(&self, at: usize) {
        self.closed.borrow_mut().remove(&at);
    }

    /// The definition at position `at` of Ψ, taking no arguments.
    pub fn global(&self, at: usize) -> Thunk {
        self.closed(at)
    }

    /// A closed term of Ψ (one built at Ψ's full length, as an elaborator
    /// builds a call), to be computed when read.
    pub fn term(&self, t: Term) -> Thunk {
        let code = self.erase_built(t, self.psi.bindings.len());
        self.alloc_thunk(State::Lazy(code, Env::EMPTY))
    }

    /// `fun` applied to `arg`, computed when read.
    pub fn apply(&self, fun: &Thunk, arg: &Thunk) -> Thunk {
        let env = self.push_env2(Env::EMPTY, *fun, *arg);
        self.alloc_thunk(State::Lazy(APPLY_CODE_ID, env))
    }

    /// A number as a value.
    pub fn number(&self, n: u64) -> Thunk {
        self.done_nat_u64(n)
    }

    /// A number, where it fits a word.
    pub fn nat(&self, thunk: &Thunk) -> Res<u64> {
        let v = self.force_id(*thunk)?;
        match self.val_nat(v) {
            Some(n) => u64::try_from(n).or_else(|_| stuck("a numeral past 64 bits")),
            None => stuck("a Nat that is not a numeral"),
        }
    }

    /// A tuple's components: a chain of pairs ended by `⟨⟩`.
    pub fn spine(&self, thunk: &Thunk) -> Res<Vec<Thunk>> {
        let mut out = Vec::new();
        let mut value = self.force_id(*thunk)?;
        loop {
            match value {
                Val::Unit => return Ok(out),
                Val::Pair(first, rest) => {
                    out.push(first);
                    value = self.force_id(rest)?;
                }
                _ => return stuck("a tuple that is not a pair chain"),
            }
        }
    }

    /// `(constructor index, fields, recursive children)` of a value of a
    /// two-constructor inductive, as the elaborator lowers one.
    pub fn ctor(&self, thunk: &Thunk) -> Res<(usize, Vec<Thunk>, Vec<Thunk>)> {
        let (label, children) = match self.force_id(*thunk)? {
            Val::Sup(label, children) => (self.force_id(label)?, self.spine(&children)?),
            other => (other, vec![]),
        };
        let (index, payload) = match label {
            Val::Inl(payload) => (0, payload),
            Val::Inr(payload) => (1, payload),
            _ => return stuck("a value that is not a constructor"),
        };
        let Val::Pair(_, fields) = self.force_id(payload)? else { return stuck("a constructor payload that is not a pair") };
        Ok((index, self.spine(&fields)?, children))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_kernel::layer::Layer;
    use heather_kernel::level::Level;
    use heather_kernel::rc::Rc;
    use heather_kernel::term::{CtxBase, GlobalBinding, LocalCtx, LocalSubst, LocalVar, SubstTail, Type};

    fn rt(t: Term) -> Rc<Term> {
        Rc::new(t)
    }

    fn rty(t: Type) -> Rc<Type> {
        Rc::new(t)
    }

    fn z() -> Level {
        Level::Zero
    }

    fn nat_lit(n: u64) -> Term {
        Term::NatLit(n.into())
    }

    fn pair(a: Term, b: Term) -> Term {
        Term::Pair {
            fst_level: z(),
            snd_level: z(),
            fst_ty: rty(Type::Nat),
            snd_ty: rty(Type::Nat),
            fst: rt(a),
            snd: rt(b),
        }
    }

    fn lam(body: Term) -> Term {
        Term::Lam {
            dom_level: z(),
            cod_level: z(),
            dom: rty(Type::Nat),
            body: rt(body),
        }
    }

    fn app(fun: Term, arg: Term) -> Term {
        Term::App {
            fun: rt(fun),
            dom_level: z(),
            cod_level: z(),
            dom: rty(Type::Nat),
            cod: rty(Type::Nat),
            arg: rt(arg),
        }
    }

    #[test]
    fn cheney_compaction_preserves_roots_sharing_envs_and_closed_globals() {
        // Global 0: `42`, Global 1: `λx. S x`.
        let empty_ctx = || LocalCtx { base: CtxBase::Nil, entries: Vec::new().into() };
        let psi = GlobalCtx::new(vec![
            GlobalBinding::Tm {
                ctx: empty_ctx(),
                layer: Layer::Code,
                ty: rty(Type::Nat),
                level: z(),
                body: Some(rt(nat_lit(42))),
            },
            GlobalBinding::Tm {
                ctx: empty_ctx(),
                layer: Layer::Code,
                ty: rty(Type::Pi {
                    dom_level: z(),
                    cod_level: z(),
                    dom: rty(Type::Nat),
                    cod: rty(Type::Nat),
                }),
                level: z(),
                body: Some(rt(lam(Term::Succ(rt(Term::Var(LocalVar(0))))))),
            },
        ]);

        with_machine(&psi, &Prims::new(), 1_000_000, |m| {
            // Live roots: a closed global, a closure application over an env chain,
            // a shared pair referencing the same lazy thunk twice, and a >64-bit BigNat.
            let g0 = m.global(0);
            let g1 = m.global(1);
            let big_val = (u64::MAX as u128) + 2;
            let big = m.term(Term::Succ(rt(Term::Succ(rt(nat_lit(u64::MAX))))));
            // Force `big` before compaction so `Val::BigNat` is stored in `big_nats`.
            assert_eq!(m.force_id(big).ok().and_then(|v| m.val_nat(v)), Some(big_val));
            let applied = m.apply(&g1, &g0);
            let shared = m.term(pair(
                Term::GlobalTm {
                    var: GlobalVar::constant(0),
                    subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] },
                },
                Term::Succ(rt(Term::GlobalTm {
                    var: GlobalVar::constant(0),
                    subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] },
                })),
            ));
            // Force `g0` before compaction so `links` caches its old thunk index.
            assert_eq!(m.nat(&g0), Ok(42));

            // Allocate plenty of unreachable garbage thunks & envs.
            for i in 0..2_000u64 {
                let garbage = m.term(app(lam(Term::Succ(rt(Term::Var(LocalVar(0))))), nat_lit(i + 1000)));
                assert_eq!(m.nat(&garbage), Ok(i + 1001));
            }
            let thunks_before = m.thunks.borrow().len();
            let envs_before = m.envs.borrow().len();
            assert!(thunks_before > 2_000);
            assert!(envs_before >= 2_000);

            let mut roots = [g0, g1, big, applied, shared];
            m.compact_with_roots(&mut roots);

            let thunks_after = m.thunks.borrow().len();
            let envs_after = m.envs.borrow().len();
            assert!(thunks_after < thunks_before / 4, "thunks did not shrink: {thunks_before} -> {thunks_after}");
            assert!(envs_after < envs_before / 4, "envs did not shrink: {envs_before} -> {envs_after}");

            let [g0, g1, big, applied, shared] = roots;
            assert_eq!(m.nat(&g0), Ok(42));
            assert_eq!(m.nat(&applied), Ok(43));
            assert_eq!(m.force_id(big).ok().and_then(|v| m.val_nat(v)), Some(big_val));
            let Val::Pair(a, b) = m.force_id(shared).unwrap() else { panic!("expected pair") };
            assert_eq!(m.nat(&a), Ok(42));
            assert_eq!(m.nat(&b), Ok(43));

            // Calling `g1` again after compaction still works through cleared links.
            let again = m.apply(&g1, &m.number(100));
            assert_eq!(m.nat(&again), Ok(101));
        })
        .unwrap();
    }
}
