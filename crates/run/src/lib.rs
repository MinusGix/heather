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
const UNIT_NODE: NodeId = NodeId(0);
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
    /// `Int::subNatNat(a, b)`: `OfNat(a - b)` if `a >= b`, else `NegSucc(b - a - 1)`.
    SubNatNat,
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
            Prim::Equal | Prim::LessOrEqual | Prim::Less | Prim::Odd | Prim::SubNatNat => None,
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

/// Whole-function computational replacements (`csimp theorem`), mapping a
/// global's position in Ψ to its proved-equal replacement's position in Ψ.
pub type Csimp = HashMap<usize, usize>;

/// Inputs for replaying a sequence of reads without restoring the elaborator.
/// Bodies are indexed by their original absolute positions, with their arities
/// for the primitive checker. This sparse table is never a kernel context.
pub struct Program {
    pub len: usize,
    pub bodies: HashMap<usize, (usize, Shared<Term>)>,
    pub prims: Prims,
    pub csimp: Csimp,
}

enum Definitions {
    World(GlobalCtx),
    Program(std::sync::Arc<Program>),
}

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
    value: Option<NodeId>,
}

/// Internal arena index into [`Machine::thunks`].
#[derive(Clone, Copy, PartialEq, Eq)]
struct NodeId(u32);

/// Arena index into [`Machine::envs`] (`0` is empty, `i >= 1` is `envs[i - 1]`).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Env(u32);

impl Env {
    const EMPTY: Env = Env(0);
}

#[derive(Clone, Copy)]
struct EnvNode {
    value: NodeId,
    rest: Env,
}

/// A value to its head: components are read when asked for.
#[derive(Clone, Copy)]
enum Val {
    Nat(u64),
    BigNat(u32),
    Clo(CodeId, Env),
    Pair(NodeId, NodeId),
    Inl(NodeId),
    Inr(NodeId),
    Sup(NodeId, NodeId),
    Unit,
    /// An induction hypothesis: index into `Machine::ih_arena`.
    Ih(u32),
}

#[derive(Clone, Copy)]
struct IhCell {
    step: CodeId,
    env: Env,
    children: NodeId,
    tree: Tree,
}

/// A value not yet asked for, computed once (opaque handle into [`Machine::handles`]).
///
/// Indirection through `Machine::handles` allows the evaluator to run Cheney
/// copying compaction in the middle of a long evaluation without invalidating
/// any external handle held by a caller (`issues/run-lex-tokens-arena-oom.md`).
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

/// Explicit continuation frame for the iterative evaluator (`Machine::eval_drive`).
/// Holding every live continuation root on `Machine::work` instead of the Rust
/// call stack enables exact mid-evaluation Cheney compaction.
#[derive(Clone, Copy)]
enum Frame {
    Force { node: NodeId, prev: State },
    AppFun { arg: CodeId, env: Env },
    ApplyArg(NodeId),
    IhChildFun { step: CodeId, env: Env, which: NodeId },
    IhChildTupleIdx { step: CodeId, env: Env, children: NodeId },
    IhChildTuplePair { step: CodeId, env: Env, index: Val },
    IhElim { tree: Tree, step: CodeId, env: Env },
    Prim1Arg { prim: Prim, at: u32, known_idx: u32 },
    Prim2Arg0 { prim: Prim, at: u32, a1: CodeId, env: Env, known_idx: u32 },
    Prim2Arg1 { prim: Prim, at: u32, a: Val, known_idx: u32 },
    Succ,
    ElimNatScrut { node: CodeId, base: CodeId, step: CodeId, env: Env },
    Fst,
    Snd,
    CaseScrut { left: CodeId, right: CodeId, env: Env },
    ElimScrut { tree: Tree, step: CodeId, env: Env },
}

#[derive(Clone, Copy)]
enum Step {
    Eval(CodeId, Env),
    Force(NodeId),
    Return(Val),
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(std::mem::size_of::<NodeId>() == 4);
    assert!(std::mem::size_of::<Thunk>() == 4);
    assert!(std::mem::size_of::<Env>() == 4);
    assert!(std::mem::size_of::<EnvNode>() == 8);
    assert!(std::mem::size_of::<Val>() == 16);
    assert!(std::mem::size_of::<State>() == 24);
    assert!(std::mem::size_of::<Code>() <= 24);
};

/// The stack a run is first asked for, halved while the process cannot have
/// it (an address-space limit counts a stack whole) down to [`LEAST_STACK`].
///
/// Sized conservatively so concurrent theorem/module workers each hosting a
/// [`Session`] do not saturate an 8 GiB `RLIMIT_AS` rail with unused stack
/// reservations (8 × 1 GiB left no address space for ordinary allocations).
const STACK: usize = 64 << 20;
const LEAST_STACK: usize = 32 << 20;

/// `eval_drive` stores pending continuations in a heap vector. Keep the
/// original limit of 524,288 frames independent of the thread's stack
/// reservation, including when a session starts with a smaller stack.
const MAX_FRAMES: usize = 1 << 19;

/// Pre-allocated `Code::App(Var(1), Var(0))` used by [`Machine::apply`].
const APPLY_CODE_ID: CodeId = CodeId(2);

/// A run over one Ψ: what it erased, and the closed definitions it has
/// evaluated, kept for the reads that follow.
pub struct Machine {
    tenured: Cell<LivePrefix>,
    remembered: RefCell<Vec<NodeId>>,
    full_thunks: Cell<usize>,
    full_envs: Cell<usize>,
    definitions: Definitions,
    missed_body: Cell<bool>,
    prims: Prims,
    csimp: FastMap<usize, usize>,
    code_arena: RefCell<Vec<Code>>,
    // Free locals of each erased instruction. A set bit may overestimate.
    free: RefCell<Vec<u64>>,
    code_args: RefCell<Vec<CodeId>>,
    code_big_nats: RefCell<Vec<u128>>,
    links: RefCell<Vec<LinkEntry>>,
    prim_known: RefCell<Vec<u8>>,
    thunks: RefCell<Vec<State>>,
    envs: RefCell<Vec<EnvNode>>,
    thunk_len: Cell<usize>,
    env_len: Cell<usize>,
    handles: RefCell<Vec<NodeId>>,
    work: RefCell<Vec<Frame>>,
    no_compact: Cell<u32>,
    compact_floor: Cell<usize>,
    next_compact_thunks: Cell<usize>,
    next_compact_envs: Cell<usize>,
    ih_arena: RefCell<Vec<IhCell>>,
    big_nats: RefCell<Vec<u128>>,
    nat_rec_big: RefCell<Vec<(CodeId, Env, u128)>>,
    codes: RefCell<FastMap<usize, CodeId>>,
    closed: RefCell<FastMap<usize, NodeId>>,
    erased: RefCell<FastMap<(usize, usize), CodeId>>,
    /// Terms built while erasing, kept so no address in `erased` is reused.
    kept: RefCell<Vec<Shared<Term>>>,
    /// A two-valued definition's answers, or `None` where it is run as
    /// written; a number-valued one's entry says only whether it is trusted.
    checked: RefCell<FastMap<usize, Option<(Val, Val)>>>,
    written: Cell<bool>,
    steps: Cell<u64>,
    next_sample: Cell<u64>,
    samples: RefCell<FastMap<u32, u64>>,
    fuel: Cell<u64>,
    /// The definition entered last, for a stuck run's report.
    last: Cell<usize>,
    /// Past half the nesting allowed: how often each definition was the
    /// last entered as the run nested further.
    deep: RefCell<FastMap<usize, u32>>,
    /// The positions of the sealed proofs this run opened, reported to the
    /// caller's thread as the kernel's own openings are
    /// (`heather_kernel::unseal`).
    opened: RefCell<std::collections::BTreeSet<usize>>,
}

// The live prefixes after a collection. New cells only point backwards
// at allocation time. Forcing an existing thunk is the one way a prefix
// cell can acquire a reference into the younger suffix.
#[derive(Clone, Copy, Default)]
struct LivePrefix {
    thunks: usize,
    envs: usize,
    ih: usize,
    big: usize,
    rec: usize,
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
    pub fn new(prims: Prims, csimp: Csimp, fuel: u64) -> Result<Session, Stuck> {
        let mut stack = STACK;
        loop {
            let (jobs, queue) = std::sync::mpsc::channel::<Job>();
            let prims = prims.clone();
            let csimp = csimp.clone();
            let spawned = std::thread::Builder::new().stack_size(stack).spawn(move || {
                let mut code_arena = Vec::with_capacity(256);
                code_arena.push(Code::Var(1));
                code_arena.push(Code::Var(0));
                code_arena.push(Code::App(CodeId(0), CodeId(1)));
                debug_assert_eq!(code_arena.len() - 1, APPLY_CODE_ID.0 as usize);
                let csimp: FastMap<usize, usize> = csimp.into_iter().collect();
                let mut machine = Machine {
                    definitions: Definitions::World(GlobalCtx::new(Vec::new())),
                    missed_body: Cell::new(false),
                    prims,
                    csimp,
                    code_arena: RefCell::new(code_arena),
                    free: RefCell::new(vec![2, 1, 3]), // Var(1), Var(0), their application
                    code_args: RefCell::default(),
                    code_big_nats: RefCell::default(),
                    links: RefCell::default(),
                    prim_known: RefCell::default(),
                    thunks: RefCell::new(initial_thunks()),
                    envs: RefCell::new(Vec::with_capacity(256)),
                    thunk_len: Cell::new((1 + SMALL_NATS) as usize),
                    env_len: Cell::new(0),
                    handles: RefCell::new(Vec::with_capacity(64)),
                    work: RefCell::new(Vec::with_capacity(256)),
                    no_compact: Cell::new(0),
                    compact_floor: Cell::new(COMPACT_THRESHOLD),
                    tenured: Cell::default(),
                    remembered: RefCell::default(),
                    full_thunks: Cell::new(0),
                    full_envs: Cell::new(0),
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
                    next_sample: Cell::new(u64::MAX),
                    samples: RefCell::default(),
                    fuel: Cell::new(fuel),
                    last: Cell::new(usize::MAX),
                    deep: RefCell::default(),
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
        self.run_in(Definitions::World(psi), run)
    }

    fn run_in<R: Send + 'static>(&self, definitions: Definitions, run: impl FnOnce(&Machine) -> R + Send + 'static) -> Result<R, Stuck> {
        let (answer, answered) = std::sync::mpsc::channel();
        let job: Job = Box::new(move |machine| {
            machine.handles.borrow_mut().clear();
            machine.work.borrow_mut().clear();
            machine.no_compact.set(0);
            machine.maybe_compact_roots(&mut []);
            machine.definitions = definitions;
            machine.steps.set(0);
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
pub fn with_machine<R: Send + 'static>(psi: &GlobalCtx, prims: &Prims, csimp: &Csimp, fuel: u64, run: impl FnOnce(&Machine) -> R + Send + 'static) -> Result<R, Stuck> {
    Session::new(prims.clone(), csimp.clone(), fuel)?.run(psi.clone(), run)
}

/// Give each root the same fuel and fresh handles as a separate session
/// read. Never reuse memoized values between different programs.
pub fn run_program<R: Send + 'static>(
    program: Program, roots: &[usize], fuel: u64, read: fn(&Machine, usize) -> Res<R>,
) -> Res<Vec<R>> {
    let session = Session::new(program.prims.clone(), program.csimp.clone(), fuel)?;
    let program = std::sync::Arc::new(program);
    roots.iter().map(|&at| {
        session.run_in(Definitions::Program(program.clone()), move |m| {
            let result = read(m, at)?;
            // A primitive comparison can catch Stuck and run as written.
            // Missing input invalidates even an otherwise successful read.
            if m.missed_body.get() { return stuck("missing program body"); }
            Ok(result)
        })?
    }).collect()
}

impl Machine {
    /// Bindings read by this machine, including both ends of computational
    /// replacements. `codes` is already a memo of every body read, including
    /// the definitions checked before taking a primitive fast path. Keep
    /// the whole (small) redirect table rather than adding bookkeeping to
    /// each erasure. A shared session accumulates reads across its runs.
    pub fn body_reads(&self) -> Vec<usize> {
        let mut reads: Vec<_> = self.codes.borrow().keys().copied().collect();
        for (&from, &to) in &self.csimp {
            reads.extend([from, to]);
        }
        reads.sort_unstable();
        reads.dedup();
        reads
    }

    /// Reclaim dead external [`Thunk`] handles outside `roots` and compact the
    /// thunk/env arenas when they exceed the current compaction threshold.
    /// Updates `roots` in place so callers such as the host loop retain only
    /// their live handles across steps.
    pub fn maybe_compact_roots(&self, roots: &mut [Thunk]) {
        if !roots.is_empty() || !self.handles.borrow().is_empty() {
            let mut new_handles = Vec::with_capacity(roots.len());
            {
                let old_handles = self.handles.borrow();
                for r in roots.iter_mut() {
                    let node = old_handles[r.0 as usize];
                    let idx = new_handles.len() as u32;
                    new_handles.push(node);
                    *r = Thunk(idx);
                }
            }
            *self.handles.borrow_mut() = new_handles;
        }
        if self.thunk_len.get() <= self.next_compact_thunks.get()
            && self.env_len.get() <= self.next_compact_envs.get()
        {
            return;
        }
        let mut step = Step::Return(Val::Unit);
        self.compact_step(&mut step);
    }

    #[inline(always)]
    fn wrap_handle(&self, id: NodeId) -> Thunk {
        let mut handles = self.handles.borrow_mut();
        let idx = handles.len() as u32;
        handles.push(id);
        Thunk(idx)
    }

    #[inline(always)]
    fn unwrap_handle(&self, t: Thunk) -> NodeId {
        self.handles.borrow()[t.0 as usize]
    }

    /// Cheney compaction. A full pass traces all roots. Between full passes
    /// keep the previous survivors in place and evacuate only the suffix,
    /// including anything reachable from a newly forced old thunk. Both
    /// passes use the source cells for forwarding and the destination
    /// vectors as queues.
    fn compact_step(&self, step: &mut Step) {
        const ENV_FORWARDED: NodeId = NodeId(u32::MAX);

        let full = self.thunk_len.get() >= self.full_thunks.get()
            || self.env_len.get() >= self.full_envs.get();
        let keep = if full { LivePrefix::default() } else { self.tenured.get() };
        let mut old_thunks = std::mem::take(&mut *self.thunks.borrow_mut());
        if full {
            *self.thunks.borrow_mut() = initial_thunks();
        }
        let mut old_envs = std::mem::take(&mut *self.envs.borrow_mut());
        let mut old_ih = std::mem::take(&mut *self.ih_arena.borrow_mut());
        let mut old_big_nats = std::mem::take(&mut *self.big_nats.borrow_mut());
        let mut old_nat_rec_big = std::mem::take(&mut *self.nat_rec_big.borrow_mut());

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

        let copy_node = |t: NodeId, old_thunks: &mut [State], new_thunks: &mut Vec<State>| {
            if t.0 <= SMALL_NATS || (t.0 as usize) < keep.thunks {
                return t;
            }
            let slot = &mut old_thunks[t.0 as usize];
            if let State::Forwarded(mapped) = *slot {
                return NodeId(mapped);
            }
            let id = (keep.thunks + new_thunks.len()) as u32;
            new_thunks.push(*slot);
            *slot = State::Forwarded(id);
            NodeId(id)
        };

        let copy_env = |e: Env, old_envs: &mut [EnvNode], new_envs: &mut Vec<EnvNode>| {
            if e.0 as usize <= keep.envs {
                return e;
            }
            let slot = &mut old_envs[(e.0 - 1) as usize];
            if slot.value == ENV_FORWARDED {
                return slot.rest;
            }
            let id = (keep.envs + new_envs.len() + 1) as u32;
            new_envs.push(*slot);
            *slot = EnvNode { value: ENV_FORWARDED, rest: Env(id) };
            Env(id)
        };

        // A closed delayed expression can otherwise keep the entire
        // caller alive. Lambda bodies bind one argument, tree steps three.
        // The high bit conservatively covers every local past index 62.
        let free = self.free.borrow();
        let capture = |c: CodeId, env: Env, depth: u32, old: &mut [EnvNode], new: &mut Vec<EnvNode>| {
            if free[c.0 as usize] >> depth == 0 { Env::EMPTY } else { copy_env(env, old, new) }
        };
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
                    if (i as usize) < keep.big { return v; }
                    let idx = (keep.big + new_big_nats.len()) as u32;
                    new_big_nats.push(old_big_nats[i as usize]);
                    Val::BigNat(idx)
                }
                Val::Clo(c, e) => Val::Clo(c, capture(c, e, 1, old_envs, new_envs)),
                Val::Pair(a, b) => Val::Pair(
                    copy_node(a, old_thunks, new_thunks),
                    copy_node(b, old_thunks, new_thunks),
                ),
                Val::Inl(a) => Val::Inl(copy_node(a, old_thunks, new_thunks)),
                Val::Inr(a) => Val::Inr(copy_node(a, old_thunks, new_thunks)),
                Val::Sup(a, b) => Val::Sup(
                    copy_node(a, old_thunks, new_thunks),
                    copy_node(b, old_thunks, new_thunks),
                ),
                Val::Ih(i) => {
                    if (i as usize) < keep.ih { return v; }
                    let old = old_ih[i as usize];
                    let idx = (keep.ih + new_ih.len()) as u32;
                    new_ih.push(IhCell {
                        step: old.step,
                        env: capture(old.step, old.env, 3, old_envs, new_envs),
                        children: copy_node(old.children, old_thunks, new_thunks),
                        tree: old.tree,
                    });
                    Val::Ih(idx)
                }
            }
        };

        let remap_state = |st: State,
                           old_thunks: &mut [State],
                           old_envs: &mut [EnvNode],
                           new_thunks: &mut Vec<State>,
                           new_envs: &mut Vec<EnvNode>,
                           new_ih: &mut Vec<IhCell>,
                           new_big_nats: &mut Vec<u128>,
                           new_nat_rec_big: &mut Vec<(CodeId, Env, u128)>|
         -> State {
            match st {
                State::Lazy(c, e) => State::Lazy(c, capture(c, e, 0, old_envs, new_envs)),
                State::Closed(at) => State::Closed(at),
                State::NatRec(c, e, n) => State::NatRec(c, copy_env(e, old_envs, new_envs), n),
                State::NatRecBig(i) => {
                    if (i as usize) < keep.rec { return st; }
                    let (c, e, n) = old_nat_rec_big[i as usize];
                    let idx = (keep.rec + new_nat_rec_big.len()) as u32;
                    new_nat_rec_big.push((c, copy_env(e, old_envs, new_envs), n));
                    State::NatRecBig(idx)
                }
                State::Busy | State::Forwarded(_) => st,
                State::Done(v) => State::Done(remap_val(
                    v, old_thunks, old_envs, new_thunks, new_envs, new_ih, new_big_nats,
                )),
            }
        };

        let mut scan_t = new_thunks.len();
        let mut scan_e = 0usize;

        match step {
            Step::Eval(_, env) => *env = copy_env(*env, &mut old_envs, new_envs),
            Step::Force(node) => *node = copy_node(*node, &mut old_thunks, new_thunks),
            Step::Return(val) => {
                *val = remap_val(*val, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
            }
        }
        for frame in self.work.borrow_mut().iter_mut() {
            match frame {
                Frame::Force { node, prev } => {
                    *node = copy_node(*node, &mut old_thunks, new_thunks);
                    *prev = remap_state(
                        *prev,
                        &mut old_thunks,
                        &mut old_envs,
                        new_thunks,
                        new_envs,
                        new_ih,
                        new_big_nats,
                        new_nat_rec_big,
                    );
                }
                Frame::AppFun { env, .. }
                | Frame::IhElim { env, .. }
                | Frame::Prim2Arg0 { env, .. }
                | Frame::ElimNatScrut { env, .. }
                | Frame::CaseScrut { env, .. }
                | Frame::ElimScrut { env, .. } => {
                    *env = copy_env(*env, &mut old_envs, new_envs);
                }
                Frame::ApplyArg(arg) => {
                    *arg = copy_node(*arg, &mut old_thunks, new_thunks);
                }
                Frame::IhChildFun { env, which, .. } => {
                    *env = copy_env(*env, &mut old_envs, new_envs);
                    *which = copy_node(*which, &mut old_thunks, new_thunks);
                }
                Frame::IhChildTupleIdx { env, children, .. } => {
                    *env = copy_env(*env, &mut old_envs, new_envs);
                    *children = copy_node(*children, &mut old_thunks, new_thunks);
                }
                Frame::IhChildTuplePair { env, index, .. } => {
                    *env = copy_env(*env, &mut old_envs, new_envs);
                    *index = remap_val(*index, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
                }
                Frame::Prim2Arg1 { a, .. } => {
                    *a = remap_val(*a, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
                }
                Frame::Prim1Arg { .. } | Frame::Succ | Frame::Fst | Frame::Snd => {}
            }
        }
        for node in self.handles.borrow_mut().iter_mut() {
            *node = copy_node(*node, &mut old_thunks, new_thunks);
        }
        for node in self.closed.borrow_mut().values_mut() {
            *node = copy_node(*node, &mut old_thunks, new_thunks);
        }
        for entry in self.checked.borrow_mut().values_mut() {
            if let Some((yes, no)) = entry {
                *yes = remap_val(*yes, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
                *no = remap_val(*no, &mut old_thunks, &mut old_envs, new_thunks, new_envs, new_ih, new_big_nats);
            }
        }

        // Old thunks that were forced since the last collection are
        // additional roots for a young collection. A full collection
        // discovers reachable ones through the ordinary roots above.
        if !full {
            for &NodeId(i) in self.remembered.borrow().iter() {
                old_thunks[i as usize] = remap_state(
                    old_thunks[i as usize], &mut old_thunks, &mut old_envs,
                    new_thunks, new_envs, new_ih, new_big_nats, new_nat_rec_big,
                );
            }
        }
        self.remembered.borrow_mut().clear();

        while scan_t < new_thunks.len() || scan_e < new_envs.len() {
            while scan_t < new_thunks.len() {
                let st = new_thunks[scan_t];
                new_thunks[scan_t] = remap_state(
                    st,
                    &mut old_thunks,
                    &mut old_envs,
                    new_thunks,
                    new_envs,
                    new_ih,
                    new_big_nats,
                    new_nat_rec_big,
                );
                scan_t += 1;
            }
            while scan_e < new_envs.len() {
                let node = new_envs[scan_e];
                new_envs[scan_e] = EnvNode {
                    value: copy_node(node.value, &mut old_thunks, new_thunks),
                    rest: copy_env(node.rest, &mut old_envs, new_envs),
                };
                scan_e += 1;
            }
        }

        if !full {
            // The old allocation can hold its prefix and all evacuated
            // survivors. Only the young cells need to be copied back.
            fn install<T: Copy>(old: &mut Vec<T>, prefix: usize, young: &mut Vec<T>) {
                old.truncate(prefix);
                old.extend_from_slice(young);
                std::mem::swap(old, young);
            }
            install(&mut old_thunks, keep.thunks, new_thunks);
            install(&mut old_envs, keep.envs, new_envs);
            install(&mut old_ih, keep.ih, new_ih);
            install(&mut old_big_nats, keep.big, new_big_nats);
            install(&mut old_nat_rec_big, keep.rec, new_nat_rec_big);
        }
        let live_thunks = new_thunks.len();
        let live_envs = new_envs.len();
        let floor = self.compact_floor.get();
        self.thunk_len.set(live_thunks);
        self.env_len.set(live_envs);
        self.tenured.set(LivePrefix {
            thunks: live_thunks, envs: live_envs, ih: new_ih.len(),
            big: new_big_nats.len(), rec: new_nat_rec_big.len(),
        });
        if full {
            self.full_thunks.set(live_thunks.saturating_mul(2).max(floor));
            self.full_envs.set(live_envs.saturating_mul(2).max(floor));
        }
        // Keep the original full-collection limits. Allow a young pass
        // halfway to the minimum full size: waiting until the floor would
        // repeatedly trace every survivor on workloads just below it.
        let next = |live: usize, limit: usize| live.saturating_add(floor / 2).min(limit);
        self.next_compact_thunks.set(next(live_thunks, self.full_thunks.get()));
        self.next_compact_envs.set(next(live_envs, self.full_envs.get()));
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

    /// Sample the erased instruction being evaluated every 4093 steps.
    /// This counts work in the definition that owns the code, even when a
    /// delayed argument is forced much later by another definition.
    pub fn profile_start(&self) {
        self.samples.borrow_mut().clear();
        self.next_sample.set(self.steps.get().saturating_add(4093));
    }

    #[cold]
    fn sample(&self, code: CodeId, steps: u64) {
        *self.samples.borrow_mut().entry(code.0).or_default() += 1;
        self.next_sample.set(steps.saturating_add(4093));
    }

    /// Recover the global positions from the erasure memo once per read.
    /// Synthetic apply instructions have no source definition.
    pub fn profile_take(&self) -> Vec<(usize, u64)> {
        self.next_sample.set(u64::MAX);
        let samples = self.samples.take();
        let mut counts = FastMap::default();
        for (&(_, owner), id) in self.erased.borrow().iter() {
            if let Some(&n) = samples.get(&id.0) {
                *counts.entry(owner).or_insert(0u64) += n;
            }
        }
        let mut rows: Vec<_> = counts.into_iter().collect();
        rows.sort_unstable_by_key(|&(owner, count)| (std::cmp::Reverse(count), owner));
        rows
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

    /// Record the free variables once, bottom up, after erasure. Bit 63
    /// represents every index >= 63. Sign extension keeps that unknown
    /// tail set even under an arbitrary number of nested binders.
    fn alloc_code(&self, code: Code) -> CodeId {
        let mut free = self.free.borrow_mut();
        let fv = |c: CodeId| free[c.0 as usize];
        let under = |c, n: u32| ((fv(c) as i64) >> n) as u64;
        let mask = match code {
            Code::Var(i) => 1u64 << i.min(63),
            Code::Unit | Code::Stuck(_) | Code::Global0(..) | Code::Nat(_) | Code::BigNat(_) => 0,
            Code::Lam(c) => under(c, 1),
            Code::Succ(c) | Code::Fst(c) | Code::Snd(c) | Code::Inl(c) | Code::Inr(c)
            | Code::Global1(_, c, _) | Code::Opened(_, c) | Code::Prim1 { a0: c, .. } => fv(c),
            Code::App(a, b) | Code::Pair(a, b) | Code::Sup(a, b) | Code::Global2(_, a, b, _)
            | Code::Prim2 { a0: a, a1: b, .. } => fv(a) | fv(b),
            Code::GlobalN { args_start, args_len, .. } => {
                let start = args_start as usize;
                self.code_args.borrow()[start..start + args_len as usize].iter().fold(0, |m, &arg| m | fv(arg))
            }
            Code::Let { bound, body } => fv(bound) | under(body, 1),
            Code::Case { left, right, scrut } => fv(scrut) | under(left, 1) | under(right, 1),
            Code::ElimNat { base, step, scrut, .. } => fv(scrut) | fv(base) | under(step, 2),
            Code::Elim { step, scrut, .. } => fv(scrut) | under(step, 3),
        };
        free.push(mask);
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
    fn alloc_thunk(&self, state: State) -> NodeId {
        let mut thunks = self.thunks.borrow_mut();
        let id = thunks.len() as u32;
        thunks.push(state);
        self.thunk_len.set(thunks.len());
        NodeId(id)
    }

    #[inline(always)]
    fn push_env(&self, rest: Env, value: NodeId) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value, rest });
        self.env_len.set(envs.len());
        Env(envs.len() as u32)
    }

    #[inline(always)]
    fn push_env2(&self, rest: Env, first: NodeId, second: NodeId) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value: first, rest });
        let mid = Env(envs.len() as u32);
        envs.push(EnvNode { value: second, rest: mid });
        self.env_len.set(envs.len());
        Env(envs.len() as u32)
    }

    #[inline(always)]
    fn push_env3(&self, rest: Env, a: NodeId, b: NodeId, c: NodeId) -> Env {
        let mut envs = self.envs.borrow_mut();
        envs.push(EnvNode { value: a, rest });
        let m1 = Env(envs.len() as u32);
        envs.push(EnvNode { value: b, rest: m1 });
        let m2 = Env(envs.len() as u32);
        envs.push(EnvNode { value: c, rest: m2 });
        self.env_len.set(envs.len());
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
    fn done_nat(&self, n: u128) -> NodeId {
        if n < u128::from(SMALL_NATS) {
            NodeId(1 + n as u32)
        } else {
            let v = self.nat_val(n);
            self.alloc_thunk(State::Done(v))
        }
    }

    #[inline(always)]
    fn done_nat_u64(&self, n: u64) -> NodeId {
        if n < u64::from(SMALL_NATS) {
            NodeId(1 + n as u32)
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

    /// Follow any verified whole-function computational replacements (`csimp`)
    /// registered for position `at`.
    #[inline]
    fn resolve_csimp(&self, mut at: usize) -> usize {
        if self.csimp.is_empty() {
            return at;
        }
        let mut hops = 0usize;
        while let Some(&next) = self.csimp.get(&at) {
            if next == at || hops >= self.csimp.len() {
                break;
            }
            at = next;
            hops += 1;
        }
        at
    }

    fn body(&self, at: usize) -> Res<CodeId> {
        let at = self.resolve_csimp(at);
        if let Some(&code) = self.codes.borrow().get(&at) {
            return Ok(code);
        }
        let psi = match &self.definitions {
            Definitions::World(psi) => psi,
            Definitions::Program(p) => {
                let Some((_, body)) = p.bodies.get(&at) else { self.missed_body.set(true); return stuck("missing program body"); };
                let code = self.erase(body, at);
                self.codes.borrow_mut().insert(at, code);
                return Ok(code);
            }
        };
        let binding = psi.reference(at).and_then(|var| psi.lookup(var));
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
            Some((_, GlobalBinding::Tm { body: None, .. })) => match psi.sealed_proof(at) {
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
                let at = self.resolve_csimp(at);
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
    fn tick(&self, code: CodeId) -> Res<()> {
        let steps = self.steps.get() + 1;
        self.steps.set(steps);
        if steps == self.next_sample.get() { self.sample(code, steps); }
        if steps > self.fuel.get() { stuck("the run passed its step bound") } else { Ok(()) }
    }

    #[inline(always)]
    fn lookup(&self, mut env: Env, mut left: u32) -> Res<NodeId> {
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
    fn delay(&self, code: CodeId, env: Env) -> Res<NodeId> {
        Ok(match self.code_at(code) {
            Code::Var(i) => self.lookup(env, i)?,
            Code::Nat(n) => self.done_nat_u64(n),
            Code::BigNat(i) => {
                let n = self.code_big_nats.borrow()[i as usize];
                self.done_nat(n)
            }
            Code::Unit => UNIT_NODE,
            Code::Lam(body) => self.alloc_thunk(State::Done(Val::Clo(body, env))),
            Code::Global0(at, link) => self.linked_closed(at as usize, link),
            _ => self.alloc_thunk(State::Lazy(code, env)),
        })
    }

    #[inline]
    fn linked_closed(&self, at: usize, link: u32) -> NodeId {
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
    fn closed(&self, at: usize) -> NodeId {
        if let Some(&thunk) = self.closed.borrow().get(&at) {
            return thunk;
        }
        let thunk = self.alloc_thunk(State::Closed(at as u32));
        self.closed.borrow_mut().insert(at, thunk);
        thunk
    }

    #[inline(always)]
    fn push_frame(&self, frame: Frame) -> Res<()> {
        let mut work = self.work.borrow_mut();
        let depth = work.len();
        if depth >= MAX_FRAMES {
            return stuck("the run nested too deeply");
        }
        if depth >= MAX_FRAMES / 2 {
            *self.deep.borrow_mut().entry(self.last.get()).or_default() += 1;
        }
        work.push(frame);
        Ok(())
    }

    /// Unwind `self.work` back to `base`, restoring any in-progress thunks to
    /// their pre-force state so a session's later runs may read them again.
    #[cold]
    fn unwind(&self, base: usize, err: Stuck) -> Stuck {
        let mut work = self.work.borrow_mut();
        let mut thunks = self.thunks.borrow_mut();
        while work.len() > base {
            if let Some(Frame::Force { node, prev }) = work.pop() {
                thunks[node.0 as usize] = prev;
            }
        }
        err
    }

    /// The value of an internal thunk node, computed the first time.
    #[inline]
    fn force_node(&self, node: NodeId) -> Res<Val> {
        if let State::Done(value) = self.thunks.borrow()[node.0 as usize] {
            return Ok(value);
        }
        let base = self.work.borrow().len();
        self.eval_drive(base, Step::Force(node))
    }

    fn alloc_nat_rec(&self, node: CodeId, env: Env, n: u128) -> NodeId {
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

    #[inline]
    fn elim_nat_step(&self, node: CodeId, env: Env, n: u128) -> Res<(CodeId, Env)> {
        let Code::ElimNat { base, step, .. } = self.code_at(node) else { return stuck("not an elim_Nat") };
        if n == 0 {
            return Ok((base, env));
        }
        let prev = n - 1;
        let rec = if self.uses_ih(step) { self.alloc_nat_rec(node, env, prev) } else { UNIT_NODE };
        let next_env = self.push_env2(env, self.done_nat(prev), rec);
        Ok((step, next_env))
    }

    /// Plain pattern matches have no recursive use. Keep their de Bruijn
    /// layout with the existing unit node, without capturing a recursive
    /// environment for every projection.
    #[inline]
    fn uses_ih(&self, step: CodeId) -> bool {
        self.free.borrow()[step.0 as usize] & 1 != 0
    }

    /// The step of a tree's eliminator at `scrut`, and the environment it
    /// runs in.
    #[inline]
    fn elim_tree(&self, tree: Tree, step: CodeId, env: Env, scrut: Val) -> Res<(CodeId, Env)> {
        let Val::Sup(label, children) = scrut else { return met("a tree", scrut) };
        if !self.uses_ih(step) {
            return Ok((step, self.push_env3(env, label, children, UNIT_NODE)));
        }
        let ih_idx = {
            let mut ih = self.ih_arena.borrow_mut();
            let idx = ih.len() as u32;
            ih.push(IhCell { step, env, children, tree });
            idx
        };
        let ih = self.alloc_thunk(State::Done(Val::Ih(ih_idx)));
        Ok((step, self.push_env3(env, label, children, ih)))
    }

    /// Prepare to evaluate the definition at `at` applied to `numbers`,
    /// pushing any excess applications onto `self.work` so evaluation stays
    /// iterative and compaction-safe.
    fn enter_written(&self, at: usize, numbers: &[u128]) -> Res<(CodeId, Env)> {
        self.last.set(at);
        let taken = match &self.definitions {
            Definitions::World(psi) => match psi.reference(at).and_then(|var| psi.lookup(var)) {
                Some((_, GlobalBinding::Tm { ctx, .. })) => ctx.len(),
                _ => 0,
            },
            Definitions::Program(p) => p.bodies.get(&at).ok_or_else(|| {
                self.missed_body.set(true);
                Stuck("missing primitive body".into())
            })?.0,
        }.min(numbers.len());
        let mut env = Env::EMPTY;
        for &n in &numbers[..taken] {
            env = self.push_env(env, self.done_nat(n));
        }
        for &n in numbers[taken..].iter().rev() {
            let arg = self.done_nat(n);
            self.push_frame(Frame::ApplyArg(arg))?;
        }
        Ok((self.body(at)?, env))
    }

    /// Iterative continuation-machine evaluator. Because every live `NodeId`,
    /// `Env`, and `Val` resides in `step`, `self.work`, `self.handles`,
    /// `self.closed`, or `self.checked`, Cheney copying compaction can reclaim
    /// dead arena entries right in the middle of a long evaluation.
    fn eval_drive(&self, base: usize, mut step: Step) -> Res<Val> {
        macro_rules! try_step {
            ($expr:expr) => {
                match $expr {
                    Ok(v) => v,
                    Err(e) => return Err(self.unwind(base, e)),
                }
            };
        }
        loop {
            if self.no_compact.get() == 0
                && (self.thunk_len.get() > self.next_compact_thunks.get()
                    || self.env_len.get() > self.next_compact_envs.get())
            {
                self.compact_step(&mut step);
            }
            match step {
                Step::Force(node) => {
                    let prev = {
                        let mut thunks = self.thunks.borrow_mut();
                        let slot = &mut thunks[node.0 as usize];
                        if let State::Done(val) = *slot {
                            step = Step::Return(val);
                            continue;
                        }
                        std::mem::replace(slot, State::Busy)
                    };
                    match prev {
                        State::Busy => return Err(self.unwind(base, Stuck("a value that reads itself".into()))),
                        State::Done(_) | State::Forwarded(_) => unreachable!("handled above"),
                        State::Lazy(code, env) => {
                            try_step!(self.push_frame(Frame::Force { node, prev }));
                            step = Step::Eval(code, env);
                        }
                        State::Closed(at) => {
                            try_step!(self.push_frame(Frame::Force { node, prev }));
                            let body = try_step!(self.body(at as usize));
                            step = Step::Eval(body, Env::EMPTY);
                        }
                        State::NatRec(rec_node, env, n) => {
                            try_step!(self.push_frame(Frame::Force { node, prev }));
                            let (next_code, next_env) = try_step!(self.elim_nat_step(rec_node, env, u128::from(n)));
                            step = Step::Eval(next_code, next_env);
                        }
                        State::NatRecBig(i) => {
                            try_step!(self.push_frame(Frame::Force { node, prev }));
                            let (rec_node, env, n) = self.nat_rec_big.borrow()[i as usize];
                            let (next_code, next_env) = try_step!(self.elim_nat_step(rec_node, env, n));
                            step = Step::Eval(next_code, next_env);
                        }
                    }
                }
                Step::Eval(code, env) => {
                    try_step!(self.tick(code));
                    match self.code_at(code) {
                        Code::Var(i) => {
                            let node = try_step!(self.lookup(env, i));
                            step = Step::Force(node);
                        }
                        Code::Lam(body) => {
                            step = Step::Return(Val::Clo(body, env));
                        }
                        Code::App(fun, arg) => {
                            try_step!(self.push_frame(Frame::AppFun { arg, env }));
                            step = Step::Eval(fun, env);
                        }
                        Code::Global0(at, link) => {
                            step = Step::Force(self.linked_closed(at as usize, link));
                        }
                        Code::Global1(at, a0, link) => {
                            let t0 = try_step!(self.delay(a0, env));
                            let body = try_step!(self.linked_body(at as usize, link));
                            self.last.set(at as usize);
                            step = Step::Eval(body, self.push_env(Env::EMPTY, t0));
                        }
                        Code::Global2(at, a0, a1, link) => {
                            let t0 = try_step!(self.delay(a0, env));
                            let t1 = try_step!(self.delay(a1, env));
                            let body = try_step!(self.linked_body(at as usize, link));
                            self.last.set(at as usize);
                            step = Step::Eval(body, self.push_env2(Env::EMPTY, t0, t1));
                        }
                        Code::GlobalN { at, args_start, args_len, link } => {
                            let start = args_start as usize;
                            let end = start + args_len as usize;
                            let mut callee = Env::EMPTY;
                            for idx in start..end {
                                let arg_code = self.code_args.borrow()[idx];
                                let t = try_step!(self.delay(arg_code, env));
                                callee = self.push_env(callee, t);
                            }
                            let body = try_step!(self.linked_body(at as usize, link));
                            self.last.set(at as usize);
                            step = Step::Eval(body, callee);
                        }
                        Code::Prim1 { prim, at, a0, known_idx } => {
                            let known = self.prim_known.borrow()[known_idx as usize];
                            if known == 0 && !self.written.get() {
                                let ok = try_step!(self.trusted(prim, at as usize));
                                self.prim_known.borrow_mut()[known_idx as usize] = if ok { 1 } else { 2 };
                            }
                            try_step!(self.push_frame(Frame::Prim1Arg { prim, at, known_idx }));
                            step = Step::Eval(a0, env);
                        }
                        Code::Prim2 { prim, at, a0, a1, known_idx } => {
                            let known = self.prim_known.borrow()[known_idx as usize];
                            if known == 0 && !self.written.get() {
                                let ok = try_step!(self.trusted(prim, at as usize));
                                self.prim_known.borrow_mut()[known_idx as usize] = if ok { 1 } else { 2 };
                            }
                            try_step!(self.push_frame(Frame::Prim2Arg0 { prim, at, a1, env, known_idx }));
                            step = Step::Eval(a0, env);
                        }
                        Code::Nat(n) => {
                            step = Step::Return(Val::Nat(n));
                        }
                        Code::BigNat(i) => {
                            let n = self.code_big_nats.borrow()[i as usize];
                            step = Step::Return(self.nat_val(n));
                        }
                        Code::Succ(pred) => {
                            try_step!(self.push_frame(Frame::Succ));
                            step = Step::Eval(pred, env);
                        }
                        Code::ElimNat { base: nat_base, step: nat_step, scrut, owner } => {
                            self.last.set(owner as usize);
                            try_step!(self.push_frame(Frame::ElimNatScrut {
                                node: code,
                                base: nat_base,
                                step: nat_step,
                                env,
                            }));
                            step = Step::Eval(scrut, env);
                        }
                        Code::Pair(first, second) => {
                            let a = try_step!(self.delay(first, env));
                            let b = try_step!(self.delay(second, env));
                            step = Step::Return(Val::Pair(a, b));
                        }
                        Code::Fst(pair) => {
                            try_step!(self.push_frame(Frame::Fst));
                            step = Step::Eval(pair, env);
                        }
                        Code::Snd(pair) => {
                            try_step!(self.push_frame(Frame::Snd));
                            step = Step::Eval(pair, env);
                        }
                        Code::Inl(value) => {
                            let v = try_step!(self.delay(value, env));
                            step = Step::Return(Val::Inl(v));
                        }
                        Code::Inr(value) => {
                            let v = try_step!(self.delay(value, env));
                            step = Step::Return(Val::Inr(v));
                        }
                        Code::Case { left, right, scrut } => {
                            try_step!(self.push_frame(Frame::CaseScrut { left, right, env }));
                            step = Step::Eval(scrut, env);
                        }
                        Code::Sup(label, children) => {
                            let l = try_step!(self.delay(label, env));
                            let c = try_step!(self.delay(children, env));
                            step = Step::Return(Val::Sup(l, c));
                        }
                        Code::Elim { tree, step: tree_step, scrut, owner } => {
                            self.last.set(owner as usize);
                            try_step!(self.push_frame(Frame::ElimScrut { tree, step: tree_step, env }));
                            step = Step::Eval(scrut, env);
                        }
                        Code::Let { bound, body } => {
                            let val = try_step!(self.delay(bound, env));
                            step = Step::Eval(body, self.push_env(env, val));
                        }
                        Code::Opened(at, proof) => {
                            self.opened.borrow_mut().insert(at as usize);
                            step = Step::Eval(proof, env);
                        }
                        Code::Unit => {
                            step = Step::Return(Val::Unit);
                        }
                        Code::Stuck(why) => {
                            return Err(self.unwind(base, Stuck(why.into())));
                        }
                    }
                }
                Step::Return(val) => {
                    let frame = {
                        let mut work = self.work.borrow_mut();
                        if work.len() == base {
                            return Ok(val);
                        }
                        work.pop().unwrap()
                    };
                    match frame {
                        Frame::Force { node, .. } => {
                            self.thunks.borrow_mut()[node.0 as usize] = State::Done(val);
                            if (node.0 as usize) < self.tenured.get().thunks {
                                self.remembered.borrow_mut().push(node);
                            }
                        }
                        Frame::AppFun { arg, env } => {
                            let arg_node = try_step!(self.delay(arg, env));
                            match val {
                                Val::Clo(body, closed) => {
                                    step = Step::Eval(body, self.push_env(closed, arg_node));
                                }
                                Val::Ih(ih_idx) => {
                                    let cell = self.ih_arena.borrow()[ih_idx as usize];
                                    match cell.tree {
                                        Tree::Function => {
                                            try_step!(self.push_frame(Frame::IhChildFun {
                                                step: cell.step,
                                                env: cell.env,
                                                which: arg_node,
                                            }));
                                            step = Step::Force(cell.children);
                                        }
                                        Tree::Tuple => {
                                            try_step!(self.push_frame(Frame::IhChildTupleIdx {
                                                step: cell.step,
                                                env: cell.env,
                                                children: cell.children,
                                            }));
                                            step = Step::Force(arg_node);
                                        }
                                    }
                                }
                                other => try_step!(met("a function", other)),
                            }
                        }
                        Frame::ApplyArg(arg_node) => match val {
                            Val::Clo(body, closed) => {
                                step = Step::Eval(body, self.push_env(closed, arg_node));
                            }
                            _ => try_step!(stuck("a function was expected")),
                        },
                        Frame::IhChildFun { step: ih_step, env, which } => match val {
                            Val::Clo(body, closed) => {
                                try_step!(self.push_frame(Frame::IhElim {
                                    tree: Tree::Function,
                                    step: ih_step,
                                    env,
                                }));
                                step = Step::Eval(body, self.push_env(closed, which));
                            }
                            _ => try_step!(stuck("a tree's children were expected to be a function")),
                        },
                        Frame::IhChildTupleIdx { step: ih_step, env, children } => {
                            try_step!(self.push_frame(Frame::IhChildTuplePair {
                                step: ih_step,
                                env,
                                index: val,
                            }));
                            step = Step::Force(children);
                        }
                        Frame::IhChildTuplePair { step: ih_step, env, index } => {
                            let Val::Pair(first, rest) = val else {
                                try_step!(stuck("a tree's children were expected to be a tuple"));
                                unreachable!()
                            };
                            match index {
                                Val::Inl(_) => {
                                    try_step!(self.push_frame(Frame::IhElim {
                                        tree: Tree::Tuple,
                                        step: ih_step,
                                        env,
                                    }));
                                    step = Step::Force(first);
                                }
                                Val::Inr(next) => {
                                    try_step!(self.push_frame(Frame::IhChildTupleIdx {
                                        step: ih_step,
                                        env,
                                        children: rest,
                                    }));
                                    step = Step::Force(next);
                                }
                                _ => try_step!(stuck("a position among a tree's children was expected")),
                            }
                        }
                        Frame::IhElim { tree, step: ih_step, env } => {
                            let (next_code, next_env) = try_step!(self.elim_tree(tree, ih_step, env, val));
                            step = Step::Eval(next_code, next_env);
                        }
                        Frame::Prim1Arg { prim, at, known_idx } => {
                            let a = match self.val_nat(val) {
                                Some(n) => n,
                                None => try_step!(met("a number", val)),
                            };
                            let known = self.prim_known.borrow()[known_idx as usize];
                            if self.written.get() || known != 1 {
                                let (next_code, next_env) = try_step!(self.enter_written(at as usize, &[a]));
                                step = Step::Eval(next_code, next_env);
                            } else {
                                step = Step::Return(try_step!(self.prim(prim, at as usize, a, 0)));
                            }
                        }
                        Frame::Prim2Arg0 { prim, at, a1, env, known_idx } => {
                            if self.val_nat(val).is_none() {
                                try_step!(met("a number", val));
                            }
                            try_step!(self.push_frame(Frame::Prim2Arg1 {
                                prim,
                                at,
                                a: val,
                                known_idx,
                            }));
                            step = Step::Eval(a1, env);
                        }
                        Frame::Prim2Arg1 { prim, at, a, known_idx } => {
                            let a = self.val_nat(a).expect("checked in Prim2Arg0");
                            let b = match self.val_nat(val) {
                                Some(n) => n,
                                None => try_step!(met("a number", val)),
                            };
                            let known = self.prim_known.borrow()[known_idx as usize];
                            if self.written.get() || known != 1 {
                                let (next_code, next_env) = try_step!(self.enter_written(at as usize, &[a, b]));
                                step = Step::Eval(next_code, next_env);
                            } else {
                                step = Step::Return(try_step!(self.prim(prim, at as usize, a, b)));
                            }
                        }
                        Frame::Succ => {
                            let n = match self.val_nat(val) {
                                Some(n) => n,
                                None => try_step!(met("a number", val)),
                            };
                            match n.checked_add(1) {
                                Some(next) => step = Step::Return(self.nat_val(next)),
                                None => try_step!(stuck("a number past 128 bits")),
                            }
                        }
                        Frame::ElimNatScrut { node, base: nat_base, step: nat_step, env } => {
                            let n = match self.val_nat(val) {
                                Some(n) => n,
                                None => try_step!(met("a number", val)),
                            };
                            if n == 0 {
                                step = Step::Eval(nat_base, env);
                            } else {
                                let prev = n - 1;
                                let rec = if self.uses_ih(nat_step) { self.alloc_nat_rec(node, env, prev) } else { UNIT_NODE };
                                let next_env = self.push_env2(env, self.done_nat(prev), rec);
                                step = Step::Eval(nat_step, next_env);
                            }
                        }
                        Frame::Fst => match val {
                            Val::Pair(first, _) => step = Step::Force(first),
                            other => try_step!(met("a pair", other)),
                        },
                        Frame::Snd => match val {
                            Val::Pair(_, second) => step = Step::Force(second),
                            other => try_step!(met("a pair", other)),
                        },
                        Frame::CaseScrut { left, right, env } => match val {
                            Val::Inl(value) => step = Step::Eval(left, self.push_env(env, value)),
                            Val::Inr(value) => step = Step::Eval(right, self.push_env(env, value)),
                            other => try_step!(met("a sum", other)),
                        },
                        Frame::ElimScrut { tree, step: tree_step, env } => {
                            let (next_code, next_env) = try_step!(self.elim_tree(tree, tree_step, env, val));
                            step = Step::Eval(next_code, next_env);
                        }
                    }
                }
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
        let base = self.work.borrow().len();
        let (code, env) = match self.enter_written(at, numbers) {
            Ok(pair) => pair,
            Err(e) => return Err(self.unwind(base, e)),
        };
        self.eval_drive(base, Step::Eval(code, env))
    }

    /// Whether two values are the same data, read to the bottom: only for
    /// the small answers of a two-valued definition.
    fn alike(&self, a: Val, b: Val, budget: &mut u32) -> Res<bool> {
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        let both = |x: NodeId, y: NodeId, budget: &mut u32| -> Res<bool> {
            self.alike(self.force_node(x)?, self.force_node(y)?, budget)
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
        // Hold compaction off while `yes`/`no` live on the Rust stack during
        // the 9 small-number sample evaluations.
        self.no_compact.set(self.no_compact.get() + 1);
        let res = self.trusted_inner(prim, at);
        self.no_compact.set(self.no_compact.get() - 1);
        res
    }

    fn encode_int_val(&self, mode: u64, nonneg: bool, n: u128) -> Val {
        let n_node = self.done_nat(n);
        let payload = match mode {
            0 => n_node,
            1 => self.alloc_thunk(State::Done(Val::Pair(n_node, UNIT_NODE))),
            _ => {
                let inner = self.alloc_thunk(State::Done(Val::Pair(n_node, UNIT_NODE)));
                self.alloc_thunk(State::Done(Val::Pair(UNIT_NODE, inner)))
            }
        };
        if nonneg { Val::Inl(payload) } else { Val::Inr(payload) }
    }

    fn trusted_inner(&self, prim: Prim, at: usize) -> Res<bool> {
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
        } else if matches!(prim, Prim::SubNatNat) {
            let mut matched = None;
            for mode in 0u64..3 {
                let mut agrees = true;
                for &(a, b) in &SAMPLES {
                    let want = if a >= b {
                        self.encode_int_val(mode, true, a - b)
                    } else {
                        self.encode_int_val(mode, false, b - a - 1)
                    };
                    if !matches!(run(a, b), Ok(got) if self.alike(got, want, &mut 64)?) {
                        agrees = false;
                        break;
                    }
                }
                if agrees {
                    matched = Some((Val::Nat(mode), Val::Unit));
                    break;
                }
            }
            matched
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
        if matches!(prim, Prim::SubNatNat) {
            let mode = {
                let checked = self.checked.borrow();
                let Some(Some((Val::Nat(mode), _))) = checked.get(&at) else {
                    return stuck("a named definition that was not compared");
                };
                *mode
            };
            return Ok(if a >= b {
                self.encode_int_val(mode, true, a - b)
            } else {
                self.encode_int_val(mode, false, b - a - 1)
            });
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
        self.closed.borrow_mut().remove(&self.resolve_csimp(at));
    }

    /// The definition at position `at` of Ψ, taking no arguments.
    pub fn global(&self, at: usize) -> Thunk {
        self.wrap_handle(self.closed(self.resolve_csimp(at)))
    }

    /// A closed term of Ψ (one built at Ψ's full length, as an elaborator
    /// builds a call), to be computed when read.
    pub fn term(&self, t: Term) -> Thunk {
        let prefix = match &self.definitions {
            Definitions::World(psi) => psi.bindings.len(),
            Definitions::Program(p) => p.len,
        };
        let code = self.erase_built(t, prefix);
        let id = self.alloc_thunk(State::Lazy(code, Env::EMPTY));
        self.wrap_handle(id)
    }

    /// `fun` applied to `arg`, computed when read.
    pub fn apply(&self, fun: &Thunk, arg: &Thunk) -> Thunk {
        self.wrap_handle(self.apply_node(self.unwrap_handle(*fun), *arg))
    }

    fn apply_node(&self, fun: NodeId, arg: Thunk) -> NodeId {
        let env = self.push_env2(Env::EMPTY, fun, self.unwrap_handle(arg));
        self.alloc_thunk(State::Lazy(APPLY_CODE_ID, env))
    }

    // As global followed by repeated apply, without rooting each
    // intermediate application for the rest of the host step.
    fn global_call_node(&self, at: usize, args: &[Thunk]) -> NodeId {
        let mut fun = self.closed(self.resolve_csimp(at));
        for &arg in args {
            fun = self.apply_node(fun, arg);
        }
        fun
    }

    /// A global applied to the given arguments, computed when read.
    pub fn call_global(&self, at: usize, args: &[Thunk]) -> Thunk {
        self.wrap_handle(self.global_call_node(at, args))
    }

    /// Read a numeric field without retaining a handle for the projection.
    pub fn call_global_nat(&self, at: usize, args: &[Thunk]) -> Res<u64> {
        self.nat_node(self.global_call_node(at, args))
    }

    /// A number as a value.
    pub fn number(&self, n: u64) -> Thunk {
        self.wrap_handle(self.done_nat_u64(n))
    }

    /// A number up to 128 bits as a value.
    pub fn number_u128(&self, n: u128) -> Thunk {
        self.wrap_handle(self.done_nat(n))
    }

    /// A number, where it fits a word.
    pub fn nat(&self, thunk: &Thunk) -> Res<u64> {
        self.nat_node(self.unwrap_handle(*thunk))
    }

    fn nat_node(&self, node: NodeId) -> Res<u64> {
        let v = self.force_node(node)?;
        match self.val_nat(v) {
            Some(n) => u64::try_from(n).or_else(|_| stuck("a numeral past 64 bits")),
            None => stuck("a Nat that is not a numeral"),
        }
    }

    /// A number, where it fits in 128 bits.
    pub fn nat_u128(&self, thunk: &Thunk) -> Res<u128> {
        let v = self.force_node(self.unwrap_handle(*thunk))?;
        match self.val_nat(v) {
            Some(n) => Ok(n),
            None => stuck("a Nat that is not a numeral"),
        }
    }

    /// A tuple's components: a chain of pairs ended by `⟨⟩`.
    pub fn spine(&self, thunk: &Thunk) -> Res<Vec<Thunk>> {
        let mut out = Vec::new();
        let mut cur = *thunk;
        // Allocate one temporary handle slot for `cur` so mid-spine compaction
        // updates both `out` and `cur` without leaking handles.
        let cursor = self.wrap_handle(self.unwrap_handle(cur));
        cur = cursor;
        let res = loop {
            match self.force_node(self.unwrap_handle(cur)) {
                Ok(Val::Unit) => break Ok(out),
                Ok(Val::Pair(first, rest)) => {
                    out.push(self.wrap_handle(first));
                    self.handles.borrow_mut()[cursor.0 as usize] = rest;
                }
                Ok(_) => break stuck("a tuple that is not a pair chain"),
                Err(e) => break Err(e),
            }
        };
        res
    }

    /// `(constructor index, fields, recursive children)` of a value of a
    /// two-constructor inductive, as the elaborator lowers one.
    pub fn ctor(&self, thunk: &Thunk) -> Res<(usize, Vec<Thunk>, Vec<Thunk>)> {
        let (index, payload_h, children) = match self.force_node(self.unwrap_handle(*thunk))? {
            Val::Sup(label, children) => {
                let children_h = self.wrap_handle(children);
                let label_h = self.wrap_handle(label);
                let (index, payload) = match self.force_node(self.unwrap_handle(label_h))? {
                    Val::Inl(payload) => (0, payload),
                    Val::Inr(payload) => (1, payload),
                    _ => return stuck("a value that is not a constructor"),
                };
                let payload_h = self.wrap_handle(payload);
                let kids = self.spine(&children_h)?;
                (index, payload_h, kids)
            }
            Val::Inl(payload) => (0, self.wrap_handle(payload), vec![]),
            Val::Inr(payload) => (1, self.wrap_handle(payload), vec![]),
            _ => return stuck("a value that is not a constructor"),
        };
        let Val::Pair(_, fields) = self.force_node(self.unwrap_handle(payload_h))? else {
            return stuck("a constructor payload that is not a pair");
        };
        let fields_h = self.wrap_handle(fields);
        Ok((index, self.spine(&fields_h)?, children))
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
    fn deep_continuations_use_the_work_vector() {
        with_machine(&GlobalCtx::new(vec![]), &Prims::new(), &Csimp::new(), 500_000, |m| {
            // A large owned lowering can exceed 32,768 pending frames.
            // Build the code iteratively so neither erasure nor drop recurses.
            let mut code = m.alloc_code(Code::Nat(0));
            for _ in 0..40_000 {
                code = m.alloc_code(Code::Succ(code));
            }
            let t = m.wrap_handle(m.alloc_thunk(State::Lazy(code, Env::EMPTY)));
            assert_eq!(m.nat(&t), Ok(40_000));
            assert!(m.work.borrow().is_empty());
        }).unwrap();
    }

    #[test]
    fn projection_skips_recursion_but_nested_uses_keep_it() {
        with_machine(&GlobalCtx::new(vec![]), &Prims::new(), &Csimp::new(), 100, |m| {
            let tree = Val::Sup(UNIT_NODE, UNIT_NODE);
            let label = m.alloc_code(Code::Var(2));
            m.elim_tree(Tree::Tuple, label, Env(0), tree).unwrap();
            assert!(m.ih_arena.borrow().is_empty());

            // The recursive result occurs under a case arm, a lambda and
            // the three binders of a nested tree step.
            let var = m.alloc_code(Code::Var(5));
            let unit = m.alloc_code(Code::Unit);
            let inner = m.alloc_code(Code::Elim { tree: Tree::Tuple, step: var, scrut: unit, owner: 0 });
            let arm = m.alloc_code(Code::Lam(inner));
            let outer = m.alloc_code(Code::Case { left: arm, right: unit, scrut: unit });
            m.elim_tree(Tree::Tuple, outer, Env(0), tree).unwrap();
            assert_eq!(m.ih_arena.borrow().len(), 1);

            let mut deep = m.alloc_code(Code::Var(90));
            for _ in 0..90 { deep = m.alloc_code(Code::Lam(deep)); }
            assert!(m.uses_ih(deep));
        }).unwrap();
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

        with_machine(&psi, &Prims::new(), &Csimp::new(), 1_000_000, |m| {
            // Live roots: a closed global, a closure application over an env chain,
            // a shared pair referencing the same lazy thunk twice, and a >64-bit BigNat.
            let g0 = m.global(0);
            let g1 = m.global(1);
            let big_val = (u64::MAX as u128) + 2;
            let big = m.term(Term::Succ(rt(Term::Succ(rt(nat_lit(u64::MAX))))));
            // Force `big` before compaction so `Val::BigNat` is stored in `big_nats`.
            assert_eq!(m.force_node(m.unwrap_handle(big)).ok().and_then(|v| m.val_nat(v)), Some(big_val));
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
            m.next_compact_thunks.set(0);
            m.maybe_compact_roots(&mut roots);

            let thunks_after = m.thunks.borrow().len();
            let envs_after = m.envs.borrow().len();
            assert!(thunks_after < thunks_before / 4, "thunks did not shrink: {thunks_before} -> {thunks_after}");
            assert!(envs_after < envs_before / 4, "envs did not shrink: {envs_before} -> {envs_after}");

            let [g0, g1, big, applied, shared] = roots;
            assert_eq!(m.nat(&g0), Ok(42));
            assert_eq!(m.nat(&applied), Ok(43));
            assert_eq!(m.force_node(m.unwrap_handle(big)).ok().and_then(|v| m.val_nat(v)), Some(big_val));
            let Val::Pair(a, b) = m.force_node(m.unwrap_handle(shared)).unwrap() else { panic!("expected pair") };
            let a = m.wrap_handle(a);
            let b = m.wrap_handle(b);
            assert_eq!(m.nat(&a), Ok(42));
            assert_eq!(m.nat(&b), Ok(43));

            // Numeric projections need no external root, even when the
            // machine collects while evaluating the application.
            let roots = m.handles.borrow().len();
            m.next_compact_thunks.set(0);
            assert_eq!(m.call_global_nat(1, &[g0]), Ok(43));
            assert_eq!(m.handles.borrow().len(), roots);
            let projected = m.call_global(1, &[g0]);
            assert_eq!(m.handles.borrow().len(), roots + 1);
            assert_eq!(m.nat(&projected), Ok(43));

            // Calling `g1` again after compaction still works through cleared links.
            let again = m.apply(&g1, &m.number(100));
            assert_eq!(m.nat(&again), Ok(101));
        })
        .unwrap();
    }

    #[test]
    fn young_collection_follows_a_forced_old_thunk_into_a_new_environment() {
        with_machine(&GlobalCtx::new(vec![]), &Prims::new(), &Csimp::new(), 1_000, |m| {
            let outer = m.term(app(lam(lam(Term::Var(LocalVar(1)))), nat_lit(1234)));
            let collect = || m.compact_step(&mut Step::Return(Val::Unit));
            collect();
            let old = m.unwrap_handle(outer);
            // Dead cells before the captured argument make both its
            // environment and its thunk move during the young pass.
            for n in 100..150 {
                m.push_env(Env::EMPTY, m.done_nat(n));
            }
            assert!(matches!(m.force_node(old), Ok(Val::Clo(..))));
            assert_eq!(m.remembered.borrow().len(), 1);
            collect();
            assert!(m.remembered.borrow().is_empty());
            assert_eq!(m.unwrap_handle(outer).0, old.0);
            assert_eq!(m.env_len.get(), 1);
            collect();
            assert_eq!(m.nat(&m.apply(&outer, &m.number(9))), Ok(1234));

            // Dropping the only root lets the next full pass reclaim
            // the prefix, including the promoted argument.
            m.handles.borrow_mut().clear();
            m.full_thunks.set(0);
            collect();
            assert_eq!(m.thunk_len.get(), initial_thunks().len());
            assert_eq!(m.env_len.get(), 0);
        }).unwrap();
    }

    #[test]
    fn collection_drops_closed_environments_and_keeps_deep_captures() {
        with_machine(&GlobalCtx::new(vec![]), &Prims::new(), &Csimp::new(), 1_000, |m| {
            let env = m.push_env(Env::EMPTY, m.done_nat(777));
            let closed = m.alloc_code(Code::Nat(456));
            let lazy = m.wrap_handle(m.alloc_thunk(State::Lazy(closed, env)));
            let id = m.alloc_code(Code::Var(0));
            let identity = m.wrap_handle(m.alloc_thunk(State::Done(Val::Clo(id, env))));
            m.compact_step(&mut Step::Return(Val::Unit));
            assert_eq!(m.env_len.get(), 0);
            assert_eq!(m.nat(&lazy), Ok(456));
            assert_eq!(m.nat(&m.apply(&identity, &m.number(12))), Ok(12));

            let mut env = m.push_env(Env::EMPTY, m.done_nat(888));
            for _ in 0..80 { env = m.push_env(env, UNIT_NODE); }
            let code = m.alloc_code(Code::Var(80));
            let deep = m.wrap_handle(m.alloc_thunk(State::Lazy(code, env)));
            m.compact_step(&mut Step::Return(Val::Unit));
            assert_eq!(m.nat(&deep), Ok(888));
        }).unwrap();
    }

    #[test]
    fn young_collection_offsets_big_numbers_and_recursive_cells() {
        with_machine(&GlobalCtx::new(vec![]), &Prims::new(), &Csimp::new(), 1_000, |m| {
            let base = m.alloc_code(Code::Nat(0));
            let step = m.alloc_code(Code::Var(1));
            let pred = m.alloc_code(Code::ElimNat { base, step, scrut: base, owner: 0 });
            let tree_step = m.alloc_code(Code::Var(0));
            let make = |n: u128| {
                let child = m.done_nat(n);
                let (_, env) = m.elim_tree(Tree::Tuple, tree_step, Env::EMPTY,
                    Val::Sup(UNIT_NODE, child)).unwrap();
                let ih = m.wrap_handle(m.lookup(env, 0).unwrap());
                let rec = m.wrap_handle(m.alloc_nat_rec(pred, Env::EMPTY, n));
                (ih, rec)
            };
            let large = 1u128 << 90;
            let older = make(large);
            m.compact_step(&mut Step::Return(Val::Unit));
            m.done_nat(large + 1); // garbage in the young suffix
            let younger = make(large + 2);
            m.compact_step(&mut Step::Return(Val::Unit));
            for ((ih, rec), n) in [(older, large), (younger, large + 2)] {
                let Val::Ih(i) = m.force_node(m.unwrap_handle(ih)).unwrap() else { panic!() };
                let child = m.ih_arena.borrow()[i as usize].children;
                assert_eq!(m.val_nat(m.force_node(child).unwrap()), Some(n));
                assert_eq!(m.nat_u128(&rec), Ok(n - 1));
            }
        }).unwrap();
    }

    #[test]
    fn mid_evaluation_compaction_bounds_arena_in_long_loop() {
        // Strict tail-accumulating loop:
        // `elim_Nat(n, λacc. acc, λ_ ih acc. elim_Nat(acc, ih 1, λp _. ih (Succ (Succ p)))) 10`
        // forces `acc` before each recursive call so live memory stays O(1)
        // while allocating hundreds of thousands of intermediate thunks/envs
        // inside a single `eval_drive` call.
        let psi = GlobalCtx::new(vec![]);
        with_machine(&psi, &Prims::new(), &Csimp::new(), 5_000_000, |m| {
            let n = 40_000u64;
            let base = lam(Term::Var(LocalVar(0)));
            let step = lam(Term::ElimNat {
                level: z(),
                motive: rty(Type::Nat),
                // Inside `step`: Var(0) = acc, Var(1) = ih, Var(2) = prev.
                base: rt(app(Term::Var(LocalVar(1)), nat_lit(1))),
                // Inside inner step: Var(0) = inner_ih, Var(1) = p, Var(2) = acc, Var(3) = ih.
                step: rt(app(
                    Term::Var(LocalVar(3)),
                    Term::Succ(rt(Term::Succ(rt(Term::Var(LocalVar(1)))))),
                )),
                scrut: rt(Term::Var(LocalVar(0))),
            });
            let elim = Term::ElimNat {
                level: z(),
                motive: rty(Type::Pi {
                    dom_level: z(),
                    cod_level: z(),
                    dom: rty(Type::Nat),
                    cod: rty(Type::Nat),
                }),
                base: rt(base),
                step: rt(step),
                scrut: rt(nat_lit(n)),
            };
            let outer = m.term(nat_lit(777));
            let expr = m.term(app(elim, nat_lit(10)));
            // Force frequent mid-evaluation compaction.
            m.compact_floor.set(2_000);
            m.next_compact_thunks.set(2_000);
            m.next_compact_envs.set(2_000);

            assert_eq!(m.nat(&expr), Ok(n + 10));
            // External handle created before mid-evaluation compaction stays valid.
            assert_eq!(m.nat(&outer), Ok(777));
            // Arena stayed bounded across dozens of mid-evaluation Cheney cycles.
            assert!(
                m.thunks.borrow().len() < 4_000,
                "mid-evaluation compaction did not bound thunks: {}",
                m.thunks.borrow().len()
            );
        })
        .unwrap();
    }

    #[test]
    fn prim_trust_check_applies_curried_body() {
        // Global 0: curried `Nat::add = λa. λb. elim_Nat(a, b, λ_ ih. Succ ih)`
        // with an empty local context, exercising `written_at` pushing `ApplyArg`
        // frames during `trusted()` verification.
        let empty_ctx = LocalCtx { base: CtxBase::Nil, entries: Vec::new().into() };
        let add_body = lam(lam(Term::ElimNat {
            level: z(),
            motive: rty(Type::Nat),
            base: rt(Term::Var(LocalVar(0))),
            step: rt(Term::Succ(rt(Term::Var(LocalVar(0))))),
            scrut: rt(Term::Var(LocalVar(1))),
        }));
        let psi = GlobalCtx::new(vec![GlobalBinding::Tm {
            ctx: empty_ctx,
            layer: Layer::Code,
            ty: rty(Type::Nat),
            level: z(),
            body: Some(rt(add_body)),
        }]);
        let mut prims = Prims::new();
        prims.insert(0, Prim::Add);

        with_machine(&psi, &prims, &Csimp::new(), 10_000, |m| {
            let add_g = Term::GlobalTm {
                var: GlobalVar::constant(0),
                subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] },
            };
            // Large operands that would blow past 10_000 fuel if `Prim::Add`
            // were not recognized as trusted.
            let call = m.term(app(app(add_g, nat_lit(1_000_000)), nat_lit(2_000_000)));
            assert!(m.body_reads().is_empty());
            assert_eq!(m.nat(&call), Ok(3_000_000));
            assert_eq!(m.body_reads(), vec![0]);
            assert!(m.work.borrow().is_empty(), "work stack leaked frames after trusted()");
        })
        .unwrap();
    }

    #[test]
    fn csimp_redirects_globals_transitively_and_hits_prims() {
        // Global 0: slow unary `f = λx. elim_Nat(x, 0, λ_ ih. Succ ih)` (identity, O(n))
        // Global 1: fast unary `g = λx. x` (O(1))
        // Global 2: even-faster alias `h = λx. x` (O(1))
        // Global 3: `add_slow = λa. λb. elim_Nat(a, b, λ_ ih. Succ ih)`
        // Global 4: `add_prim = λa. λb. elim_Nat(a, b, λ_ ih. Succ ih)` (registered as Prim::Add)
        let empty_ctx = || LocalCtx { base: CtxBase::Nil, entries: Vec::new().into() };
        let nat_fn = rty(Type::Pi {
            dom_level: z(),
            cod_level: z(),
            dom: rty(Type::Nat),
            cod: rty(Type::Nat),
        });
        let slow_id = lam(Term::ElimNat {
            level: z(),
            motive: rty(Type::Nat),
            base: rt(Term::Zero),
            step: rt(Term::Succ(rt(Term::Var(LocalVar(0))))),
            scrut: rt(Term::Var(LocalVar(0))),
        });
        let fast_id = lam(Term::Var(LocalVar(0)));
        let add_body = lam(lam(Term::ElimNat {
            level: z(),
            motive: rty(Type::Nat),
            base: rt(Term::Var(LocalVar(0))),
            step: rt(Term::Succ(rt(Term::Var(LocalVar(0))))),
            scrut: rt(Term::Var(LocalVar(1))),
        }));
        let psi = GlobalCtx::new(vec![
            GlobalBinding::Tm { ctx: empty_ctx(), layer: Layer::Code, ty: Rc::clone(&nat_fn), level: z(), body: Some(rt(slow_id)) },
            GlobalBinding::Tm { ctx: empty_ctx(), layer: Layer::Code, ty: Rc::clone(&nat_fn), level: z(), body: Some(rt(fast_id.clone())) },
            GlobalBinding::Tm { ctx: empty_ctx(), layer: Layer::Code, ty: Rc::clone(&nat_fn), level: z(), body: Some(rt(fast_id)) },
            GlobalBinding::Tm { ctx: empty_ctx(), layer: Layer::Code, ty: rty(Type::Nat), level: z(), body: Some(rt(add_body.clone())) },
            GlobalBinding::Tm { ctx: empty_ctx(), layer: Layer::Code, ty: rty(Type::Nat), level: z(), body: Some(rt(add_body)) },
        ]);
        let mut prims = Prims::new();
        prims.insert(4, Prim::Add);
        let mut csimp = Csimp::new();
        // Transitive chain 0 -> 1 -> 2, and 3 -> 4 (which is a Prim).
        csimp.insert(0, 1);
        csimp.insert(1, 2);
        csimp.insert(3, 4);

        with_machine(&psi, &prims, &csimp, 5_000, |m| {
            let g0 = Term::GlobalTm {
                var: GlobalVar::constant(0),
                subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] },
            };
            let g3 = Term::GlobalTm {
                var: GlobalVar::constant(3),
                subst: LocalSubst { tail: SubstTail::Empty, terms: vec![] },
            };
            // Calling `0` at 1_000_000 would exceed 5_000 fuel without csimp.
            let id_call = m.term(app(g0, nat_lit(1_000_000)));
            assert_eq!(m.nat(&id_call), Ok(1_000_000));
            // Calling `m.global(0)` directly also redirects to `2`.
            let direct = m.apply(&m.global(0), &m.number(1_000_000));
            assert_eq!(m.nat(&direct), Ok(1_000_000));
            // Calling `3` redirects to `4` which runs as `Prim::Add`.
            let add_call = m.term(app(app(g3, nat_lit(1_000_000)), nat_lit(2_000_000)));
            assert_eq!(m.nat(&add_call), Ok(3_000_000));
            assert_eq!(m.body_reads(), vec![0, 1, 2, 3, 4]);
        })
        .unwrap();
    }
}
