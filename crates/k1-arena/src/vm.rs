//! Call-by-need stack bytecode VM for WHNF evaluation in `k1-arena`.
//!
//! Targets closed computational proofs (`bv_decide`, `BitVec`/`u64` loops,
//! `native::examples::*`, `std::crypto::{aes,gcm}`, `List::rec` spines) while
//! preserving exact K1 call-by-need reduction semantics:
//! - Demanded operands (eliminator scrutinees, `FastOp`/`WordOp` inputs,
//!   `StructProj` targets) evaluate strictly with unboxed `u64` `Nat`/`Word`.
//! - Non-demanded operands (`App` args, `Ctor`/`Pair` fields, `ElimNat`
//!   branches/IHs, `Rec` IHs) stay lazy `VmThunk`s updated in place on first
//!   force — opaque or unused proof fields are never forced and read back to
//!   NbE untouched.
//! - An unsupported term (coinductive `Proj`, higher-order
//!   `FieldDecl::Rec` telescopes, stuck `DivMod`) cleanly returns `Bail` without
//!   mutating NbE state, charging spent VM fuel and falling back to `value.rs`.
//! - When `Arena::doubts` is enabled, every VM result is re-run through NbE and
//!   compared via `Checker::same_result` (`recheck.rs`), panicking on any drift.
use super::*;
use fast::Parts;
use value::{Ls, N, Num, Src, T, V, Val};
use words::{MAX_WIDTH, Want, Word, WordOp};

#[path = "vm/collect.rs"]
mod collect;

const MAX_VM_FRAMES: usize = 1 << 20;
const MAX_VM_CONTS: usize = 1 << 22;
const MAX_VM_HEAP: usize = 1 << 25;
const MAX_VM_THUNKS: usize = 1 << 24;
const PERSIST_HEAP_WATERMARK: usize = (1 << 24) + (1 << 23);
const PERSIST_THUNK_WATERMARK: usize = (1 << 23) + (1 << 22);

// 4-bit tag in top bits [63:60], 60-bit payload in [59:0].
const TAG_SHIFT: u32 = 60;
const PAYLOAD_MASK: u64 = (1u64 << TAG_SHIFT) - 1;

const TAG_NAT_SMALL: u64 = 0;   // payload = u64 < 2^60
const TAG_NAT_BIG: u64 = 1;     // payload = heap idx: [len, limb_0..limb_{len-1}]
const TAG_WORD_INLINE: u64 = 2; // payload = (fam_idx:5 << 55) | (width:7 << 48) | bits:48
const TAG_WORD64: u64 = 3;      // payload = heap idx: [fam_id | (width << 32), bits]
const TAG_WORD_BIG: u64 = 4;    // payload = heap idx: [fam_id | (width << 32), len, limbs...]
const TAG_NULLARY: u64 = 5;     // payload = const_id (0 args, ls == 0)
const TAG_ATOM: u64 = 6;        // payload = (tag:u32 << 32) | level_id:u32
const TAG_CTOR: u64 = 7;        // payload = heap idx: [id | (argc << 32), ls, args...]
const TAG_PAIR: u64 = 8;        // payload = heap idx: [ty, fst, snd]
const TAG_CLOSURE: u64 = 9;     // inline, or heap idx: [unit | chunk<<32 | applied<<48, ls | len<<32, caps..., args...]
const INLINE_CLOSURE: u64 = 1 << 59;
const _: () = assert!((MAX_VM_HEAP as u64) < INLINE_CLOSURE);
const TAG_THUNK: u64 = 10;      // payload = thunk_idx
const TAG_PLUS: u64 = 11;       // payload = heap idx: [nat_val, rest_val | PLUS_EXACT]
const PLUS_EXACT: u64 = u64::MAX;
const TAG_NODE: u64 = 12;       // payload = heap idx: [tag | (arity << 32), kids...]
const TAG_PAP: u64 = 13;        // payload = heap idx: [id | (argc << 32), ls, args...]
const TAG_BIND: u64 = 14;       // payload = heap idx: [tag | (unit_idx << 32), chunk | (ls << 32), dom_val, cap_len, caps...]
const TAG_NBE: u64 = 15;        // payload = NbE T(u32) (unforced or already settled)

const INLINE_WORD_MAX_BITS: u32 = 48;
const INLINE_WORD_BITS_MASK: u64 = (1u64 << INLINE_WORD_MAX_BITS) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
struct VmVal(u64);

impl VmVal {
    #[inline]
    fn new(tag: u64, payload: u64) -> Self {
        debug_assert!(payload <= PAYLOAD_MASK);
        Self((tag << TAG_SHIFT) | payload)
    }
    #[inline]
    fn tag(self) -> u64 { self.0 >> TAG_SHIFT }
    #[inline]
    fn payload(self) -> u64 { self.0 & PAYLOAD_MASK }
    #[inline]
    fn nat_small(n: u64) -> Self { Self::new(TAG_NAT_SMALL, n) }
    #[inline]
    fn nullary(id: u32) -> Self { Self::new(TAG_NULLARY, u64::from(id)) }
    #[inline]
    fn atom(tag: Tag, level: u32) -> Self {
        Self::new(TAG_ATOM, (u64::from(tag as u32) << 32) | u64::from(level))
    }
    #[inline]
    fn thunk(idx: u32) -> Self { Self::new(TAG_THUNK, u64::from(idx)) }
    #[inline]
    fn nbe(t: T) -> Self { Self::new(TAG_NBE, u64::from(t.0)) }
    #[inline]
    fn is_lazy(self) -> bool { matches!(self.tag(), TAG_THUNK | TAG_NBE) }

    /// The caller appends exactly `len` captures and supplied arguments.
    /// An empty environment fits in the payload when the universe list
    /// fits in eleven bits. Keep the full index in all other cases.
    #[inline]
    fn begin_closure(heap: &mut Vec<u64>, unit: u32, chunk: u16, ls: Ls, applied: u16, len: usize) -> VmResult<Self> {
        let code = u64::from(unit) | (u64::from(chunk) << 32);
        if len == 0 && ls < 1 << 11 {
            debug_assert_eq!(applied, 0);
            return Ok(Self::new(TAG_CLOSURE, INLINE_CLOSURE | code | (u64::from(ls) << 48)));
        }
        let off = heap.len();
        if off + 2 + len > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)) }
        heap.push(code | (u64::from(applied) << 48));
        heap.push(u64::from(ls) | ((len as u64) << 32));
        Ok(Self::new(TAG_CLOSURE, off as u64))
    }

    /// Code, levels, number of supplied arguments and the environment.
    #[inline]
    fn closure(self, heap: &[u64]) -> (u32, u16, Ls, u16, std::ops::Range<usize>) {
        debug_assert_eq!(self.tag(), TAG_CLOSURE);
        let p = self.payload();
        if p & INLINE_CLOSURE != 0 {
            return (p as u32, (p >> 32) as u16, ((p ^ INLINE_CLOSURE) >> 48) as u32, 0, 0..0);
        }
        let off = p as usize;
        let (code, env) = (heap[off], heap[off + 1]);
        let start = off + 2;
        (code as u32, (code >> 32) as u16, env as u32, (code >> 48) as u16, start..start + (env >> 32) as usize)
    }
}

/// Internal VM error distinguishing clean fallback to NbE from hard kernel errors.
enum VmErr {
    Bail,
    Hard(Error),
}
impl From<Error> for VmErr {
    #[inline]
    fn from(e: Error) -> Self { VmErr::Hard(e) }
}
type VmResult<T> = std::result::Result<T, VmErr>;

/// Cached compiled entry in `Arena::vm_code`.
#[derive(Debug)]
pub(in crate::arena) enum VmDef {
    Skip,
    Compiled(Arc<CompiledUnit>),
}

#[derive(Debug)]
pub(in crate::arena) struct CompiledUnit {
    chunks: Box<[Chunk]>,
    code: Box<[VmOp]>,
    nat_consts: Box<[NatConst]>,
    level_lists: Box<[Box<[u32]>]>,
    branch_sites: Box<[BranchRecSite]>,
    proj_sites: Box<[ProjSite]>,
    proj_stuck_args: Box<[StuckProjArg]>,
    switch_sites: Box<[SwitchRecSite]>,
    fast_sites: Box<[FastSite]>,
    lazy_specs: Box<[LazySpec]>,
}

#[derive(Debug)]
struct LazySpec {
    expr: E,
    cap_from_parent: Box<[u16]>,
    cap_db: Box<[u16]>,
    orig_loose: u32,
}

#[derive(Clone, Copy, Debug)]
struct FastSite {
    id: u32,
    op: Op,
    wt: Option<WordType>,
    argc: u16,
}

#[derive(Clone, Copy, Debug)]
struct ProjSite {
    id: u32,
    ctor: u32,
    lvl: u16,
    params: u16,
    field: u16,
    extra_argc: u16,
    stuck_args: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StuckProjArg {
    Slot(u16),
    Closed(E),
    Lazy(u16),
}

struct DivModPack {
    ctor_id: u32,
    ls: Ls,
    prefix: Box<[VmVal]>,
}

#[derive(Clone, Copy, Debug)]
struct SwitchRecSite {
    id: u32,
    lvl: u16,
    params: u16,
    prefix: u16,
    indices: u16,
    argc: u16,
}

/// A branch during compilation. A field not absorbed by a lambda
/// is applied to the result. A skipped hypothesis must never be read.
struct Minor {
    ctor: u32,
    expr: E,
    body: E,
    count: u16,
    absorbed: u16,
    skipped_ihs: u16,
}

#[derive(Debug)]
struct BranchRecArm {
    ctor_id: u32,
    field_count: u16,
    chunk: u16,
    absorbed: u16,
}

#[derive(Debug)]
struct BranchRecSite {
    params: u16,
    prefix: u16,
    indices: u16,
    extra_argc: u16,
    arms: Box<[BranchRecArm]>,
    stuck_chunk: u16,
}

#[derive(Debug)]
enum NatConst {
    Small(u64),
    Big(Box<[u64]>),
}

const MEMO_NONE: u8 = 0;
const MEMO_LOOP: u8 = 1;
const MEMO_CALL: u8 = 2;

const UNIT_MEMO_OFF: u8 = 0;
const UNIT_MEMO_ACTIVE: u8 = 255;
const UNIT_MEMO_CALL_LIMIT: u8 = 8;
const UNIT_MEMO_LOOP_LIMIT: u8 = 32;

#[derive(Debug)]
struct Chunk {
    code_start: u32,
    code_len: u32,
    arity: u16,
    cap_count: u16,
    shared_count: u16,
    /// Memoization eligibility (`MEMO_NONE`, `MEMO_LOOP`, or `MEMO_CALL`).
    memo: u8,
    /// True when compiled from an NbE `Val::Bind { tag: Lam, body, .. }` without the outer `Lam` node.
    is_lam_body: bool,
    /// Original arena expression (for escaping closure/thunk/bind readback).
    orig_expr: E,
    /// For each capture `0..cap_count`: which slot in the parent frame to copy.
    /// Entries `0..cap_db.len()` are free de Bruijn variables; `cap_db.len()..cap_count`
    /// are pre-shared DAG thunks captured from the parent chunk.
    cap_from_parent: Box<[u16]>,
    /// For each real variable capture `0..cap_db.len()`: its de Bruijn index in `orig_expr`.
    cap_db: Box<[u16]>,
    /// `loose_bvars` of `orig_expr`.
    orig_loose: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NatMode {
    General,
    CaseOnly,
    SuccStep,
    /// `add_step` with addend compiled into child chunk `chunk_idx`.
    AddStep(u16),
    PairedStep,
}

#[derive(Clone, Copy, Debug)]
enum VmOp {
    LoadSlot(u16),
    LoadForce(u16),
    StoreShared(u16),
    PopSlot(u16),
    PushNat(u32),
    PushNatConst(u16),
    PushAtom(Tag, u32),
    PushNullary(u32),
    PushAst(E),
    MakeThunk(u16),
    MakeLazyAst(u16),
    MakeClosure(u16),
    MakeBind(Tag, u16),
    MakeCtor { id: u32, lvl: u16, argc: u16 },
    MakePap { id: u32, lvl: u16, argc: u16 },
    MakePair,
    MakeSucc,
    MakeNode(Tag, u8),
    CallDef { id: u32, lvl: u16, argc: u16, tail: bool },
    FastCall { site: u16, tail: bool },
    CallChunk { chunk: u16, argc: u16, tail: bool },
    Apply { argc: u16, tail: bool },
    Force,
    Fst { tail: bool },
    Snd { tail: bool },
    StructProj { site: u16, tail: bool },
    SwitchRec { site: u16, tail: bool },
    BranchRec { site: u16, tail: bool },
    SwitchNat { mode: NatMode, argc: u16, tail: bool },
    ElimJ { tail: bool },
    ElimSquash { tail: bool },
    UnsquashEmpty { tail: bool },
    Bail,
    Return,
}
const _: () = assert!(std::mem::size_of::<VmOp>() <= 12);

/// Lazy call-by-need cell in `VmRuntime::thunks` (24 bytes).
#[derive(Clone, Copy, Debug)]
enum VmThunk {
    Done(VmVal),
    BlackHole,
    /// Closed arena expression evaluated lazily on first force.
    Ast { expr: E, ls: Ls },
    /// An open term retains the exact NbE environment, including its levels.
    /// It never enters the closed-expression or gate caches.
    OpenAst { expr: E, env: N },
    /// Compiled chunk thunk capturing values from `heap[cap_off..cap_off+cap_len]`.
    Chunk { unit: u32, chunk: u16, cap_len: u16, ls: Ls, cap_off: u32 },
    /// Uncompiled large open subexpression (e.g. proof or cold branch) compiled on first force.
    LazyAst { unit: u32, spec: u16, ls: Ls, cap_off: u32 },
    /// Lazy recursive `ElimNat(motive, base, step, pred)` stored at `heap[off..off+4]`.
    ElimNat { off: u32, mode: NatMode },
    /// Lazy induction hypothesis. The constructor fields already live on
    /// the heap, so the recursive argument is the field at `field_idx`.
    RecIh { rec_env: u32, ctor: VmVal, params: u16, field_idx: u16, member: u16 },
    /// Lazy `App(f, x)` created by `mul_stuck` or readback helpers.
    App { f: VmVal, x: VmVal },
    /// Lazy `Fst(p)` / `Snd(p)` lifted from NbE `Src::Node(Fst | Snd, _)`.
    ProjPair { p: VmVal, is_snd: bool },
}
const _: () = assert!(std::mem::size_of::<VmThunk>() <= 24);

#[derive(Clone, Copy, Debug)]
struct VmFrame {
    unit: u32,
    pc: u32,
    ls: Ls,
    slot_base: u32,
}

/// Continuation frame on `VmRuntime::conts` (24 bytes).
#[derive(Clone, Copy, Debug)]
enum VmCont {
    /// Update `thunks[idx]` with returned value and continue.
    Update(u32),
    /// Apply returned value to one lazy argument.
    ApplyArg(VmVal),
    /// Collapse chained `Plus` / `Succ` layers into a single numeral (for `force_nat` & demanded numbers).
    TotalNat { acc: VmVal, orig: VmVal },
    /// Waiting for `Fst` or `Snd` scrutinee.
    ProjPair(bool),
    /// Waiting for `StructProj` scrutinee; `args_off` holds `[id | (argc<<32), ls, all_args...]`.
    StructProj { ctor: u32, params: u16, field: u16, args_off: u32 },
    /// Waiting for `SwitchRec` scrutinee; `args_off` holds `[id | (argc<<32), ls, prefix_and_indices_and_extra...]`.
    SwitchRec { params: u16, prefix: u16, indices: u16, args_off: u32, rec_env: Option<u32> },
    /// Waiting for `SwitchNat` scrutinee; `off` holds `[motive, base, step, orig_target]`.
    SwitchNat { mode: NatMode, off: u32 },
    /// Waiting for `AddStep`'s invariant addend `c`; `off` holds `[motive, base, step, target]`.
    AddStepConst(u32),
    /// Waiting for `AddStep`'s target; `off` holds `[motive, base, step, addend, orig_target]`.
    AddStepTarget(u32),
    /// Waiting for `PairedStep`'s second argument `y`; `off` holds `[motive, base, step, orig_x, x, orig_y]`.
    PairedSecond(u32),
    /// Waiting for `ElimJ` equality proof; `off` holds `[motive, base, orig_eq]`.
    ElimJ(u32),
    /// Waiting for `ElimSquash` proof; `off` holds `[motive, f, orig_sq]`.
    ElimSquash(u32),
    /// Waiting for `UnsquashEmpty` proof.
    UnsquashEmpty(VmVal),
    /// Waiting for an argument of `FastOp(id, op)`; `args_off_step = args_off | (step << 28)`.
    FastOp { id: u32, op: Op, args_off_step: u32 },
    /// Packing a `cons`-chain word for `Want::Word`; `off` holds
    /// `[family | (bits_off << 32), width | ((reading_bit as u64) << 32), orig, cur_cons]`.
    WholeWord(u32),
    /// Evaluating one gate pair case `(0..4)` for `WordOp::Zip`;
    /// `packed = case_idx | (mask_cases << 8) | (out_bits << 16)`.
    ZipGate { id: u32, family: u32, args_off: u32, packed: u32 },
    /// Record result of an expensive `Def` call if it spent >= 16 fuel ticks.
    MemoCall { start_rem: u64 },
    /// Resume caller bytecode frame.
    ReturnFrame(VmFrame),
}
const _: () = assert!(std::mem::size_of::<VmCont>() <= 24);

const MAX_CALL_MEMO: usize = 32768;
const MAX_BIG_NAT_INTERN: usize = 4096;
const MAX_DIVMOD_MEMO: usize = 4096;

#[derive(Clone, Copy, Debug, Eq)]
struct CallKey {
    unit: u32,
    ls: Ls,
    argc: u8,
    args: [u64; 6],
}

impl PartialEq for CallKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.unit == other.unit
            && self.ls == other.ls
            && self.argc == other.argc
            && self.args[..usize::from(self.argc)] == other.args[..usize::from(self.argc)]
    }
}

impl std::hash::Hash for CallKey {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(u64::from(self.unit) | (u64::from(self.ls) << 32));
        state.write_u8(self.argc);
        for &a in &self.args[..usize::from(self.argc)] {
            state.write_u64(a);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum GateKey {
    Ast(u32, E, Ls),
    Closure(u32, u32, u16, Ls),
}

#[inline(always)]
fn apply_gate_u64(out_bits: u8, a: u64, b: u64) -> u64 {
    let mut r = 0u64;
    if (out_bits & 1) != 0 { r |= !a & !b; }
    if (out_bits & 2) != 0 { r |= a & !b; }
    if (out_bits & 4) != 0 { r |= !a & b; }
    if (out_bits & 8) != 0 { r |= a & b; }
    r
}

/// Little-endian limbs in a register, the VM heap, or a borrowed slice.
/// A heap index names the length just before the limbs. The view only
/// lives for one instruction, never across a collection.
#[derive(Clone, Copy)]
enum Digits<'src> {
    One(u64),
    Stored(usize),
    Slice(&'src [u64]),
}

impl Digits<'_> {
    #[inline]
    fn get<'a>(&'a self, heap: &'a [u64]) -> &'a [u64] {
        match self {
            Self::One(0) => &[],
            Self::Slice(xs) => xs,
            Self::One(x) => std::slice::from_ref(x),
            Self::Stored(off) => &heap[off + 1..off + 1 + heap[*off] as usize],
        }
    }
}

/// Bit i is set if and only if a position in the mask has input pair i.
/// Unused high bits must not make a lazy gate evaluate another case.
#[inline]
fn gate_cases(a: u64, b: u64, mask: u64) -> u8 {
    u8::from(!a & !b & mask != 0)
        | (u8::from(a & !b & mask != 0) << 1)
        | (u8::from(!a & b & mask != 0) << 2)
        | (u8::from(a & b & mask != 0) << 3)
}

const DEF_UNLOADED: u32 = u32::MAX;
const DEF_FAST: u32 = u32::MAX - 1;

/// Reusable runtime tables kept on `value::Values` across `try_vm_force` calls
/// within a single transaction so DAG-shared thunks, closed results, and
/// memoized calls survive across sibling `def_eq` forces.
#[derive(Default)]
pub(super) struct VmRuntime {
    #[cfg(test)]
    tail_steps: usize,
    /// Units referenced during this transaction (`unit_idx -> Arc<CompiledUnit>`).
    units: Vec<Arc<CompiledUnit>>,
    /// Adaptive memo state per unit (`UNIT_MEMO_OFF`, `1..=limit` probing, `UNIT_MEMO_ACTIVE`).
    unit_memo_state: Vec<u8>,
    unit_ids: HashMap<u32, u32>,
    /// Direct-indexed `def_id -> unit_idx` (or `DEF_FAST` / `DEF_UNLOADED`) for O(1) zero-hash `CallDef`.
    def_to_unit: Vec<u32>,
    /// Anonymous closed lambdas compiled on demand during this transaction (`expr -> unit_idx`).
    anon_lam_ids: HashMap<E, u32>,
    /// Open `Src::Term(e, env)` chunks compiled on demand during this transaction (`expr -> unit_idx`).
    anon_open_ids: HashMap<E, u32>,
    /// Lifted NbE `Val::Bind { tag: Lam, body, .. }` chunks compiled on demand (`body -> unit_idx`).
    anon_lam_body_ids: HashMap<E, u32>,
    /// Compiled higher-order `Rec` inductive-hypothesis templates (`(ctor_id, field_idx) -> unit_idx`).
    rec_ih_units: HashMap<(u32, u16), u32>,
    /// Bump heap for multi-word `VmVal` payloads (`u64` words), persisted within a transaction.
    pub(in crate::arena) heap: Vec<u64>,
    /// Flat frame local/capture/shared slots (per-call execution stack).
    slots: Vec<VmVal>,
    /// Operand stack (per-call execution stack).
    stack: Vec<VmVal>,
    /// Continuation stack (per-call execution stack).
    conts: Vec<VmCont>,
    /// LIFO payload stack for ephemeral continuation frames (truncated on pop, never leaks `heap`).
    cont_args: Vec<u64>,
    /// Lazy call-by-need thunks, persisted within a transaction.
    thunks: Vec<VmThunk>,
    /// Dynamic word-family table (`fam_idx < 32` for `TAG_WORD_INLINE`), persisted per transaction.
    word_fams: Vec<(u32, WordType)>,
    /// Dynamic `(caller_ls, unit, lvl_idx)` memo for polymorphic calls, persisted per transaction.
    ls_memo: HashMap<(Ls, u32, u16), Ls>,
    /// Memoized 2-bit truth tables `(known_mask, out_bits)` for closed `WordOp::Zip` gates, persisted per transaction.
    gate_memo: HashMap<GateKey, (u8, u8)>,
    /// Intern naturals longer than two limbs for the call and division caches.
    big_nat_intern: HashMap<Box<[u64]>, VmVal>,
    /// Memo table for multi-limb `Nat::divmod` results (`(a.0, b.0) -> (q, r)`).
    divmod_memo: HashMap<(u64, u64), (VmVal, VmVal)>,
    /// Cached constructor packing `(ctor_id, ls, prefix)` for `Op::DivMod` definitions.
    divmod_pack: HashMap<u32, Option<DivModPack>>,
    /// Memo table for expensive `Def` calls (`>= 16` fuel ticks), 2-generational so it never freezes.
    call_memo: HashMap<CallKey, VmVal>,
    call_memo_prev: HashMap<CallKey, VmVal>,
    /// LIFO stack of pending `CallKey`s matching `VmCont::MemoCall`.
    call_memo_stack: Vec<CallKey>,
    /// Scratch buffer for packing `Word` bits without allocating a `Vec` per word.
    pack_bits: Vec<u64>,
    /// Closed AST thunk sharing within the transaction (matches `value.rs`'s `closed` map).
    closed_ast: HashMap<(E, Ls), VmVal>,
    /// Forced closed AST thunks `(expr, ls, thunk_idx)` to write back to `Values::closed`.
    ast_to_writeback: Vec<(E, Ls, u32)>,
    /// Memoized lifts of `TAG_NBE(t)` within the transaction, plus per-call writeback list.
    nbe_lifted: HashMap<T, VmVal>,
    /// Reverse map from NbE thunks produced by `readback_val` back to their live VM thunk.
    t_to_vm: HashMap<T, VmVal>,
    nbe_to_writeback: Vec<(T, VmVal)>,
    /// Reusable scratch buffers to eliminate per-op `Vec`/`HashMap` heap allocations.
    scratch_args: Vec<VmVal>,
    scratch_caps: Vec<VmVal>,
    scratch_extra: Vec<VmVal>,
    scratch_rec_fields: Vec<(u16, u16, bool)>,
    /// The prefix and constructor of the last two branching recursive
    /// calls. Only used to choose when to let NbE do the work.
    branches: [Option<(u32, VmVal)>; 2],
    scratch_wb: Vec<(T, V)>,
    scratch_closed_wb: Vec<(E, Ls, V)>,
    readback_memo: HashMap<u32, T>,
    /// Memoized readback for immutable heap-backed `VmVal`s (`VmVal.0 -> V / T`).
    val_rb_v: HashMap<u64, V>,
    val_rb_t: HashMap<u64, T>,
    /// LIFO stack of currently black-holed thunks `(idx, original)` for lossless `Bail` unwind.
    blackholes: Vec<(u32, VmThunk)>,
    dirty: bool,
}

const MAX_CLOSED_WB: usize = 4096;

impl VmRuntime {
    /// Mark thunk `idx` as `BlackHole`, saving its prior state for lossless `Bail` unwind,
    /// and push `VmCont::Update(idx)`.
    #[inline]
    fn enter_thunk(&mut self, idx: u32) {
        let orig = self.thunks[idx as usize];
        self.blackholes.push((idx, orig));
        self.thunks[idx as usize] = VmThunk::BlackHole;
        self.conts.push(VmCont::Update(idx));
    }

    /// Restore any active `BlackHole`s and clear ephemeral eval stacks without
    /// discarding persistent heap, thunks, or memo caches.
    fn unwind_bail(&mut self) {
        while let Some((idx, orig)) = self.blackholes.pop() {
            self.thunks[idx as usize] = orig;
        }
        self.clear_eval_stacks();
    }

    /// Clear only the per-call execution stacks while keeping the persistent
    /// bump heap, thunks, `closed_ast`, `t_to_vm`, `nbe_lifted`, `call_memo`,
    /// and `readback_memo` alive across sibling `try_vm_force` calls.
    fn clear_eval_stacks(&mut self) {
        self.branches = [None; 2];
        self.slots.clear();
        self.stack.clear();
        self.conts.clear();
        self.cont_args.clear();
        if !self.blackholes.is_empty() { self.blackholes.clear(); }
        if !self.call_memo_stack.is_empty() { self.call_memo_stack.clear(); }
        if !self.pack_bits.is_empty() { self.pack_bits.clear(); }
        if !self.ast_to_writeback.is_empty() { self.ast_to_writeback.clear(); }
        if !self.nbe_to_writeback.is_empty() { self.nbe_to_writeback.clear(); }
        if self.slots.capacity() > (1 << 18) { self.slots.shrink_to(1 << 14); }
        if self.conts.capacity() > (1 << 18) { self.conts.shrink_to(1 << 14); }
        if self.cont_args.capacity() > (1 << 20) { self.cont_args.shrink_to(1 << 14); }
        if self.stack.capacity() > (1 << 16) { self.stack.shrink_to(1 << 12); }
        if self.pack_bits.capacity() > (1 << 12) { self.pack_bits.shrink_to(1 << 10); }
    }

    /// Fully reset persistent heap/thunks/maps (used on hard error or when
    /// persistent tables approach capacity).
    fn reset_persistent(&mut self) {
        self.clear_eval_stacks();
        if !self.dirty { return; }
        self.dirty = false;
        self.heap.clear();
        self.thunks.clear();
        if !self.big_nat_intern.is_empty() { self.big_nat_intern.clear(); }
        if !self.divmod_memo.is_empty() { self.divmod_memo.clear(); }
        if !self.call_memo.is_empty() { self.call_memo.clear(); }
        if !self.call_memo_prev.is_empty() { self.call_memo_prev.clear(); }
        if !self.closed_ast.is_empty() { self.closed_ast.clear(); }
        if !self.nbe_lifted.is_empty() { self.nbe_lifted.clear(); }
        if !self.t_to_vm.is_empty() { self.t_to_vm.clear(); }
        if !self.readback_memo.is_empty() { self.readback_memo.clear(); }
        if !self.val_rb_v.is_empty() { self.val_rb_v.clear(); }
        if !self.val_rb_t.is_empty() { self.val_rb_t.clear(); }
        if self.heap.capacity() > (1 << 18) { self.heap.shrink_to(1 << 14); }
        if self.thunks.capacity() > (1 << 17) { self.thunks.shrink_to(1 << 13); }
        if self.closed_ast.capacity() > (1 << 15) { self.closed_ast.shrink_to(1 << 12); }
        if self.nbe_lifted.capacity() > (1 << 15) { self.nbe_lifted.shrink_to(1 << 12); }
        if self.t_to_vm.capacity() > (1 << 15) { self.t_to_vm.shrink_to(1 << 12); }
        if self.readback_memo.capacity() > (1 << 15) { self.readback_memo.shrink_to(1 << 12); }
        if self.val_rb_v.capacity() > (1 << 15) { self.val_rb_v.shrink_to(1 << 12); }
        if self.val_rb_t.capacity() > (1 << 15) { self.val_rb_t.shrink_to(1 << 12); }
    }

    #[inline]
    fn lookup_call_memo(&mut self, key: &CallKey) -> Option<VmVal> {
        if !self.call_memo.is_empty() && let Some(&v) = self.call_memo.get(key) {
            return Some(v);
        }
        if !self.call_memo_prev.is_empty() && let Some(&v) = self.call_memo_prev.get(key) {
            self.insert_call_memo(*key, v);
            return Some(v);
        }
        None
    }

    #[inline]
    fn insert_call_memo(&mut self, key: CallKey, val: VmVal) {
        if self.call_memo.len() >= MAX_CALL_MEMO {
            std::mem::swap(&mut self.call_memo, &mut self.call_memo_prev);
            self.call_memo.clear();
        }
        self.call_memo.insert(key, val);
    }

    #[inline]
    fn alloc_heap(&mut self, slice: &[u64]) -> VmResult<u32> {
        let off = self.heap.len();
        if off + slice.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        self.heap.extend_from_slice(slice);
        u32::try_from(off).map_err(|_| VmErr::Hard(Error::Overflow))
    }

    #[inline]
    fn alloc_thunk(&mut self, th: VmThunk) -> VmResult<VmVal> {
        let idx = self.thunks.len();
        if idx >= MAX_VM_THUNKS { return Err(VmErr::Hard(Error::Overflow)); }
        self.thunks.push(th);
        Ok(VmVal::thunk(idx as u32))
    }

    #[inline]
    fn alloc_ast_thunk(&mut self, expr: E, ls: Ls) -> VmResult<VmVal> {
        if let Some(&v) = self.closed_ast.get(&(expr, ls)) {
            return Ok(v);
        }
        let v = self.alloc_thunk(VmThunk::Ast { expr, ls })?;
        self.closed_ast.insert((expr, ls), v);
        Ok(v)
    }

    #[inline]
    fn alloc_elim_nat(&mut self, mode: NatMode, motive: VmVal, base: VmVal, step: VmVal, pred: VmVal) -> VmResult<VmVal> {
        let off = self.alloc_heap(&[motive.0, base.0, step.0, pred.0])?;
        self.alloc_thunk(VmThunk::ElimNat { off, mode })
    }

    #[inline]
    fn alloc_cont_args(&mut self, slice: &[u64]) -> VmResult<u32> {
        let off = self.cont_args.len();
        if off + slice.len() > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
        self.cont_args.extend_from_slice(slice);
        u32::try_from(off).map_err(|_| VmErr::Hard(Error::Depth))
    }

    #[inline]
    fn push_switch_nat(&mut self, mode: NatMode, motive: VmVal, base: VmVal, step: VmVal, orig_target: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, base.0, step.0, orig_target.0])?;
        self.conts.push(VmCont::SwitchNat { mode, off });
        Ok(())
    }

    #[inline]
    fn push_add_step_const(&mut self, motive: VmVal, base: VmVal, step: VmVal, target: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, base.0, step.0, target.0])?;
        self.conts.push(VmCont::AddStepConst(off));
        Ok(())
    }

    #[inline]
    fn push_add_step_target(&mut self, motive: VmVal, base: VmVal, step: VmVal, addend: VmVal, orig_target: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, base.0, step.0, addend.0, orig_target.0])?;
        self.conts.push(VmCont::AddStepTarget(off));
        Ok(())
    }

    #[inline]
    fn push_paired_second(&mut self, motive: VmVal, base: VmVal, step: VmVal, orig_x: VmVal, x: VmVal, orig_y: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, base.0, step.0, orig_x.0, x.0, orig_y.0])?;
        self.conts.push(VmCont::PairedSecond(off));
        Ok(())
    }

    #[inline]
    fn push_elim_j(&mut self, motive: VmVal, base: VmVal, orig_eq: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, base.0, orig_eq.0])?;
        self.conts.push(VmCont::ElimJ(off));
        Ok(())
    }

    #[inline]
    fn push_elim_squash(&mut self, motive: VmVal, f: VmVal, orig_sq: VmVal) -> VmResult<()> {
        let off = self.alloc_cont_args(&[motive.0, f.0, orig_sq.0])?;
        self.conts.push(VmCont::ElimSquash(off));
        Ok(())
    }

    #[inline]
    fn push_whole_word(&mut self, family: u32, orig: VmVal, cur_cons: VmVal, bits_off: u32, width: u32, reading_bit: bool) -> VmResult<()> {
        let w0 = u64::from(family) | (u64::from(bits_off) << 32);
        let w1 = u64::from(width) | (u64::from(reading_bit) << 32);
        let off = self.alloc_cont_args(&[w0, w1, orig.0, cur_cons.0])?;
        self.conts.push(VmCont::WholeWord(off));
        Ok(())
    }

    #[inline]
    fn push_fast_op(&mut self, id: u32, op: Op, args_off: u32, step: u8) {
        debug_assert!(args_off < (1 << 28) && step < 16);
        self.conts.push(VmCont::FastOp { id, op, args_off_step: args_off | (u32::from(step) << 28) });
    }

    #[inline]
    fn push_zip_gate(&mut self, id: u32, family: u32, args_off: u32, case_idx: u8, mask_cases: u8, out_bits: u8) {
        let packed = u32::from(case_idx) | (u32::from(mask_cases) << 8) | (u32::from(out_bits) << 16);
        self.conts.push(VmCont::ZipGate { id, family, args_off, packed });
    }

    #[inline]
    fn alloc_nat_u64(heap: &mut Vec<u64>, n: u64) -> VmResult<VmVal> {
        if n <= PAYLOAD_MASK {
            Ok(VmVal::nat_small(n))
        } else {
            let off = heap.len();
            if off + 2 > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
            heap.extend_from_slice(&[1, n]);
            let off = u32::try_from(off).map_err(|_| VmErr::Hard(Error::Overflow))?;
            Ok(VmVal::new(TAG_NAT_BIG, u64::from(off)))
        }
    }

    #[inline]
    fn alloc_nat_u128(heap: &mut Vec<u64>, n: u128) -> VmResult<VmVal> {
        let hi = (n >> 64) as u64;
        if hi == 0 { return Self::alloc_nat_u64(heap, n as u64) }
        let off = heap.len();
        if off + 3 > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        heap.extend_from_slice(&[2, n as u64, hi]);
        let off = u32::try_from(off).map_err(|_| VmErr::Hard(Error::Overflow))?;
        Ok(VmVal::new(TAG_NAT_BIG, u64::from(off)))
    }

    #[inline]
    fn make_nat_u64(&mut self, n: u64) -> VmResult<VmVal> {
        Self::alloc_nat_u64(&mut self.heap, n)
    }

    #[inline]
    fn make_nat_u128(&mut self, n: u128) -> VmResult<VmVal> {
        Self::alloc_nat_u128(&mut self.heap, n)
    }

    fn make_nat_limbs(&mut self, limbs: &[u64]) -> VmResult<VmVal> {
        self.make_nat_digits(Digits::Slice(limbs))
    }

    fn make_nat_digits(&mut self, digits: Digits<'_>) -> VmResult<VmVal> {
        Self::intern_nat_digits(&mut self.heap, &mut self.big_nat_intern, digits)
    }

    fn intern_nat_digits(
        heap: &mut Vec<u64>,
        big_nat_intern: &mut HashMap<Box<[u64]>, VmVal>,
        digits: Digits<'_>,
    ) -> VmResult<VmVal> {
        let limbs = digits.get(heap);
        let mut len = limbs.len();
        while len > 0 && limbs[len - 1] == 0 { len -= 1; }
        match len {
            0 => return Ok(VmVal::nat_small(0)),
            1 => {
                let w0 = limbs[0];
                return Self::alloc_nat_u64(heap, w0);
            }
            2 => {
                let pair = u128::from(limbs[0]) | (u128::from(limbs[1]) << 64);
                return Self::alloc_nat_u128(heap, pair);
            }
            _ => {}
        }
        if len > (1 << 14) { return Err(VmErr::Hard(Error::Overflow)); }
        if let Some(&v) = big_nat_intern.get(&limbs[..len]) { return Ok(v) }
        let off = heap.len();
        if off + 1 + len > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        heap.push(len as u64);
        match digits {
            Digits::Stored(i) => heap.extend_from_within(i + 1..i + 1 + len),
            Digits::Slice(xs) => heap.extend_from_slice(&xs[..len]),
            Digits::One(_) => unreachable!(),
        }
        let v = VmVal::new(TAG_NAT_BIG, off as u64);
        if big_nat_intern.len() < MAX_BIG_NAT_INTERN {
            big_nat_intern.insert(Box::from(&heap[off + 1..]), v);
        }
        Ok(v)
    }

    #[inline]
    fn register_word_fam(&mut self, family: u32, wt: WordType) -> Option<u8> {
        if let Some(i) = self.word_fams.iter().position(|&(f, _)| f == family) {
            return Some(i as u8);
        }
        if self.word_fams.len() < 32 {
            let idx = self.word_fams.len() as u8;
            self.word_fams.push((family, wt));
            Some(idx)
        } else {
            None
        }
    }

    #[inline]
    fn make_word_u64(&mut self, family: u32, wt: WordType, width: u32, bits: u64) -> VmResult<VmVal> {
        let masked = if width == 0 { 0 } else if width >= 64 { bits } else { bits & ((1u64 << width) - 1) };
        if width <= INLINE_WORD_MAX_BITS && let Some(fi) = self.register_word_fam(family, wt) {
            let payload = (u64::from(fi) << 55) | (u64::from(width) << 48) | (masked & INLINE_WORD_BITS_MASK);
            return Ok(VmVal::new(TAG_WORD_INLINE, payload));
        }
        let meta = u64::from(family) | (u64::from(width) << 32);
        let off = self.alloc_heap(&[meta, masked])?;
        Ok(VmVal::new(TAG_WORD64, u64::from(off)))
    }

    fn make_word_limbs(&mut self, family: u32, wt: WordType, width: u32, limbs: &[u64]) -> VmResult<VmVal> {
        if width <= 64 {
            let b = limbs.first().copied().unwrap_or(0);
            return self.make_word_u64(family, wt, width, b);
        }
        self.wide_word(family, width, limbs.len(), |_, dst| dst.copy_from_slice(&limbs[..dst.len()]))
    }

    /// Reserve the result once and fill it from the disjoint input area.
    /// The final mask and trimming are common to all wide word operations.
    fn wide_word(
        &mut self, family: u32, width: u32, len: usize, fill: impl FnOnce(&[u64], &mut [u64]),
    ) -> VmResult<VmVal> {
        debug_assert!(width > 64);
        let want_limbs = width.div_ceil(64) as usize;
        let mut len = len.min(want_limbs);
        let off = self.heap.len();
        if off + 2 + len > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        self.heap.resize(off + 2 + len, 0);
        let (src, out) = self.heap.split_at_mut(off);
        out[0] = u64::from(family) | (u64::from(width) << 32);
        fill(src, &mut out[2..]);
        // Mask top limb if needed.
        let rem = width % 64;
        if rem != 0 && len == want_limbs {
            let top = &mut self.heap[off + 2 + len - 1];
            *top &= (1u64 << rem) - 1;
        }
        while len > 0 && self.heap[off + 2 + len - 1] == 0 {
            self.heap.pop();
            len -= 1;
        }
        self.heap[off + 1] = len as u64;
        Ok(VmVal::new(TAG_WORD_BIG, off as u64))
    }

    #[inline]
    fn word_meta(&self, v: VmVal) -> Option<(u32, u32)> {
        match v.tag() {
            TAG_WORD_INLINE => {
                let p = v.payload();
                let fi = (p >> 55) as usize;
                let width = ((p >> 48) & 0x7f) as u32;
                Some((self.word_fams[fi].0, width))
            }
            TAG_WORD64 | TAG_WORD_BIG => {
                let meta = self.heap[v.payload() as usize];
                Some((meta as u32, (meta >> 32) as u32))
            }
            _ => None,
        }
    }

    #[inline]
    fn word_u64(&self, v: VmVal) -> Option<(u32, u32, u64)> {
        match v.tag() {
            TAG_WORD_INLINE => {
                let p = v.payload();
                let fi = (p >> 55) as usize;
                let width = ((p >> 48) & 0x7f) as u32;
                Some((self.word_fams[fi].0, width, p & INLINE_WORD_BITS_MASK))
            }
            TAG_WORD64 => {
                let off = v.payload() as usize;
                let meta = self.heap[off];
                Some((meta as u32, (meta >> 32) as u32, self.heap[off + 1]))
            }
            _ => None,
        }
    }

    #[inline]
    fn word_digits(&self, v: VmVal) -> Digits<'static> {
        match v.tag() {
            TAG_WORD_INLINE => Digits::One(v.payload() & INLINE_WORD_BITS_MASK),
            TAG_WORD64 => Digits::One(self.heap[v.payload() as usize + 1]),
            TAG_WORD_BIG => Digits::Stored(v.payload() as usize + 1),
            _ => unreachable!("expected a packed word"),
        }
    }

    #[cfg(test)]
    fn word_limbs(&self, v: VmVal) -> Vec<u64> {
        self.word_digits(v).get(&self.heap).to_vec()
    }

    fn zip_cases(&self, a: VmVal, b: VmVal, width: u32) -> u8 {
        let (x, y) = (self.word_digits(a), self.word_digits(b));
        let (x, y) = (x.get(&self.heap), y.get(&self.heap));
        let n = width.div_ceil(64) as usize;
        let end = x.len().max(y.len()).min(n);
        // Omitted high limbs contribute precisely the input (false, false).
        let mut cases = u8::from(end < n);
        for i in 0..end {
            let mask = u64::MAX >> (64 - (width as usize - 64 * i).min(64));
            cases |= gate_cases(x.get(i).copied().unwrap_or(0), y.get(i).copied().unwrap_or(0), mask);
            if cases == 15 { break }
        }
        cases
    }

    fn zip_word(
        &mut self, family: u32, wt: WordType, width: u32, a: VmVal, b: VmVal, table: u8,
    ) -> VmResult<VmVal> {
        let (x, y) = (self.word_digits(a), self.word_digits(b));
        if let (Digits::One(x), Digits::One(y)) = (x, y) {
            return self.make_word_u64(family, wt, width, apply_gate_u64(table, x, y));
        }
        if width <= 64 { return Err(VmErr::Bail) }
        let (a, b) = (x.get(&self.heap), y.get(&self.heap));
        // Above the shorter operand a gate can only see 00 and one
        // of 10 or 01. When 00 maps to zero the table tells us how
        // much of the longer operand can contribute. Fuel still covers
        // the full declared width.
        let mut len = match table & 0b111 {
            0 => a.len().min(b.len()),
            2 => a.len(),
            4 => b.len(),
            6 => a.len().max(b.len()),
            _ => width.div_ceil(64) as usize,
        };
        // In a coverage check a & !b is usually zero. Trim it before
        // reserving space, including the case where b has fewer limbs.
        if table == 2 {
            while len > 0 && a[len - 1] & !b.get(len - 1).copied().unwrap_or(0) == 0 { len -= 1; }
        }
        self.wide_word(family, width, len, |src, dst| {
            let (x, y) = (x.get(src), y.get(src));
            let common = x.len().min(y.len()).min(dst.len());
            for i in 0..common { dst[i] = apply_gate_u64(table, x[i], y[i]); }
            for (i, z) in dst.iter_mut().enumerate().skip(common) {
                *z = apply_gate_u64(table, x.get(i).copied().unwrap_or(0), y.get(i).copied().unwrap_or(0));
            }
        })
    }

    fn map_word(
        &mut self, family: u32, wt: WordType, n: u32, wa: VmVal, table: u8,
    ) -> VmResult<VmVal> {
        if let Some((_, _, bits)) = self.word_u64(wa) {
            let mask = if n == 0 { 0 } else if n == 64 { !0u64 } else { (1u64 << n) - 1 };
            let out = match table & 3 {
                0 => 0,
                1 => !bits & mask,
                2 => bits & mask,
                _ => mask,
            };
            return self.make_word_u64(family, wt, n, out);
        }
        if n <= 64 { return Err(VmErr::Bail); }
        let x = self.word_digits(wa);
        let want = n.div_ceil(64) as usize;
        match table & 3 {
            0 => self.wide_word(family, n, 0, |_, _| {}),
            1 => self.wide_word(family, n, want, |src, dst| {
                let xs = x.get(src);
                for (i, d) in dst.iter_mut().enumerate() {
                    *d = !xs.get(i).copied().unwrap_or(0);
                }
            }),
            2 => {
                let len = x.get(&self.heap).len();
                self.wide_word(family, n, len, |src, dst| {
                    let xs = x.get(src);
                    dst.copy_from_slice(&xs[..dst.len()]);
                })
            }
            _ => self.wide_word(family, n, want, |_, dst| dst.fill(!0u64)),
        }
    }

    fn up_word(
        &mut self, family: u32, wt: WordType, n: u32, wa: VmVal, fill: bool,
    ) -> VmResult<VmVal> {
        if let Some((_, _, bits)) = self.word_u64(wa) {
            let out = if n == 0 { 0 } else { (bits << 1) | u64::from(fill) };
            return self.make_word_u64(family, wt, n, out);
        }
        if n <= 64 { return Err(VmErr::Bail); }
        let x = self.word_digits(wa);
        let src_len = x.get(&self.heap).len();
        let want = n.div_ceil(64) as usize;
        let len = (src_len + 1).min(want);
        self.wide_word(family, n, len, |src, dst| {
            let xs = x.get(src);
            let mut carry = u64::from(fill);
            for (i, d) in dst.iter_mut().enumerate() {
                let w = xs.get(i).copied().unwrap_or(0);
                *d = (w << 1) | carry;
                carry = w >> 63;
            }
        })
    }

    fn down_word(
        &mut self, family: u32, wt: WordType, n: u32, wa: VmVal, top: u8,
    ) -> VmResult<VmVal> {
        if n == 0 {
            return self.make_word_u64(family, wt, 0, 0);
        }
        if let Some((_, _, bits)) = self.word_u64(wa) {
            let msb = (bits >> (n - 1)) & 1 != 0;
            let new_top = ((top >> usize::from(msb)) & 1) == 1;
            let out = (bits >> 1) | (u64::from(new_top) << (n - 1));
            return self.make_word_u64(family, wt, n, out);
        }
        if n <= 64 { return Err(VmErr::Bail); }
        let msb = self.word_bit(wa, n - 1);
        let new_top = ((top >> usize::from(msb)) & 1) == 1;
        let x = self.word_digits(wa);
        let src_len = x.get(&self.heap).len();
        let want = n.div_ceil(64) as usize;
        let len = if new_top { want } else { src_len.min(want) };
        self.wide_word(family, n, len, |src, dst| {
            let xs = x.get(src);
            for (i, d) in dst.iter_mut().enumerate() {
                let cur = xs.get(i).copied().unwrap_or(0);
                let next_lo = xs.get(i + 1).copied().unwrap_or(0) & 1;
                *d = (cur >> 1) | (next_lo << 63);
            }
            let top_w = ((n - 1) / 64) as usize;
            let top_b = (n - 1) % 64;
            if top_w < dst.len() {
                if new_top {
                    dst[top_w] |= 1u64 << top_b;
                } else {
                    dst[top_w] &= !(1u64 << top_b);
                }
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_word(
        &mut self,
        family: u32,
        wt: WordType,
        n: u32,
        wa: VmVal,
        wb: VmVal,
        carry_in: bool,
        out: u8,
        next: u8,
    ) -> VmResult<VmVal> {
        if n == 0 {
            return self.make_word_u64(family, wt, 0, 0);
        }
        if let (Some((_, _, a)), Some((_, _, b))) = (self.word_u64(wa), self.word_u64(wb)) {
            let res = if out == 0x96 && next == 0xe8 {
                a.wrapping_add(b).wrapping_add(u64::from(carry_in))
            } else if out == 0x96 && next == 0xd4 {
                a.wrapping_sub(b).wrapping_sub(u64::from(carry_in))
            } else {
                let mut c = carry_in;
                let mut r = 0u64;
                for i in 0..n {
                    let case = usize::from((a >> i) & 1 != 0)
                        | (usize::from((b >> i) & 1 != 0) << 1)
                        | (usize::from(c) << 2);
                    c = ((next >> case) & 1) == 1;
                    if ((out >> case) & 1) == 1 { r |= 1u64 << i; }
                }
                r
            };
            return self.make_word_u64(family, wt, n, res);
        }
        if n <= 64 { return Err(VmErr::Bail); }
        let (xa, xb) = (self.word_digits(wa), self.word_digits(wb));
        let want = n.div_ceil(64) as usize;
        self.wide_word(family, n, want, |src, dst| {
            let (la, lb) = (xa.get(src), xb.get(src));
            if out == 0x96 && next == 0xe8 {
                let mut c = carry_in;
                for (i, d) in dst.iter_mut().enumerate() {
                    let a = la.get(i).copied().unwrap_or(0);
                    let b = lb.get(i).copied().unwrap_or(0);
                    let (s1, c1) = a.overflowing_add(b);
                    let (s2, c2) = s1.overflowing_add(u64::from(c));
                    *d = s2;
                    c = c1 || c2;
                }
            } else if out == 0x96 && next == 0xd4 {
                let mut c = carry_in;
                for (i, d) in dst.iter_mut().enumerate() {
                    let a = la.get(i).copied().unwrap_or(0);
                    let b = lb.get(i).copied().unwrap_or(0);
                    let (s1, c1) = a.overflowing_sub(b);
                    let (s2, c2) = s1.overflowing_sub(u64::from(c));
                    *d = s2;
                    c = c1 || c2;
                }
            } else {
                let mut c = carry_in;
                for i in 0..n {
                    let w = (i / 64) as usize;
                    let bi = i % 64;
                    let a = la.get(w).is_some_and(|x| (x >> bi) & 1 == 1);
                    let b = lb.get(w).is_some_and(|x| (x >> bi) & 1 == 1);
                    let case = usize::from(a) | (usize::from(b) << 1) | (usize::from(c) << 2);
                    c = ((next >> case) & 1) == 1;
                    if ((out >> case) & 1) == 1 { dst[w] |= 1u64 << bi; }
                }
            }
        })
    }

    #[inline]
    fn word_bit(&self, v: VmVal, i: u32) -> bool {
        match v.tag() {
            TAG_WORD_INLINE => i < 48 && ((v.payload() >> i) & 1) == 1,
            TAG_WORD64 => i < 64 && ((self.heap[v.payload() as usize + 1] >> i) & 1) == 1,
            TAG_WORD_BIG => {
                let off = v.payload() as usize;
                let len = self.heap[off + 1] as usize;
                let w = (i / 64) as usize;
                w < len && ((self.heap[off + 2 + w] >> (i % 64)) & 1) == 1
            }
            _ => false,
        }
    }

    #[inline]
    fn split_nat(&self, v: VmVal) -> Option<(VmVal, Option<VmVal>)> {
        match v.tag() {
            TAG_NAT_SMALL | TAG_NAT_BIG => Some((v, None)),
            TAG_ATOM if (v.payload() >> 32) as u32 == Zero as u32 => Some((VmVal::nat_small(0), None)),
            TAG_PLUS => {
                let off = v.payload() as usize;
                let rv = self.heap[off + 1];
                Some((VmVal(self.heap[off]), (rv != PLUS_EXACT).then_some(VmVal(rv))))
            }
            _ => None,
        }
    }

    #[inline]
    fn vm_has_deferred_work(&self, v: VmVal) -> bool {
        match v.tag() {
            TAG_CLOSURE => true,
            TAG_PAIR => {
                let off = v.payload() as usize;
                let a = VmVal(self.heap[off + 1]);
                let b = VmVal(self.heap[off + 2]);
                a.is_lazy() || b.is_lazy() || a.tag() == TAG_CLOSURE || b.tag() == TAG_CLOSURE
            }
            TAG_CTOR => {
                let off = v.payload() as usize;
                let argc = (self.heap[off] >> 32) as usize;
                (0..argc).any(|i| {
                    let c = VmVal(self.heap[off + 2 + i]);
                    c.is_lazy() || c.tag() == TAG_CLOSURE
                })
            }
            _ => false,
        }
    }

    #[inline]
    fn nat_is_zero(&self, v: VmVal) -> bool {
        match v.tag() {
            TAG_NAT_SMALL => v.payload() == 0,
            TAG_ATOM => (v.payload() >> 32) as u32 == Zero as u32,
            TAG_NAT_BIG => self.heap[v.payload() as usize] == 0,
            TAG_PLUS => {
                let off = v.payload() as usize;
                self.heap[off + 1] == PLUS_EXACT && self.nat_is_zero(VmVal(self.heap[off]))
            }
            _ => false,
        }
    }

    #[inline]
    fn nat_as_u64(&self, v: VmVal) -> Option<u64> {
        match v.tag() {
            TAG_NAT_SMALL => Some(v.payload()),
            TAG_ATOM if (v.payload() >> 32) as u32 == Zero as u32 => Some(0),
            TAG_NAT_BIG => {
                let off = v.payload() as usize;
                match self.heap[off] {
                    0 => Some(0),
                    1 => Some(self.heap[off + 1]),
                    _ => None,
                }
            }
            TAG_PLUS => {
                let off = v.payload() as usize;
                if self.heap[off + 1] == PLUS_EXACT {
                    self.nat_as_u64(VmVal(self.heap[off]))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    #[inline]
    fn nat_digits(&self, v: VmVal) -> Digits<'static> {
        match v.tag() {
            TAG_NAT_SMALL => Digits::One(v.payload()),
            TAG_ATOM if (v.payload() >> 32) as u32 == Zero as u32 => Digits::One(0),
            TAG_NAT_BIG => Digits::Stored(v.payload() as usize),
            TAG_PLUS if self.heap[v.payload() as usize + 1] == PLUS_EXACT => {
                self.nat_digits(VmVal(self.heap[v.payload() as usize]))
            }
            _ => unreachable!("expected an exact natural"),
        }
    }

    fn word_from_nat(&mut self, family: u32, wt: WordType, width: u32, n: VmVal) -> VmResult<VmVal> {
        let source = self.nat_digits(n);
        let xs = source.get(&self.heap);
        if width <= 64 {
            return self.make_word_u64(family, wt, width, xs.first().copied().unwrap_or(0));
        }
        self.wide_word(family, width, xs.len(), |heap, dst| dst.copy_from_slice(&source.get(heap)[..dst.len()]))
    }

    #[inline]
    fn intern_unit(&mut self, key: u32, unit: Arc<CompiledUnit>, cache_direct: bool) -> VmResult<u32> {
        let idx = if let Some(&idx) = self.unit_ids.get(&key) {
            idx
        } else {
            let idx = u32::try_from(self.units.len()).map_err(|_| VmErr::Hard(Error::Overflow))?;
            let init = if unit.chunks[0].memo == MEMO_NONE { UNIT_MEMO_OFF } else { 1 };
            self.units.push(unit);
            self.unit_memo_state.push(init);
            self.unit_ids.insert(key, idx);
            idx
        };
        if cache_direct {
            let k = key as usize;
            if k >= self.def_to_unit.len() {
                self.def_to_unit.resize(k + 1, DEF_UNLOADED);
            }
            self.def_to_unit[k] = idx;
        }
        Ok(idx)
    }

    #[inline]
    fn mark_def_fast(&mut self, key: u32) {
        let k = key as usize;
        if k >= self.def_to_unit.len() {
            self.def_to_unit.resize(k + 1, DEF_UNLOADED);
        }
        self.def_to_unit[k] = DEF_FAST;
    }

    #[inline]
    fn push_anon_unit(&mut self, unit: Arc<CompiledUnit>) -> VmResult<u32> {
        let idx = u32::try_from(self.units.len()).map_err(|_| VmErr::Hard(Error::Overflow))?;
        let init = if unit.chunks[0].memo == MEMO_NONE { UNIT_MEMO_OFF } else { 1 };
        self.units.push(unit);
        self.unit_memo_state.push(init);
        Ok(idx)
    }

    #[inline]
    fn make_plus(&mut self, n: VmVal, rest: VmVal) -> VmResult<VmVal> {
        let off = self.alloc_heap(&[n.0, rest.0])?;
        Ok(VmVal::new(TAG_PLUS, u64::from(off)))
    }

    #[inline]
    fn make_pair(&mut self, ty: VmVal, fst: VmVal, snd: VmVal) -> VmResult<VmVal> {
        let off = self.alloc_heap(&[ty.0, fst.0, snd.0])?;
        Ok(VmVal::new(TAG_PAIR, u64::from(off)))
    }

    fn make_node(&mut self, tag: Tag, kids: &[VmVal]) -> VmResult<VmVal> {
        let off = self.heap.len();
        if off + 1 + kids.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        self.heap.push(u64::from(tag as u32) | ((kids.len() as u64) << 32));
        for &k in kids { self.heap.push(k.0); }
        Ok(VmVal::new(TAG_NODE, off as u64))
    }

    fn make_app_obj(&mut self, tag: u64, id: u32, ls: Ls, args: &[VmVal]) -> VmResult<VmVal> {
        if args.is_empty() && ls == 0 && tag == TAG_CTOR {
            return Ok(VmVal::nullary(id));
        }
        let off = self.heap.len();
        if off + 2 + args.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        self.heap.push(u64::from(id) | ((args.len() as u64) << 32));
        self.heap.push(u64::from(ls));
        for &a in args { self.heap.push(a.0); }
        Ok(VmVal::new(tag, off as u64))
    }

    fn make_closure(&mut self, unit: u32, chunk: u16, ls: Ls, applied: u16, caps_and_args: &[VmVal]) -> VmResult<VmVal> {
        let v = VmVal::begin_closure(&mut self.heap, unit, chunk, ls, applied, caps_and_args.len())?;
        self.heap.extend(caps_and_args.iter().map(|a| a.0));
        Ok(v)
    }

    #[inline(always)]
    fn unwrap_done(&self, v: VmVal) -> VmVal {
        if v.tag() == TAG_THUNK
            && let VmThunk::Done(inner) = self.thunks[v.payload() as usize]
        {
            inner
        } else {
            v
        }
    }

    #[inline]
    fn gate_key(&self, db: &Arena, family: u32, gate: VmVal) -> Option<GateKey> {
        let g = self.unwrap_done(gate);
        match g.tag() {
            TAG_CLOSURE => {
                let (unit, chunk, ls, _, env) = g.closure(&self.heap);
                if env.is_empty() {
                    Some(GateKey::Closure(family, unit, chunk, ls))
                } else {
                    None
                }
            }
            TAG_THUNK => {
                if let VmThunk::Ast { expr, ls } = self.thunks[g.payload() as usize] {
                    if ls == 0 {
                        let n = db.node(expr);
                        if n.tag == Const
                            && db.arguments(n).is_empty()
                            && let Some(&u_idx) = self.def_to_unit.get(n.operands[0] as usize)
                            && u_idx < DEF_FAST
                            && db.prefix.get(n.operands[0] as usize).is_some_and(|e| e.params == 0)
                        {
                            let ch = &self.units[u_idx as usize].chunks[0];
                            if ch.arity > 0 && ch.cap_count == 0 {
                                return Some(GateKey::Closure(family, u_idx, 0, 0));
                            }
                        }
                    }
                    Some(GateKey::Ast(family, expr, ls))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

// ============================================================================
// Bytecode Compiler (O(|DAG|) linear pass over a committed Def or closed Lam)
// ============================================================================

struct Compiler<'a> {
    db: &'a Arena,
    chunks: Vec<Chunk>,
    code: Vec<VmOp>,
    nat_consts: Vec<NatConst>,
    level_lists: Vec<Box<[u32]>>,
    level_list_map: HashMap<Box<[u32]>, u16>,
    branch_sites: Vec<BranchRecSite>,
    proj_sites: Vec<ProjSite>,
    proj_stuck_args: Vec<StuckProjArg>,
    switch_sites: Vec<SwitchRecSite>,
    fast_sites: Vec<FastSite>,
    lazy_specs: Vec<LazySpec>,
}

struct ChunkScope {
    /// The innermost binders of a non-recursive match can be unused
    /// induction hypotheses. They have no slots and cannot be loaded.
    skipped_ihs: u16,
    /// Number of flattened parameters with slots, after skipping those binders.
    arity: u16,
    /// `cap_count` captured variables occupy slots `0..cap_count`.
    cap_count: u16,
    /// Maps `outer_db` (de Bruijn index relative to outside this chunk) -> capture slot `0..cap_count`.
    cap_map: HashMap<u32, u16>,
    /// DAG-shared expressions within this chunk -> assigned slot `cap_count + arity + k`.
    shared_slots: HashMap<E, u16>,
    /// Loop-invariant expressions hoisted from nested `Lam`s at relative binder depth `rel_depth > 0`.
    hoisted_slots: HashMap<(E, u32), u16>,
    hoisted_list: Vec<(E, u32, u16)>,
    next_shared: u16,
    /// Refcounts of expressions within this chunk (stopping at inner binders).
    uses: HashMap<E, u32>,
}

impl ChunkScope {
    #[inline]
    fn resolve_var(&self, db_idx: u32) -> Option<u16> {
        let db_idx = db_idx.checked_sub(u32::from(self.skipped_ihs))?;
        if db_idx < u32::from(self.arity) {
            Some(self.cap_count + (self.arity - 1 - db_idx as u16))
        } else {
            self.cap_map.get(&(db_idx - u32::from(self.arity))).copied()
        }
    }
}

impl<'a> Compiler<'a> {
    fn new(db: &'a Arena) -> Self {
        let mut level_lists = Vec::new();
        let mut level_list_map = HashMap::default();
        let empty: Box<[u32]> = Box::new([]);
        level_lists.push(empty.clone());
        level_list_map.insert(empty, 0);
        Self {
            db,
            chunks: Vec::new(),
            code: Vec::new(),
            nat_consts: Vec::new(),
            level_lists,
            level_list_map,
            branch_sites: Vec::new(),
            proj_sites: Vec::new(),
            proj_stuck_args: Vec::new(),
            switch_sites: Vec::new(),
            fast_sites: Vec::new(),
            lazy_specs: Vec::new(),
        }
    }

    fn into_unit(self) -> CompiledUnit {
        CompiledUnit {
            chunks: self.chunks.into_boxed_slice(),
            code: self.code.into_boxed_slice(),
            nat_consts: self.nat_consts.into_boxed_slice(),
            level_lists: self.level_lists.into_boxed_slice(),
            branch_sites: self.branch_sites.into_boxed_slice(),
            proj_sites: self.proj_sites.into_boxed_slice(),
            proj_stuck_args: self.proj_stuck_args.into_boxed_slice(),
            switch_sites: self.switch_sites.into_boxed_slice(),
            fast_sites: self.fast_sites.into_boxed_slice(),
            lazy_specs: self.lazy_specs.into_boxed_slice(),
        }
    }

    fn intern_levels(&mut self, args: &[u32]) -> VmResult<u16> {
        if args.is_empty() { return Ok(0); }
        let key: Box<[u32]> = args.into();
        if let Some(&id) = self.level_list_map.get(&key) { return Ok(id); }
        let id = u16::try_from(self.level_lists.len()).map_err(|_| VmErr::Bail)?;
        self.level_lists.push(key.clone());
        self.level_list_map.insert(key, id);
        Ok(id)
    }

    fn add_nat_const(&mut self, c: NatConst) -> VmResult<u16> {
        let id = u16::try_from(self.nat_consts.len()).map_err(|_| VmErr::Bail)?;
        self.nat_consts.push(c);
        Ok(id)
    }

    /// Returns `true` if `root` (treating nodes already in `shared` at binder depth 0
    /// as single leaves) has at most `limit` distinct AST nodes.
    fn is_small_expr(&self, root: E, shared: &HashMap<E, u16>, limit: usize) -> bool {
        if self.db.node(root).tag.arity() == 0 {
            return true;
        }
        let mut seen: HashSet<(E, bool)> = HashSet::default();
        let mut todo = vec![(root, false)];
        while let Some((e, in_binder)) = todo.pop() {
            if (!in_binder && shared.contains_key(&e)) || !seen.insert((e, in_binder)) {
                continue;
            }
            if seen.len() > limit { return false; }
            let n = self.db.node(e);
            for (k, child) in n.children().enumerate() {
                todo.push((child, in_binder || n.tag.binds(k) > 0));
            }
        }
        true
    }

    /// Record a deferred `LazySpec` for a large open subexpression in `O(orig_loose)`
    /// without traversing `expr`'s AST (so unforced proofs and cold branches cost 0 compile time).
    fn compile_lazy_spec(&mut self, expr: E, scope: &ChunkScope) -> VmResult<u16> {
        self.compile_lazy_spec_shifted(expr, 0, scope)
    }

    fn compile_lazy_spec_shifted(&mut self, expr: E, var_shift: u32, scope: &ChunkScope) -> VmResult<u16> {
        let n = self.db.node(expr);
        let orig_loose = n.loose_bvars;
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        for db_i in var_shift..orig_loose {
            if db_i < 63 && n.free_mask() & (1 << db_i) == 0 { continue; }
            if let Some(p_slot) = scope.resolve_var(db_i - var_shift) {
                cap_from_parent.push(p_slot);
                cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
            }
        }
        if let Some(last) = self.lazy_specs.last()
            && last.expr == expr
            && last.orig_loose == orig_loose
            && last.cap_from_parent.as_ref() == cap_from_parent.as_slice()
            && last.cap_db.as_ref() == cap_db.as_slice()
        {
            return Ok((self.lazy_specs.len() - 1) as u16);
        }
        let spec_idx = u16::try_from(self.lazy_specs.len()).map_err(|_| VmErr::Bail)?;
        self.lazy_specs.push(LazySpec {
            expr,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        Ok(spec_idx)
    }

    fn compile_stuck_proj_arg(&mut self, expr: E, scope: &ChunkScope) -> VmResult<StuckProjArg> {
        if let Some(&slot) = scope.shared_slots.get(&expr) {
            return Ok(StuckProjArg::Slot(slot));
        }
        let n = self.db.node(expr);
        if n.tag == Var {
            let slot = scope.resolve_var(n.operands[0]).ok_or(VmErr::Bail)?;
            return Ok(StuckProjArg::Slot(slot));
        }
        if n.loose_bvars == 0 {
            return Ok(StuckProjArg::Closed(expr));
        }
        let spec = self.compile_lazy_spec(expr, scope)?;
        Ok(StuckProjArg::Lazy(spec))
    }

    /// Collect exact free de Bruijn variables `>= base_depth` mentioned in `root`
    /// (including `Lam`/`Pi`/`Sigma` domains so readback environments are exact).
    fn collect_free(&self, root: E, base_depth: u32, out: &mut Vec<u32>) -> VmResult<()> {
        let root_node = self.db.node(root);
        if root_node.loose_bvars <= base_depth { return Ok(()) }
        // Bit 63 covers *all* more distant variables. It stays set after
        // moving under a binder, even if loose_bvars is now less than 64.
        // Only a mask without that bit is an exact list of captures.
        if root_node.free_mask() >> 63 == 0 {
            let mut mask = root_node.free_mask() >> base_depth;
            while mask != 0 {
                out.push(mask.trailing_zeros());
                mask &= mask - 1;
            }
            return Ok(())
        }
        let mut seen: HashSet<(E, u32)> = HashSet::default();
        let mut todo = vec![(root, base_depth)];
        while let Some((e, d)) = todo.pop() {
            let n = self.db.node(e);
            if n.loose_bvars <= d { continue; }
            if !seen.insert((e, d)) { continue; }
            if seen.len() > (1 << 18) { return Err(VmErr::Bail); }
            if n.tag == Var {
                let i = n.operands[0];
                if i >= d { out.push(i - d); }
                continue;
            }
            for (k, child) in n.children().enumerate() {
                todo.push((child, d + n.tag.binds(k)));
            }
        }
        out.sort_unstable();
        out.dedup();
        Ok(())
    }

    /// Collect parent capture slots for `orig_expr` (starting at `base_depth` binders).
    /// Capture exactly when the mask suffices or a short walk will do.
    /// Otherwise keep the enclosing scope to avoid walking embedded proofs.
    #[allow(clippy::too_many_arguments)]
    fn collect_caps_from_parent(
        &self,
        expr: E,
        base_depth: u32,
        parent: &ChunkScope,
        cap_from_parent: &mut Vec<u16>,
        cap_db: &mut Vec<u16>,
        mut cap_map: Option<&mut HashMap<u32, u16>>,
    ) -> VmResult<()> {
        let loose = self.db.node(expr).loose_bvars;
        if loose <= base_depth { return Ok(()); }
        let empty = HashMap::default();
        let shared = if base_depth == 0 { &parent.shared_slots } else { &empty };
        if self.db.node(expr).free_mask() >> 63 == 0 || self.is_small_expr(expr, shared, 64) {
            let mut cap_db_u32 = Vec::new();
            self.collect_free(expr, base_depth, &mut cap_db_u32)?;
            for &db_i in &cap_db_u32 {
                let p_slot = parent.resolve_var(db_i).ok_or(VmErr::Bail)?;
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
                if let Some(m) = cap_map.as_deref_mut() { m.insert(db_i, c_slot); }
            }
        } else {
            for db_i in 0..(loose - base_depth) {
                if let Some(p_slot) = parent.resolve_var(db_i) {
                    let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                    cap_from_parent.push(p_slot);
                    cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
                    if let Some(m) = cap_map.as_deref_mut() { m.insert(db_i, c_slot); }
                }
            }
        }
        Ok(())
    }

    /// Count references to open subexpressions in topological post-order within one
    /// straight-line chunk (flattening `App` spines, skipping closed terms, stopping at
    /// binders and at most 256 nodes). A nullary arm is in this same scope.
    fn count_uses_topo(&self, root: E, skip: &HashMap<E, u16>) -> (HashMap<E, u32>, Vec<E>) {
        let mut uses: HashMap<E, u32> = HashMap::default();
        let mut post: Vec<E> = Vec::new();
        let mut todo: Vec<(E, bool)> = vec![(root, false)];
        let mut visited: usize = 0;
        while let Some((e, done)) = todo.pop() {
            if done {
                post.push(e);
                continue;
            }
            if skip.contains_key(&e) {
                continue;
            }
            let n = self.db.node(e);
            if n.loose_bvars == 0
                || matches!(n.tag, Var | Zero | NatLit | NatBig | Nat | Sort | Unit | Triv | Empty | SEmpty)
            {
                continue;
            }
            if n.tag == Const
                && self.db.arguments(n).is_empty()
                && self.db.prefix.get(n.operands[0] as usize).is_some_and(|en| en.body.is_none())
            {
                continue;
            }
            let entry = uses.entry(e).or_insert(0);
            *entry += 1;
            if *entry > 1 { continue; }
            visited += 1;
            if visited > 256 { break; }
            todo.push((e, true));
            match n.tag {
                Lam | Pi | Sigma => {}
                App => {
                    // Flatten `App` spine so intermediate partial applications are never pre-shared.
                    let mut cur = e;
                    let mut args = Vec::new();
                    while self.db.node(cur).tag == App {
                        let cn = self.db.node(cur);
                        args.push(E(cn.operands[1]));
                        cur = E(cn.operands[0]);
                    }
                    args.reverse();
                    let hn = self.db.node(cur);
                    if hn.tag == Const
                        && let Some(&Kind::Rec { first, prefix, indices, .. }) = self.db.kinds.get(&hn.operands[0])
                        && args.len() > prefix + indices
                    {
                        // A condition can inspect a call that an arm returns
                        // verbatim. Count that use too, without walking arms
                        // under field binders or touching motives and indices.
                        let mut ctor = first;
                        while ctor > 0 {
                            ctor -= 1;
                            let Some(Kind::Ctor { rec, minor, fields }) = self.db.kinds.get(&ctor) else { break };
                            if *rec == hn.operands[0] && fields.is_empty() {
                                todo.push((args[*minor], false));
                            }
                        }
                        for &a in &args[prefix + indices..] {
                            todo.push((a, false));
                        }
                    } else if hn.tag == Const
                        && let Some(&Kind::StructProj { params, .. }) = self.db.kinds.get(&hn.operands[0])
                        && args.len() > params
                    {
                        for &a in &args[params..] {
                            todo.push((a, false));
                        }
                    } else {
                        if hn.tag != Const {
                            todo.push((cur, false));
                        }
                        for &a in &args {
                            todo.push((a, false));
                        }
                    }
                }
                ElimNat => {
                    todo.push((E(n.operands[3]), false));
                }
                J | ElimSquash => {
                    todo.push((E(n.operands[2]), false));
                }
                Pair => {
                    todo.push((E(n.operands[1]), false));
                    todo.push((E(n.operands[2]), false));
                }
                Id | SEq => {}
                _ => {
                    for child in n.children() {
                        todo.push((child, false));
                    }
                }
            }
        }
        (uses, post)
    }

    /// Capture parent chunk's pre-shared DAG slots referenced inside a 0-arity child chunk.
    fn collect_shared_from_parent(
        &self,
        root: E,
        parent: &ChunkScope,
        cap_from_parent: &mut Vec<u16>,
        child_shared: &mut HashMap<E, u16>,
    ) -> VmResult<()> {
        if parent.shared_slots.is_empty() { return Ok(()); }
        let mut seen: HashSet<E> = HashSet::default();
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            if seen.len() > 256 { break; }
            // A zero-argument child may be exactly the shared expression.
            // Its parent installs the slot only after compiling that thunk.
            if let Some(&p_slot) = parent.shared_slots.get(&e) {
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                child_shared.insert(e, c_slot);
                continue;
            }
            let n = self.db.node(e);
            if n.loose_bvars > 0 && !matches!(n.tag, Lam | Pi | Sigma) {
                for child in n.children() {
                    todo.push(child);
                }
            }
        }
        Ok(())
    }

    /// Pre-allocate lazy thunks for DAG-shared open subexpressions (`uses >= 2`) in topological
    /// order at the start of a chunk so all sibling child thunks capture the same thunk cell.
    fn emit_preshared(&mut self, root: E, post: &[E], scope: &mut ChunkScope, out: &mut Vec<VmOp>) -> VmResult<()> {
        let mut emitted = 0usize;
        for &e in post {
            if e == root || scope.shared_slots.contains_key(&e) {
                continue;
            }
            if scope.uses.get(&e).copied().unwrap_or(0) < 2 {
                continue;
            }
            if emitted >= 32 || scope.next_shared >= 4096 {
                break;
            }
            let slot = scope.next_shared;
            scope.next_shared = slot.checked_add(1).ok_or(VmErr::Bail)?;
            self.emit_lazy_raw(e, scope, out)?;
            out.push(VmOp::PopSlot(slot));
            scope.shared_slots.insert(e, slot);
            emitted += 1;
        }
        Ok(())
    }

    /// Compile a top-level closed expression (`Def` body or closed `Lam`) into a `CompiledUnit`.
    fn compile_root(db: &'a Arena, root: E) -> VmResult<CompiledUnit> {
        let mut c = Self::new(db);
        let idx = c.compile_chunk(root, None, true)?;
        debug_assert_eq!(idx, 0);
        Ok(c.into_unit())
    }

    /// Compile an open expression (`Src::Term(e, env)` with `loose_bvars > 0`) as a
    /// 0-arity chunk whose captures `0..cap_count` correspond to its sorted free
    /// de Bruijn indices `cap_db`.
    fn compile_open(db: &'a Arena, root: E) -> VmResult<CompiledUnit> {
        let mut c = Self::new(db);
        let orig_loose = db.node(root).loose_bvars;
        let mut cap_db_u32 = Vec::new();
        c.collect_free(root, 0, &mut cap_db_u32)?;
        let mut cap_db = Vec::with_capacity(cap_db_u32.len());
        let mut cap_map = HashMap::default();
        for &db_i in &cap_db_u32 {
            let c_slot = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
            cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
            cap_map.insert(db_i, c_slot);
        }
        let cap_count = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
        c.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity: 0,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr: root,
            cap_from_parent: Box::new([]),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        let shared_slots = HashMap::default();
        let (uses, post) = c.count_uses_topo(root, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity: 0,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots: HashMap::default(),
            hoisted_list: Vec::new(),
            next_shared: cap_count,
            uses,
        };
        let mut local_code = Vec::new();
        c.emit_preshared(root, &post, &mut scope, &mut local_code)?;
        c.emit_strict(root, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(c.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        c.code.extend(local_code);
        let ch = &mut c.chunks[0];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = scope.next_shared - cap_count;
        Ok(c.into_unit())
    }

    /// Compile the body of an NbE `Val::Bind { tag: Lam, body, env, .. }` as a 1-arity
    /// chunk where `Var(0)` is the lambda parameter and `Var(i >= 1)` captures `env[i - 1]`.
    fn compile_lam_body(db: &'a Arena, body: E) -> VmResult<CompiledUnit> {
        let mut c = Self::new(db);
        let orig_loose = db.node(body).loose_bvars;
        let mut cap_db_u32 = Vec::new();
        if orig_loose > 1 {
            c.collect_free(body, 1, &mut cap_db_u32)?;
        }
        let mut cap_db = Vec::with_capacity(cap_db_u32.len());
        let mut cap_map = HashMap::default();
        for &db_i in &cap_db_u32 {
            let c_slot = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
            cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
            cap_map.insert(db_i, c_slot);
        }
        let cap_count = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
        c.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity: 1,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: true,
            orig_expr: body,
            cap_from_parent: Box::new([]),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose: orig_loose.saturating_sub(1),
        });
        let shared_slots = HashMap::default();
        let (uses, post) = c.count_uses_topo(body, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity: 1,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots: HashMap::default(),
            hoisted_list: Vec::new(),
            next_shared: cap_count.checked_add(1).ok_or(VmErr::Bail)?,
            uses,
        };
        let mut local_code = Vec::new();
        c.emit_preshared(body, &post, &mut scope, &mut local_code)?;
        c.emit_strict(body, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(c.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        c.code.extend(local_code);
        let ch = &mut c.chunks[0];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = scope.next_shared - (cap_count + 1);
        Ok(c.into_unit())
    }

    /// Compile an open `Lam` expression (such as a higher-order `Rec` IH template
    /// from `Checker::templates`, e.g. `Acc::rec`) by peeling leading `Lam`s into
    /// chunk parameters and capturing outer free variables from `orig_expr`.
    fn compile_open_lam(db: &'a Arena, orig_expr: E) -> VmResult<CompiledUnit> {
        let mut c = Self::new(db);
        let orig_loose = db.node(orig_expr).loose_bvars;
        let mut body = orig_expr;
        let mut arity: u16 = 0;
        while db.node(body).tag == Lam {
            arity = arity.checked_add(1).ok_or(VmErr::Bail)?;
            body = E(db.node(body).operands[1]);
        }
        if arity == 0 { return Err(VmErr::Bail); }
        let mut cap_db_u32 = Vec::new();
        if orig_loose > 0 {
            c.collect_free(orig_expr, 0, &mut cap_db_u32)?;
        }
        let mut cap_db = Vec::with_capacity(cap_db_u32.len());
        let mut cap_map = HashMap::default();
        for &db_i in &cap_db_u32 {
            let c_slot = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
            cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
            cap_map.insert(db_i, c_slot);
        }
        let cap_count = u16::try_from(cap_db.len()).map_err(|_| VmErr::Bail)?;
        c.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr,
            cap_from_parent: Box::new([]),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        let shared_slots = HashMap::default();
        let (uses, post) = c.count_uses_topo(body, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots: HashMap::default(),
            hoisted_list: Vec::new(),
            next_shared: cap_count.checked_add(arity).ok_or(VmErr::Bail)?,
            uses,
        };
        let mut local_code = Vec::new();
        c.emit_preshared(body, &post, &mut scope, &mut local_code)?;
        c.emit_strict(body, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(c.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        c.code.extend(local_code);
        let ch = &mut c.chunks[0];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = scope.next_shared - (cap_count + arity);
        Ok(c.into_unit())
    }

    /// A match on a recursive family often just inspects the fields.
    /// Only omit induction hypotheses if every minor premise binds them
    /// explicitly and none is free in the remaining body. Even one use
    /// needs the full recursor, as does a partially applied minor premise.
    fn branch_arms(&self, rec_id: u32, first: u32, args: &[E]) -> Option<Vec<Minor>> {
        let mut arms = Vec::new();
        for c in (0..first).rev() {
            let Some(Kind::Ctor { rec, minor, fields }) = self.db.kinds.get(&c) else { break };
            if *rec != rec_id { continue }
            let expr = *args.get(*minor)?;
            let count = u16::try_from(fields.len()).ok()?;
            let ihs = fields.iter().filter(|f| matches!(f, FieldDecl::Rec { .. })).count();
            let mut body = expr;
            let mut absorbed = 0;
            while absorbed < count && self.db.node(body).tag == Lam {
                body = E(self.db.node(body).operands[1]);
                absorbed += 1;
            }
            if ihs != 0 {
                if absorbed != count || ihs >= 64 { return None }
                for _ in 0..ihs {
                    let n = self.db.node(body);
                    if n.tag != Lam { return None }
                    body = E(n.operands[1]);
                }
                if self.db.node(body).free_mask() & ((1u64 << ihs) - 1) != 0 { return None }
            }
            arms.push(Minor { ctor: c, expr, body, count, absorbed, skipped_ihs: ihs as u16 });
        }
        (!arms.is_empty()).then_some(arms)
    }

    fn compile_arm(&mut self, arm: &Minor, parent: &ChunkScope) -> VmResult<u16> {
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let Minor { expr: orig_expr, body, absorbed: arity, skipped_ihs, .. } = *arm;
        let depth = u32::from(arity) + u32::from(skipped_ihs);
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        let mut cap_map = HashMap::default();
        self.collect_caps_from_parent(
            body,
            depth,
            parent,
            &mut cap_from_parent,
            &mut cap_db,
            Some(&mut cap_map),
        )?;
        let mut shared_slots = HashMap::default();
        let mut hoisted_slots = HashMap::default();
        let mut hoisted_list = Vec::new();
        if depth == 0 {
            self.collect_shared_from_parent(body, parent, &mut cap_from_parent, &mut shared_slots)?;
        }
        for &(he, p_rd, p_slot) in &parent.hoisted_list {
            if p_rd >= depth {
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                let new_rd = p_rd - depth;
                if new_rd == 0 {
                    shared_slots.entry(he).or_insert(c_slot);
                } else if hoisted_slots.insert((he, new_rd), c_slot).is_none() {
                    hoisted_list.push((he, new_rd, c_slot));
                }
            }
        }
        let cap_count = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
        self.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose: self.db.node(orig_expr).loose_bvars,
        });
        let (uses, post) = self.count_uses_topo(body, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs,
            arity,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots,
            hoisted_list,
            next_shared: cap_count.checked_add(arity).ok_or(VmErr::Bail)?,
            uses,
        };
        let mut local_code = Vec::new();
        self.emit_preshared(body, &post, &mut scope, &mut local_code)?;
        self.emit_strict(body, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(self.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        self.code.extend(local_code);
        let shared_count = scope.next_shared - (cap_count + arity);
        let ch = &mut self.chunks[chunk_idx as usize];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = shared_count;
        Ok(chunk_idx)
    }

    /// Cold fallback chunk for `BranchRec` when the scrutinee is stuck: builds
    /// `MakePap(id, lvl, [saved_args..., target])` where `target` is passed in slot `cap_count`.
    fn compile_stuck_rec(&mut self, id: u32, lvl: u16, saved_args: &[E], parent: &ChunkScope) -> VmResult<u16> {
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let max_loose = saved_args.iter().map(|&a| self.db.node(a).loose_bvars).max().unwrap_or(0);
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        let mut cap_map = HashMap::default();
        for db_i in 0..max_loose {
            if let Some(p_slot) = parent.resolve_var(db_i) {
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
                cap_map.insert(db_i, c_slot);
            }
        }
        let cap_count = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
        self.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity: 1,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr: saved_args.first().copied().unwrap_or(E(0)),
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose: 0,
        });
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity: 0,
            cap_count,
            cap_map,
            shared_slots: HashMap::default(),
            hoisted_slots: HashMap::default(),
            hoisted_list: Vec::new(),
            next_shared: cap_count.checked_add(1).ok_or(VmErr::Bail)?,
            uses: HashMap::default(),
        };
        let mut local_code = Vec::new();
        for &a in saved_args {
            self.emit_lazy(a, &mut scope, &mut local_code)?;
        }
        local_code.push(VmOp::LoadSlot(cap_count));
        let pap_argc = u16::try_from(saved_args.len() + 1).map_err(|_| VmErr::Bail)?;
        local_code.push(VmOp::MakePap { id, lvl, argc: pap_argc });
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(self.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        self.code.extend(local_code);
        let ch = &mut self.chunks[chunk_idx as usize];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = scope.next_shared - (cap_count + 1);
        Ok(chunk_idx)
    }

    /// Compile a 0-arity lazy thunk for an invariant subexpression `orig_expr` whose free
    /// variables all have index `>= var_shift` (so `db_i` maps to `parent.resolve_var(db_i - var_shift)`).
    fn compile_chunk_shifted(&mut self, orig_expr: E, var_shift: u32, parent: &ChunkScope) -> VmResult<Option<u16>> {
        let orig_loose = self.db.node(orig_expr).loose_bvars;
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        let mut cap_map = HashMap::default();
        if self.db.node(orig_expr).free_mask() >> 63 == 0 || self.is_small_expr(orig_expr, &HashMap::default(), 64) {
            let mut cap_db_u32 = Vec::new();
            self.collect_free(orig_expr, 0, &mut cap_db_u32)?;
            for &db_i in &cap_db_u32 {
                if db_i < var_shift { return Ok(None); }
                let Some(p_slot) = parent.resolve_var(db_i - var_shift) else { return Ok(None); };
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
                cap_map.insert(db_i, c_slot);
            }
        } else {
            for db_i in var_shift..orig_loose {
                if let Some(p_slot) = parent.resolve_var(db_i - var_shift) {
                    let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                    cap_from_parent.push(p_slot);
                    cap_db.push(u16::try_from(db_i).map_err(|_| VmErr::Bail)?);
                    cap_map.insert(db_i, c_slot);
                }
            }
        }
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let cap_count = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
        self.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity: 0,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        let shared_slots = HashMap::default();
        let (uses, post) = self.count_uses_topo(orig_expr, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity: 0,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots: HashMap::default(),
            hoisted_list: Vec::new(),
            next_shared: cap_count,
            uses,
        };
        let mut local_code = Vec::new();
        self.emit_preshared(orig_expr, &post, &mut scope, &mut local_code)?;
        self.emit_strict(orig_expr, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(self.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        self.code.extend(local_code);
        let shared_count = scope.next_shared - cap_count;
        let ch = &mut self.chunks[chunk_idx as usize];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = shared_count;
        Ok(Some(chunk_idx))
    }

    /// Find maximal open subexpressions (`App | ElimNat | Fst | Snd`) inside `body`
    /// that mention only variables outside this `Lam` (`free_mask().trailing_zeros() >= arity + rel_depth`),
    /// matching NbE's `Values::open` invariant sharing at zero runtime hash cost.
    fn collect_loop_invariants(&self, body: E, arity: u16, parent: &ChunkScope) -> Vec<(E, u32, u32)> {
        if (parent.arity == 0 && parent.cap_count == 0)
            || self.db.node(body).loose_bvars <= u32::from(arity)
        {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut found: HashSet<(E, u32)> = HashSet::default();
        let mut seen: HashSet<(E, u32)> = HashSet::default();
        let mut todo: Vec<(E, u32)> = vec![(body, 0)];
        while let Some((e, rel_depth)) = todo.pop() {
            if out.len() >= 16 || seen.len() >= 512 { break; }
            let total_shift = u32::from(arity) + rel_depth;
            if total_shift > 63 { continue; }
            let n = self.db.node(e);
            if n.loose_bvars <= total_shift { continue; }
            if !seen.insert((e, rel_depth)) { continue; }
            if matches!(n.tag, App | ElimNat | Fst | Snd)
                && n.free_mask().trailing_zeros() >= total_shift
            {
                if !parent.hoisted_slots.contains_key(&(e, total_shift))
                    && found.insert((e, rel_depth))
                {
                    out.push((e, rel_depth, total_shift));
                }
                continue;
            }
            match n.tag {
                Pi | Sigma | Id | SEq => {}
                App => {
                    // The emitter flattens calls. For `get(rows, i)`, a
                    // shared slot for the prefix `get(rows)` would never
                    // be read. Look for an invariant in `rows` itself.
                    let mut head = e;
                    let mut args = Vec::new();
                    while self.db.node(head).tag == App {
                        let call = self.db.node(head);
                        args.push(E(call.operands[1]));
                        head = E(call.operands[0]);
                    }
                    args.reverse();
                    let hn = self.db.node(head);
                    let start = if hn.tag == Const
                        && let Some(&Kind::StructProj { params, .. }) = self.db.kinds.get(&hn.operands[0])
                        && args.len() > params
                    {
                        params
                    } else {
                        0
                    };
                    for &a in &args[start..] {
                        if todo.len() >= 512 { break }
                        todo.push((a, rel_depth));
                    }
                    if hn.tag != App && todo.len() < 512 { todo.push((head, rel_depth)); }
                }
                Lam => {
                    todo.push((E(n.operands[1]), rel_depth + 1));
                }
                ElimNat => {
                    // Skip motive (0); traverse base (1), step (2), scrutinee (3).
                    todo.push((E(n.operands[3]), rel_depth));
                    todo.push((E(n.operands[2]), rel_depth));
                    todo.push((E(n.operands[1]), rel_depth));
                }
                _ => {
                    for k in (0..n.tag.arity()).rev() {
                        todo.push((E(n.operands[k]), rel_depth + n.tag.binds(k)));
                    }
                }
            }
        }
        out
    }

    /// Compile a `Lam` closure while hoisting loop-invariant open subexpressions into
    /// lazy thunk slots in `parent` right before `MakeClosure`.
    fn compile_closure_with_licm(&mut self, lam_expr: E, parent: &mut ChunkScope, out: &mut Vec<VmOp>) -> VmResult<u16> {
        let mut body = lam_expr;
        let mut arity: u16 = 0;
        while self.db.node(body).tag == Lam {
            arity = arity.checked_add(1).ok_or(VmErr::Bail)?;
            body = E(self.db.node(body).operands[1]);
        }
        let invs = self.collect_loop_invariants(body, arity, parent);
        let mut extra_hoisted: Vec<(E, u32, u16)> = Vec::new();
        for (inv_e, rel_depth, total_shift) in invs {
            if parent.next_shared >= 4096 { break; }
            let emitted = if self.is_small_expr(inv_e, &HashMap::default(), 128) {
                if let Some(sub) = self.compile_chunk_shifted(inv_e, total_shift, parent)? {
                    out.push(VmOp::MakeThunk(sub));
                    true
                } else {
                    false
                }
            } else {
                let spec = self.compile_lazy_spec_shifted(inv_e, total_shift, parent)?;
                out.push(VmOp::MakeLazyAst(spec));
                true
            };
            if emitted {
                let p_slot = parent.next_shared;
                parent.next_shared = p_slot.checked_add(1).ok_or(VmErr::Bail)?;
                out.push(VmOp::PopSlot(p_slot));
                extra_hoisted.push((inv_e, rel_depth, p_slot));
            }
        }
        self.compile_chunk_inner(lam_expr, Some(parent), true, &extra_hoisted)
    }

    /// Compile a chunk for `orig_expr`. If `flatten_lams`, peels leading `Lam` binders
    /// into chunk parameters (`arity`); otherwise compiles `orig_expr` as a 0-arity thunk.
    fn compile_chunk(&mut self, orig_expr: E, parent: Option<&ChunkScope>, flatten_lams: bool) -> VmResult<u16> {
        self.compile_chunk_inner(orig_expr, parent, flatten_lams, &[])
    }

    fn compile_chunk_inner(
        &mut self,
        orig_expr: E,
        parent: Option<&ChunkScope>,
        flatten_lams: bool,
        extra_hoisted: &[(E, u32, u16)],
    ) -> VmResult<u16> {
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let orig_loose = self.db.node(orig_expr).loose_bvars;
        let mut body = orig_expr;
        let mut arity: u16 = 0;
        if flatten_lams {
            while self.db.node(body).tag == Lam {
                arity = arity.checked_add(1).ok_or(VmErr::Bail)?;
                body = E(self.db.node(body).operands[1]);
            }
        }
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        let mut cap_map = HashMap::default();
        let mut shared_slots = HashMap::default();
        let mut hoisted_slots = HashMap::default();
        let mut hoisted_list = Vec::new();
        if let Some(p) = parent {
            self.collect_caps_from_parent(
                orig_expr,
                0,
                p,
                &mut cap_from_parent,
                &mut cap_db,
                Some(&mut cap_map),
            )?;
            if arity == 0 {
                self.collect_shared_from_parent(body, p, &mut cap_from_parent, &mut shared_slots)?;
            }
            for &(he, p_rd, p_slot) in &p.hoisted_list {
                if p_rd >= u32::from(arity) {
                    let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                    cap_from_parent.push(p_slot);
                    let new_rd = p_rd - u32::from(arity);
                    if new_rd == 0 {
                        shared_slots.entry(he).or_insert(c_slot);
                    } else if hoisted_slots.insert((he, new_rd), c_slot).is_none() {
                        hoisted_list.push((he, new_rd, c_slot));
                    }
                }
            }
            for &(he, rd, p_slot) in extra_hoisted {
                let c_slot = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                if rd == 0 {
                    shared_slots.entry(he).or_insert(c_slot);
                } else if hoisted_slots.insert((he, rd), c_slot).is_none() {
                    hoisted_list.push((he, rd, c_slot));
                }
            }
        } else if orig_loose > 0 {
            return Err(VmErr::Bail);
        }
        let cap_count = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
        // Reserve chunk header slot before compiling child chunks.
        self.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        let (uses, post) = self.count_uses_topo(body, &shared_slots);
        let mut scope = ChunkScope {
            skipped_ihs: 0,
            arity,
            cap_count,
            cap_map,
            shared_slots,
            hoisted_slots,
            hoisted_list,
            next_shared: cap_count.checked_add(arity).ok_or(VmErr::Bail)?,
            uses,
        };
        let mut local_code = Vec::new();
        self.emit_preshared(body, &post, &mut scope, &mut local_code)?;
        self.emit_strict(body, &mut scope, &mut local_code, true)?;
        local_code.push(VmOp::Return);
        let has_paired = local_code.iter().any(|op| matches!(
            op,
            VmOp::SwitchNat { mode: NatMode::PairedStep, .. }
        ));
        let memo_kind = if parent.is_none() && (1..=6).contains(&arity) && !has_paired {
            if local_code.iter().any(|op| matches!(
                op,
                VmOp::SwitchNat { mode: NatMode::General, .. }
                    | VmOp::SwitchRec { .. }
                    | VmOp::StructProj { .. }
                    | VmOp::MakeClosure(_)
            )) {
                MEMO_LOOP
            } else if local_code.iter().any(|op| matches!(
                op,
                VmOp::CallDef { .. } | VmOp::FastCall { .. }
            )) {
                MEMO_CALL
            } else {
                MEMO_NONE
            }
        } else {
            MEMO_NONE
        };
        let code_start = u32::try_from(self.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        self.code.extend(local_code);
        let shared_count = scope.next_shared - (cap_count + arity);
        let ch = &mut self.chunks[chunk_idx as usize];
        ch.code_start = code_start;
        ch.code_len = code_len;
        ch.shared_count = shared_count;
        ch.memo = memo_kind;
        Ok(chunk_idx)
    }

    fn is_cacheable_closed(&self, e: E) -> bool {
        let n = self.db.node(e);
        match n.tag {
            Const => {
                let id = n.operands[0];
                !self.db.fast.contains_key(&id)
                    && self.db.prefix.get(id as usize).is_some_and(|en| en.body.is_some())
            }
            App => {
                let mut cur = e;
                while self.db.node(cur).tag == App {
                    cur = E(self.db.node(cur).operands[0]);
                }
                let hn = self.db.node(cur);
                match hn.tag {
                    Const => {
                        let id = hn.operands[0];
                        !self.db.fast.contains_key(&id)
                            && (self.db.prefix.get(id as usize).is_some_and(|en| en.body.is_some())
                                || matches!(self.db.kinds.get(&id), Some(Kind::Rec { .. } | Kind::StructProj { .. })))
                    }
                    ElimNat | Fst | Snd | Lam => true,
                    _ => false,
                }
            }
            ElimNat | Fst | Snd => true,
            _ => false,
        }
    }

    /// Emit code that leaves a lazy value (thunk or immediate atom/local) on the stack
    /// WITHOUT evaluating `e`.
    fn emit_lazy(&mut self, e: E, scope: &mut ChunkScope, out: &mut Vec<VmOp>) -> VmResult<()> {
        if let Some(&slot) = scope.shared_slots.get(&e) {
            out.push(VmOp::LoadSlot(slot));
            return Ok(());
        }
        self.emit_lazy_raw(e, scope, out)?;
        self.maybe_share(e, scope, out)
    }

    /// Emit a lazy value for `e` without consulting or updating `shared_slots` for `e`.
    fn emit_lazy_raw(&mut self, e: E, scope: &mut ChunkScope, out: &mut Vec<VmOp>) -> VmResult<()> {
        let n = self.db.node(e);
        match n.tag {
            Var => {
                let slot = scope.resolve_var(n.operands[0]).ok_or(VmErr::Bail)?;
                out.push(VmOp::LoadSlot(slot));
                return Ok(());
            }
            Zero => {
                out.push(VmOp::PushAtom(Zero, 0));
                return Ok(());
            }
            NatLit => {
                let val = wide(n.operands[0], n.operands[1]);
                if let Ok(v32) = u32::try_from(val) {
                    out.push(VmOp::PushNat(v32));
                } else {
                    let idx = self.add_nat_const(NatConst::Small(val))?;
                    out.push(VmOp::PushNatConst(idx));
                }
                return Ok(());
            }
            NatBig => {
                let idx = self.add_nat_const(NatConst::Big(self.db.words(n).into_boxed_slice()))?;
                out.push(VmOp::PushNatConst(idx));
                return Ok(());
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                out.push(VmOp::PushAtom(n.tag, n.operands[0]));
                return Ok(());
            }
            Nat => {
                out.push(VmOp::PushAtom(Nat, 0));
                return Ok(());
            }
            Const if self.db.arguments(n).is_empty()
                && self.db.prefix.get(n.operands[0] as usize).is_some_and(|en| en.body.is_none()) =>
            {
                out.push(VmOp::PushNullary(n.operands[0]));
                return Ok(());
            }
            Lam => {
                if !self.is_small_expr(e, &scope.shared_slots, 160) {
                    if n.loose_bvars == 0 {
                        out.push(VmOp::PushAst(e));
                    } else {
                        let spec = self.compile_lazy_spec(e, scope)?;
                        out.push(VmOp::MakeLazyAst(spec));
                    }
                    return Ok(());
                }
                let sub = self.compile_closure_with_licm(e, scope, out)?;
                out.push(VmOp::MakeClosure(sub));
                return Ok(());
            }
            _ => {}
        }
        // Closed subexpressions become zero-compile-cost `PushAst` thunks!
        if n.loose_bvars == 0 {
            out.push(VmOp::PushAst(e));
            return Ok(());
        }
        // Large open subexpressions (e.g. embedded termination proofs or cold arms)
        // defer compilation until first force via `MakeLazyAst`.
        if !self.is_small_expr(e, &scope.shared_slots, 128) {
            let spec = self.compile_lazy_spec(e, scope)?;
            out.push(VmOp::MakeLazyAst(spec));
            return Ok(());
        }
        // Small open subexpression: compile eagerly into a fast child thunk chunk.
        let sub = self.compile_chunk(e, Some(scope), false)?;
        out.push(VmOp::MakeThunk(sub));
        Ok(())
    }

    fn maybe_share(&mut self, e: E, scope: &mut ChunkScope, out: &mut Vec<VmOp>) -> VmResult<()> {
        if scope.uses.get(&e).copied().unwrap_or(0) >= 2 && !scope.shared_slots.contains_key(&e) {
            let slot = scope.next_shared;
            scope.next_shared = slot.checked_add(1).ok_or(VmErr::Bail)?;
            scope.shared_slots.insert(e, slot);
            out.push(VmOp::StoreShared(slot));
        }
        Ok(())
    }

    /// Emit code that evaluates `e` to WHNF and leaves the result on the stack.
    fn emit_strict(&mut self, e: E, scope: &mut ChunkScope, out: &mut Vec<VmOp>, tail: bool) -> VmResult<()> {
        if let Some(&slot) = scope.shared_slots.get(&e) {
            out.push(VmOp::LoadForce(slot));
            return Ok(());
        }
        // If `e` is DAG-shared within this chunk (used >= 2 times), allocate it
        // once as a lazy thunk in a shared slot and force it so all later uses
        // see the updated thunk value!
        if !tail && scope.uses.get(&e).copied().unwrap_or(0) >= 2 {
            self.emit_lazy(e, scope, out)?;
            out.push(VmOp::Force);
            return Ok(());
        }
        let n = self.db.node(e);
        if n.loose_bvars == 0 && (scope.arity > 0 || scope.cap_count > 0) && self.is_cacheable_closed(e) {
            out.push(VmOp::PushAst(e));
            out.push(VmOp::Force);
            return Ok(());
        }
        match n.tag {
            Var => {
                let slot = scope.resolve_var(n.operands[0]).ok_or(VmErr::Bail)?;
                out.push(VmOp::LoadForce(slot));
                Ok(())
            }
            Zero => { out.push(VmOp::PushAtom(Zero, 0)); Ok(()) }
            NatLit => {
                let val = wide(n.operands[0], n.operands[1]);
                if let Ok(v32) = u32::try_from(val) {
                    out.push(VmOp::PushNat(v32));
                } else {
                    let idx = self.add_nat_const(NatConst::Small(val))?;
                    out.push(VmOp::PushNatConst(idx));
                }
                Ok(())
            }
            NatBig => {
                let idx = self.add_nat_const(NatConst::Big(self.db.words(n).into_boxed_slice()))?;
                out.push(VmOp::PushNatConst(idx));
                Ok(())
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                out.push(VmOp::PushAtom(n.tag, n.operands[0]));
                Ok(())
            }
            Nat => { out.push(VmOp::PushAtom(Nat, 0)); Ok(()) }
            Lam => {
                let sub = self.compile_closure_with_licm(e, scope, out)?;
                out.push(VmOp::MakeClosure(sub));
                Ok(())
            }
            Pi | Sigma => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                // Record a metadata-only chunk holding `orig_expr` and its captures for readback.
                let sub = self.compile_bind_meta(e, scope)?;
                out.push(VmOp::MakeBind(n.tag, sub));
                Ok(())
            }
            Succ => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                out.push(VmOp::MakeSucc);
                Ok(())
            }
            Pair => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                self.emit_lazy(E(n.operands[1]), scope, out)?;
                self.emit_lazy(E(n.operands[2]), scope, out)?;
                out.push(VmOp::MakePair);
                Ok(())
            }
            Fst => {
                self.emit_strict(E(n.operands[0]), scope, out, false)?;
                out.push(VmOp::Fst { tail });
                Ok(())
            }
            Snd => {
                self.emit_strict(E(n.operands[0]), scope, out, false)?;
                out.push(VmOp::Snd { tail });
                Ok(())
            }
            ElimNat => self.emit_elim_nat(e, &[], scope, out, tail),
            J => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                self.emit_lazy(E(n.operands[1]), scope, out)?;
                self.emit_lazy(E(n.operands[2]), scope, out)?;
                out.push(VmOp::ElimJ { tail });
                Ok(())
            }
            ElimSquash => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                self.emit_lazy(E(n.operands[1]), scope, out)?;
                self.emit_lazy(E(n.operands[2]), scope, out)?;
                out.push(VmOp::ElimSquash { tail });
                Ok(())
            }
            UnsquashEmpty => {
                self.emit_lazy(E(n.operands[0]), scope, out)?;
                out.push(VmOp::UnsquashEmpty { tail });
                Ok(())
            }
            Id | Refl | SEq | SRefl | Squash | MkSquash | ElimEmpty | ElimSEmpty => {
                let arity = n.tag.arity();
                for &op in &n.operands[..arity] {
                    self.emit_lazy(E(op), scope, out)?;
                }
                out.push(VmOp::MakeNode(n.tag, arity as u8));
                Ok(())
            }
            Const => self.emit_const_app(e, &[], scope, out, tail),
            App => {
                let mut cur = e;
                let mut args = Vec::new();
                while self.db.node(cur).tag == App {
                    let cn = self.db.node(cur);
                    args.push(E(cn.operands[1]));
                    cur = E(cn.operands[0]);
                }
                args.reverse();
                let hn = self.db.node(cur);
                match hn.tag {
                    Const => self.emit_const_app(cur, &args, scope, out, tail),
                    ElimNat => self.emit_elim_nat(cur, &args, scope, out, tail),
                    Lam => {
                        // Immediate beta-redex (`let` binding or applied lambda):
                        // compile `cur` into a flattened chunk and call directly!
                        let sub = self.compile_chunk(cur, Some(scope), true)?;
                        let lam_arity = usize::from(self.chunks[sub as usize].arity);
                        if args.len() >= lam_arity {
                            let strict_arg = self.lam_strict_arg(cur, lam_arity, 8);
                            for (i, &a) in args[..lam_arity].iter().enumerate() {
                                if strict_arg == Some(i) {
                                    self.emit_strict(a, scope, out, false)?;
                                } else {
                                    self.emit_lazy(a, scope, out)?;
                                }
                            }
                            let extra = args.len() - lam_arity;
                            if extra == 0 {
                                out.push(VmOp::CallChunk { chunk: sub, argc: lam_arity as u16, tail });
                            } else {
                                out.push(VmOp::CallChunk { chunk: sub, argc: lam_arity as u16, tail: false });
                                for &a in &args[lam_arity..] {
                                    self.emit_lazy(a, scope, out)?;
                                }
                                out.push(VmOp::Apply { argc: u16::try_from(extra).map_err(|_| VmErr::Bail)?, tail });
                            }
                        } else {
                            out.push(VmOp::MakeClosure(sub));
                            for &a in &args {
                                self.emit_lazy(a, scope, out)?;
                            }
                            out.push(VmOp::Apply { argc: u16::try_from(args.len()).map_err(|_| VmErr::Bail)?, tail });
                        }
                        Ok(())
                    }
                    _ => {
                        self.emit_strict(cur, scope, out, false)?;
                        for &a in &args {
                            self.emit_lazy(a, scope, out)?;
                        }
                        out.push(VmOp::Apply { argc: u16::try_from(args.len()).map_err(|_| VmErr::Bail)?, tail });
                        Ok(())
                    }
                }
            }
        }
    }

    fn compile_bind_meta(&mut self, orig_expr: E, parent: &ChunkScope) -> VmResult<u16> {
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let orig_loose = self.db.node(orig_expr).loose_bvars;
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        self.collect_caps_from_parent(orig_expr, 0, parent, &mut cap_from_parent, &mut cap_db, None)?;
        let cap_count = u16::try_from(cap_from_parent.len()).map_err(|_| VmErr::Bail)?;
        self.chunks.push(Chunk {
            code_start: 0,
            code_len: 0,
            arity: 0,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose,
        });
        Ok(chunk_idx)
    }

    fn emit_elim_nat(&mut self, elim: E, extra: &[E], scope: &mut ChunkScope, out: &mut Vec<VmOp>, tail: bool) -> VmResult<()> {
        let n = self.db.node(elim);
        let [motive, base, step, target] = n.operands.map(E);
        let mode = self.classify_nat_step(step, scope)?;
        self.emit_lazy(motive, scope, out)?;
        self.emit_lazy(base, scope, out)?;
        self.emit_lazy(step, scope, out)?;
        if matches!(mode, NatMode::AddStep(_)) {
            self.emit_lazy(target, scope, out)?;
        } else {
            self.emit_strict(target, scope, out, false)?;
        }
        for &a in extra {
            self.emit_lazy(a, scope, out)?;
        }
        let argc = u16::try_from(extra.len()).map_err(|_| VmErr::Bail)?;
        out.push(VmOp::SwitchNat { mode, argc, tail });
        Ok(())
    }

    fn classify_nat_step(&mut self, step: E, scope: &ChunkScope) -> VmResult<NatMode> {
        if self.db.succ_step(step) {
            return Ok(NatMode::SuccStep);
        }
        if let Some(c) = self.db.add_step(step) {
            // `c` mentions neither `k` (`Var(1)`) nor `ih` (`Var(0)`).
            // Check if `c` is a literal, closed term, or outer var `Var(i >= 2)`.
            let cn = self.db.node(c);
            let ok = matches!(cn.tag, Zero | NatLit | NatBig)
                || cn.loose_bvars == 0
                || (cn.tag == Var && cn.operands[0] >= 2);
            if ok {
                // Compile a small chunk for `c` (note `c` lives under 2 extra binders!).
                let sub = self.compile_shifted_addend(c, scope)?;
                return Ok(NatMode::AddStep(sub));
            }
        }
        if self.db.paired_step(step) {
            return Ok(NatMode::PairedStep);
        }
        // Check `CaseOnly`: `λ k ih. body` where `body` ignores `ih` (`Var(0)`).
        let sn = self.db.node(step);
        if sn.tag == Lam {
            let inner = self.db.node(E(sn.operands[1]));
            if inner.tag == Lam && (self.db.node(E(inner.operands[1])).free_mask() & 1) == 0 {
                return Ok(NatMode::CaseOnly);
            }
        }
        Ok(NatMode::General)
    }

    /// Compile an invariant addend `c` that sits under 2 unused binders `(k, ih)`
    /// inside `step = λ k ih. add c ih`.
    fn compile_shifted_addend(&mut self, c: E, parent: &ChunkScope) -> VmResult<u16> {
        let chunk_idx = u16::try_from(self.chunks.len()).map_err(|_| VmErr::Bail)?;
        let cn = self.db.node(c);
        let mut cap_from_parent = Vec::new();
        let mut cap_db = Vec::new();
        let mut local_code = Vec::new();
        match cn.tag {
            Zero => local_code.push(VmOp::PushAtom(Zero, 0)),
            NatLit => {
                let val = wide(cn.operands[0], cn.operands[1]);
                if let Ok(v32) = u32::try_from(val) {
                    local_code.push(VmOp::PushNat(v32));
                } else {
                    let idx = self.add_nat_const(NatConst::Small(val))?;
                    local_code.push(VmOp::PushNatConst(idx));
                }
            }
            NatBig => {
                let idx = self.add_nat_const(NatConst::Big(self.db.words(cn).into_boxed_slice()))?;
                local_code.push(VmOp::PushNatConst(idx));
            }
            Var if cn.operands[0] >= 2 => {
                let p_slot = parent.resolve_var(cn.operands[0] - 2).ok_or(VmErr::Bail)?;
                cap_from_parent.push(p_slot);
                cap_db.push(u16::try_from(cn.operands[0] - 2).map_err(|_| VmErr::Bail)?);
                local_code.push(VmOp::LoadForce(0));
            }
            _ if cn.loose_bvars == 0 => {
                local_code.push(VmOp::PushAst(c));
                local_code.push(VmOp::Force);
            }
            _ => return Err(VmErr::Bail),
        }
        local_code.push(VmOp::Return);
        let code_start = u32::try_from(self.code.len()).map_err(|_| VmErr::Bail)?;
        let code_len = u32::try_from(local_code.len()).map_err(|_| VmErr::Bail)?;
        self.code.extend(local_code);
        let cap_count = cap_from_parent.len() as u16;
        self.chunks.push(Chunk {
            code_start,
            code_len,
            arity: 0,
            cap_count,
            shared_count: 0,
            memo: MEMO_NONE,
            is_lam_body: false,
            orig_expr: c,
            cap_from_parent: cap_from_parent.into_boxed_slice(),
            cap_db: cap_db.into_boxed_slice(),
            orig_loose: 0,
        });
        Ok(chunk_idx)
    }

    /// Return the unique de Bruijn variable guaranteed to be evaluated to WHNF first
    /// on every execution path of `e`, without forcing any other subexpression first.
    fn head_strict_var(&self, e: E, depth: u32) -> Option<u32> {
        if depth == 0 { return None; }
        let n = self.db.node(e);
        match n.tag {
            Var => Some(n.operands[0]),
            Fst | Snd => self.head_strict_var(E(n.operands[0]), depth - 1),
            ElimNat => {
                if self.db.add_step(E(n.operands[2])).is_some() { return None; }
                self.head_strict_var(E(n.operands[3]), depth - 1)
            }
            App => {
                let mut cur = e;
                let mut args = Vec::new();
                while self.db.node(cur).tag == App {
                    let cn = self.db.node(cur);
                    args.push(E(cn.operands[1]));
                    cur = E(cn.operands[0]);
                }
                args.reverse();
                let hn = self.db.node(cur);
                match hn.tag {
                    Const => {
                        let id = hn.operands[0];
                        let entry = self.db.prefix.get(id as usize)?;
                        if entry.body.is_some() {
                            if self.db.arguments(hn).len() != usize::from(entry.params) {
                                return None;
                            }
                            if let Some(&op) = self.db.fast.get(&id) && args.len() >= op.arity() {
                                return self.head_strict_var(args[op.wants()[0].0], depth - 1);
                            }
                            let sa = self.def_strict_arg(id, args.len(), depth - 1)?;
                            self.head_strict_var(args[sa], depth - 1)
                        } else {
                            match self.db.kinds.get(&id) {
                                Some(&Kind::StructProj { params, .. }) if args.len() > params => {
                                    self.head_strict_var(args[params], depth - 1)
                                }
                                Some(&Kind::Rec { prefix, indices, .. }) if args.len() > prefix + indices => {
                                    self.head_strict_var(args[prefix + indices], depth - 1)
                                }
                                _ => None,
                            }
                        }
                    }
                    ElimNat => {
                        if self.db.add_step(E(hn.operands[2])).is_some() { return None; }
                        self.head_strict_var(E(hn.operands[3]), depth - 1)
                    }
                    Lam => {
                        let mut body = cur;
                        let mut total_lams = 0usize;
                        while self.db.node(body).tag == Lam {
                            total_lams += 1;
                            body = E(self.db.node(body).operands[1]);
                        }
                        if args.len() < total_lams { return None; }
                        let v = self.head_strict_var(body, depth - 1)? as usize;
                        if v < total_lams {
                            self.head_strict_var(args[total_lams - 1 - v], depth - 1)
                        } else {
                            u32::try_from(v - total_lams).ok()
                        }
                    }
                    _ => self.head_strict_var(cur, depth - 1),
                }
            }
            _ => None,
        }
    }

    fn lam_strict_arg(&self, lam: E, arity: usize, depth: u32) -> Option<usize> {
        let mut body = lam;
        for _ in 0..arity {
            if self.db.node(body).tag != Lam { return None; }
            body = E(self.db.node(body).operands[1]);
        }
        let v = self.head_strict_var(body, depth)? as usize;
        (v < arity).then(|| arity - 1 - v)
    }

    fn def_strict_arg(&self, id: u32, argc: usize, depth: u32) -> Option<usize> {
        if depth == 0 { return None; }
        let body_root = self.db.prefix.get(id as usize)?.body?;
        let mut body = body_root;
        let mut arity = 0usize;
        while self.db.node(body).tag == Lam {
            arity += 1;
            body = E(self.db.node(body).operands[1]);
        }
        if arity == 0 || argc < arity { return None; }
        let v = self.head_strict_var(body, depth)? as usize;
        (v < arity).then(|| arity - 1 - v)
    }

    fn emit_const_app(&mut self, head: E, args: &[E], scope: &mut ChunkScope, out: &mut Vec<VmOp>, tail: bool) -> VmResult<()> {
        let hn = self.db.node(head);
        let id = hn.operands[0];
        let lvl_args = self.db.arguments(hn);
        let lvl = self.intern_levels(lvl_args)?;
        let argc = u16::try_from(args.len()).map_err(|_| VmErr::Bail)?;
        let entry = self.db.prefix.get(id as usize).ok_or(VmErr::Bail)?;
        if entry.body.is_some() {
            if lvl == 0
                && let Some(&op) = self.db.fast.get(&id)
                && args.len() >= op.arity()
            {
                let wt = match op {
                    Op::Word(fam, _) => self.db.words.get(&fam).copied(),
                    _ => None,
                };
                let (first_strict, first_want) = op.wants()[0];
                let second_strict = matches!(op, Op::Word(_, WordOp::OfNat))
                    && args.len() >= 2
                    && {
                        let n0 = self.db.node(args[0]);
                        n0.tag == NatLit && {
                            let w = wide(n0.operands[0], n0.operands[1]);
                            w >= 1 && w <= u64::from(MAX_WIDTH)
                        }
                    };
                for (i, &a) in args.iter().enumerate() {
                    if i == first_strict {
                        if first_want == Want::Word && self.db.node(a).tag == Var {
                            self.emit_lazy(a, scope, out)?;
                        } else {
                            self.emit_strict(a, scope, out, false)?;
                        }
                    } else if second_strict && i == 1 {
                        self.emit_strict(a, scope, out, false)?;
                    } else {
                        self.emit_lazy(a, scope, out)?;
                    }
                }
                let site = u16::try_from(self.fast_sites.len()).map_err(|_| VmErr::Bail)?;
                self.fast_sites.push(FastSite { id, op, wt, argc });
                out.push(VmOp::FastCall { site, tail });
                return Ok(());
            }
            let strict_arg = if lvl_args.len() == usize::from(entry.params) {
                self.def_strict_arg(id, args.len(), 8)
            } else {
                None
            };
            for (i, &a) in args.iter().enumerate() {
                if strict_arg == Some(i) {
                    self.emit_strict(a, scope, out, false)?;
                } else {
                    self.emit_lazy(a, scope, out)?;
                }
            }
            out.push(VmOp::CallDef { id, lvl, argc, tail });
            return Ok(());
        }
        match self.db.kinds.get(&id) {
            Some(&Kind::StructProj { ctor, params, field }) if args.len() > params => {
                let stuck_args = if params == 0 {
                    0
                } else {
                    let mut tmp = Vec::with_capacity(params);
                    for &a in &args[..params] {
                        tmp.push(self.compile_stuck_proj_arg(a, scope)?);
                    }
                    if self.proj_stuck_args.ends_with(&tmp) {
                        (self.proj_stuck_args.len() - params) as u32
                    } else {
                        let start = u32::try_from(self.proj_stuck_args.len()).map_err(|_| VmErr::Bail)?;
                        self.proj_stuck_args.extend_from_slice(&tmp);
                        start
                    }
                };
                let extra_argc = u16::try_from(args.len() - (params + 1)).map_err(|_| VmErr::Bail)?;
                let site_idx = u16::try_from(self.proj_sites.len()).map_err(|_| VmErr::Bail)?;
                self.proj_sites.push(ProjSite {
                    id,
                    ctor,
                    lvl,
                    params: u16::try_from(params).map_err(|_| VmErr::Bail)?,
                    field: u16::try_from(field).map_err(|_| VmErr::Bail)?,
                    extra_argc,
                    stuck_args,
                });
                self.emit_strict(args[params], scope, out, false)?;
                for &a in &args[params + 1..] { self.emit_lazy(a, scope, out)?; }
                out.push(VmOp::StructProj { site: site_idx, tail });
            }
            Some(&Kind::Rec { first, params, prefix, indices }) if args.len() > prefix + indices => {
                let target_pos = prefix + indices;
                if let Some(minors) = self.branch_arms(id, first, args) {
                    let mut arms = Vec::with_capacity(minors.len());
                    for arm in minors {
                        let chunk = self.compile_arm(&arm, scope)?;
                        arms.push(BranchRecArm { ctor_id: arm.ctor, field_count: arm.count, chunk, absorbed: arm.absorbed });
                    }
                    let stuck_chunk = self.compile_stuck_rec(id, lvl, &args[..target_pos], scope)?;
                    let extra_argc = u16::try_from(args.len() - (target_pos + 1)).map_err(|_| VmErr::Bail)?;
                    let site_idx = u16::try_from(self.branch_sites.len()).map_err(|_| VmErr::Bail)?;
                    self.branch_sites.push(BranchRecSite {
                        params: u16::try_from(params).map_err(|_| VmErr::Bail)?,
                        prefix: u16::try_from(prefix).map_err(|_| VmErr::Bail)?,
                        indices: u16::try_from(indices).map_err(|_| VmErr::Bail)?,
                        extra_argc,
                        arms: arms.into_boxed_slice(),
                        stuck_chunk,
                    });
                    self.emit_strict(args[target_pos], scope, out, false)?;
                    for &a in &args[target_pos + 1..] { self.emit_lazy(a, scope, out)?; }
                    out.push(VmOp::BranchRec { site: site_idx, tail });
                } else {
                    for &a in &args[..target_pos] { self.emit_lazy(a, scope, out)?; }
                    self.emit_strict(args[target_pos], scope, out, false)?;
                    for &a in &args[target_pos + 1..] { self.emit_lazy(a, scope, out)?; }
                    let site_idx = u16::try_from(self.switch_sites.len()).map_err(|_| VmErr::Bail)?;
                    self.switch_sites.push(SwitchRecSite {
                        id,
                        lvl,
                        params: u16::try_from(params).map_err(|_| VmErr::Bail)?,
                        prefix: u16::try_from(prefix).map_err(|_| VmErr::Bail)?,
                        indices: u16::try_from(indices).map_err(|_| VmErr::Bail)?,
                        argc,
                    });
                    out.push(VmOp::SwitchRec { site: site_idx, tail });
                }
            }
            Some(Kind::Proj { .. }) if args.len() > self.db.kinds.get(&id).map_or(usize::MAX, |k| match *k { Kind::Proj { target, .. } => target, _ => usize::MAX }) => {
                // Saturated coinductive projection: bail to NbE only if executed.
                out.push(VmOp::Bail);
            }
            Some(Kind::Ctor { .. }) => {
                if args.is_empty() && lvl == 0 {
                    out.push(VmOp::PushNullary(id));
                } else {
                    for &a in args { self.emit_lazy(a, scope, out)?; }
                    out.push(VmOp::MakeCtor { id, lvl, argc });
                }
            }
            _ => {
                if args.is_empty() && lvl == 0 {
                    out.push(VmOp::PushNullary(id));
                } else {
                    for &a in args { self.emit_lazy(a, scope, out)?; }
                    out.push(VmOp::MakePap { id, lvl, argc });
                }
            }
        }
        Ok(())
    }
}

// ============================================================================
// VM Execution Engine & Checker Integration
// ============================================================================

impl Arena {
    fn compile_def(&mut self, id: u32) -> VmResult<Arc<VmDef>> {
        if let Some(cached) = self.vm_code.get(&id) {
            return Ok(cached.clone());
        }
        let Some(entry) = self.prefix.get(id as usize) else {
            return Err(VmErr::Hard(Error::Unknown(id)));
        };
        let Some(body) = entry.body else {
            return Err(VmErr::Bail);
        };
        let def = match Compiler::compile_root(self, body) {
            Ok(unit) => Arc::new(VmDef::Compiled(Arc::new(unit))),
            Err(VmErr::Bail) => Arc::new(VmDef::Skip),
            Err(e) => return Err(e),
        };
        self.vm_code.insert(id, def.clone());
        Ok(def)
    }

    /// Cache compiled open/anonymous chunks on `Arena` across `def_eq` transactions:
    /// `kind`: `0 = compile_open`, `1 = compile_open_lam`, `2 = compile_lam_body`, `3 = compile_root`.
    fn compile_open_cached(&mut self, expr: E, kind: u8) -> VmResult<Arc<CompiledUnit>> {
        if let Some(cached) = self.vm_open_code.get(&(expr, kind)) {
            return match &**cached {
                VmDef::Compiled(u) => Ok(u.clone()),
                VmDef::Skip => Err(VmErr::Bail),
            };
        }
        let res = match kind {
            0 => Compiler::compile_open(self, expr),
            1 => Compiler::compile_open_lam(self, expr),
            2 => Compiler::compile_lam_body(self, expr),
            _ => Compiler::compile_root(self, expr),
        };
        let def = match res {
            Ok(unit) => Arc::new(VmDef::Compiled(Arc::new(unit))),
            Err(VmErr::Bail) => Arc::new(VmDef::Skip),
            Err(e) => return Err(e),
        };
        self.vm_open_code.insert((expr, kind), def.clone());
        self.vm_open_max = self.vm_open_max.max(expr.0 + 1);
        match &*def {
            VmDef::Compiled(u) => Ok(u.clone()),
            VmDef::Skip => Err(VmErr::Bail),
        }
    }
}

#[allow(clippy::too_many_arguments)]
impl Checker<'_> {
    /// Entrypoint hooked from `Checker::force` and `Checker::force_nat`.
    /// Returns `Ok(Some(v))` when the VM evaluated `t` completely, or `Ok(None)`
    /// to fall through to NbE (`value.rs`).
    pub(super) fn try_vm_force(&mut self, t: T, total_nat: bool) -> Result<Option<V>> {
        if self.open.is_some() || self.vm.in_vm_eval || self.vm.in_vm_recheck || self.vm.whole {
            return Ok(None);
        }
        if !self.vm.vm_thunk_bailed.is_empty() && self.vm.vm_thunk_bailed.contains(&t) {
            return Ok(None);
        }
        self.vm.in_vm_eval = true;
        let out = self.try_vm_force_inner(t, total_nat);
        self.vm.in_vm_eval = false;
        let Some((src, v)) = out? else {
            return Ok(None);
        };
        if self.db.doubts.is_some() {
            self.vm_recheck(t, src, total_nat, v);
        }
        self.vm.replace(t, v);
        let mut wb = std::mem::take(&mut self.vm.vm_rt.scratch_wb);
        for &(wb_t, wb_v) in &wb {
            self.vm.settle(wb_t, wb_v);
        }
        wb.clear();
        self.vm.vm_rt.scratch_wb = wb;
        let mut cwb = std::mem::take(&mut self.vm.vm_rt.scratch_closed_wb);
        for &(expr, ls, wb_v) in &cwb {
            let _ = self.vm.settle_closed(expr, ls, wb_v);
        }
        cwb.clear();
        self.vm.vm_rt.scratch_closed_wb = cwb;
        Ok(Some(v))
    }

    /// Most open applications being compared by the checker have no
    /// computation at the head. Inspect just the spine, never its arguments.
    fn open_redex(&self, mut t: T) -> bool {
        let mut argc = 0;
        let reducible = |id, argc| {
            self.db.prefix.get(id as usize).is_some_and(|en| en.body.is_some())
                || match self.db.kinds.get(&id) {
                    Some(&Kind::StructProj { params, .. }) => argc > params,
                    Some(&Kind::Rec { prefix, indices, .. }) => argc > prefix + indices,
                    _ => false,
                }
        };
        while argc < 64 {
            // Queries often stop on a neutral application. Reading back a
            // long spine built by NbE can duplicate its argument thunks.
            // Keep those spines in NbE. This limit only counts Src::Node
            // arguments on the way to the head, never the term's children.
            if self.query && argc > 3 { return false }
            if let Some(v) = self.vm.known(t) {
                return match self.vm.val(v) {
                    Val::Const(id, _) => reducible(id, argc),
                    Val::Bind { tag: Lam, .. } => argc != 0,
                    Val::App { head, n, .. } => matches!(self.vm.val(head), Val::Const(id, _) if reducible(id, argc + n as usize)),
                    _ => false,
                }
            }
            match self.vm.thunk_src(t) {
                Src::Node(App, [f, ..]) => { t = f; argc += 1; }
                Src::Node(Fst | Snd | ElimNat, _) => return true,
                Src::Term(mut e, _) => {
                    let bare = argc == 0;
                    while argc < 64 {
                        let n = self.db.node(e);
                        match n.tag {
                            App => { e = E(n.operands[0]); argc += 1; }
                            Const => {
                                let id = n.operands[0];
                                if !reducible(id, argc) { return false }
                                // A bare open term with an indexed result
                                // can likewise be expensive to read back.
                                if !bare { return true }
                                let Some(entry) = self.db.prefix.get(id as usize) else { return false };
                                let mut ty = self.db.node(entry.ty);
                                for _ in 0..argc {
                                    if ty.tag != Pi { return false }
                                    ty = self.db.node(E(ty.operands[1]));
                                }
                                return matches!(ty.tag, Nat | Const);
                            }
                            Lam => return argc != 0,
                            Fst | Snd | ElimNat | Succ => return true,
                            _ => return false,
                        }
                    }
                    break;
                }
                _ => return false,
            }
        }
        false
    }

    fn try_vm_force_inner(&mut self, t: T, total_nat: bool) -> Result<Option<(Src, V)>> {
        self.vm.vm_rt.scratch_wb.clear();
        self.vm.vm_rt.scratch_closed_wb.clear();
        if self.vm.vm_rt.heap.len() > PERSIST_HEAP_WATERMARK
            || self.vm.vm_rt.thunks.len() > PERSIST_THUNK_WATERMARK
        {
            self.vm.vm_rt.reset_persistent();
        }
        let src = self.vm.thunk_src(t);
        let root_val = if let Some(&vm_v) = self.vm.vm_rt.t_to_vm.get(&t) {
            self.vm.vm_rt.clear_eval_stacks();
            self.vm.vm_rt.dirty = true;
            vm_v
        } else {
            match src {
                Src::Term(e, env) => {
                    let n = self.db.node(e);
                    if n.loose_bvars == 0 && !self.vm.vm_bailed.is_empty() && self.vm.vm_bailed.contains(&e) {
                        return Ok(None);
                    }
                    // Skip trivial WHNF heads that NbE finishes in 1 step.
                    if !total_nat && matches!(
                        n.tag,
                        Sort | Pi | Sigma | Lam | Unit | Triv | Empty | SEmpty
                            | Nat | Zero | NatLit | NatBig | Succ | Pair
                            | Id | Refl | SEq | SRefl | Squash | MkSquash | ElimEmpty | ElimSEmpty
                    ) {
                        return Ok(None);
                    }
                    if total_nat && matches!(
                        n.tag,
                        Sort | Pi | Sigma | Lam | Unit | Triv | Empty | SEmpty
                            | Nat | Zero | NatLit | NatBig | Pair
                            | Id | Refl | SEq | SRefl | Squash | MkSquash | ElimEmpty | ElimSEmpty
                    ) {
                        return Ok(None);
                    }
                    if n.tag == Const && self.db.prefix.get(n.operands[0] as usize).is_some_and(|en| en.body.is_none()) {
                        return Ok(None);
                    }
                    // Comparing arguments speculatively can be abandoned
                    // and retried. Keep the original open spines for NbE
                    // instead of rebuilding them from a neutral VM result.
                    if n.loose_bvars > 0 && !self.vm.ctx.is_empty() && (self.trying || self.query || !self.open_redex(t)) {
                        return Ok(None);
                    }
                    let ls = self.vm.env_ls(env);
                    self.vm.vm_rt.clear_eval_stacks();
                    self.vm.vm_rt.dirty = true;
                    let lifted = if n.loose_bvars == 0 {
                        self.vm_ast_thunk(e, ls)
                    } else {
                        self.lift_open_term(e, env, ls)
                    };
                    match lifted {
                        Ok(v) => v,
                        Err(VmErr::Hard(err)) => {
                            self.vm.vm_rt.reset_persistent();
                            return Err(err);
                        }
                        Err(VmErr::Bail) => {
                            self.vm.vm_rt.unwind_bail();
                            self.record_vm_bail(t, src);
                            return Ok(None);
                        }
                    }
                }
                Src::Node(tag @ (App | Fst | Snd | ElimNat), xs) => {
                    if tag == App && self.vm.known(xs[1]).is_some_and(|v| matches!(self.vm.val(v), Val::Var(_))) {
                        return Ok(None);
                    }
                    if !self.vm.ctx.is_empty() && (self.trying || !self.open_redex(t)) {
                        return Ok(None);
                    }
                    self.vm.vm_rt.clear_eval_stacks();
                    self.vm.vm_rt.dirty = true;
                    match self.lift_nbe_thunk(t) {
                        Ok(v) => v,
                        Err(VmErr::Bail) => {
                            self.vm.vm_rt.unwind_bail();
                            self.vm.vm_thunk_bailed.insert(t);
                            return Ok(None);
                        }
                        Err(VmErr::Hard(err)) => {
                            self.vm.vm_rt.reset_persistent();
                            return Err(err);
                        }
                    }
                }
                _ => return Ok(None),
            }
        };

        // Snapshot unary_nat counters so a bail doesn't double-count before NbE runs.
        let saved_unary = (self.db.unary_nat_steps, self.db.unary_nat_max_lit);
        let res = self.vm_eval_root(root_val, total_nat, (PERSIST_HEAP_WATERMARK, PERSIST_THUNK_WATERMARK));
        match res {
            Ok(vm_val) => {
                let mut memo = std::mem::take(&mut self.vm.vm_rt.readback_memo);
                let nb_res = self.readback_val(vm_val, &mut memo);
                let v = match nb_res {
                    Ok(v) => {
                        // Write back forced `TAG_NBE(nbe_t)` sub-thunks so sibling calls
                        // (e.g. elements of an AES output block) reuse shared results in O(1).
                        if !self.vm.vm_rt.nbe_to_writeback.is_empty() {
                            let pairs = std::mem::take(&mut self.vm.vm_rt.nbe_to_writeback);
                            let mut wb = std::mem::take(&mut self.vm.vm_rt.scratch_wb);
                            for &(nbe_t, lifted) in &pairs {
                                if self.vm.known(nbe_t).is_none()
                                    && lifted.tag() == TAG_THUNK
                                    && let VmThunk::Done(done_v) = self.vm.vm_rt.thunks[lifted.payload() as usize]
                                    && let Ok(wb_v) = self.readback_val(done_v, &mut memo)
                                {
                                    wb.push((nbe_t, wb_v));
                                }
                            }
                            self.vm.vm_rt.scratch_wb = wb;
                            self.vm.vm_rt.nbe_to_writeback = pairs;
                        }
                        // Write back forced closed AST sub-thunks into `Values::closed`
                        // so subsequent `try_vm_force` calls reuse shared closed results in O(1).
                        if !self.vm.vm_rt.ast_to_writeback.is_empty() {
                            let pairs = std::mem::take(&mut self.vm.vm_rt.ast_to_writeback);
                            let mut cwb = std::mem::take(&mut self.vm.vm_rt.scratch_closed_wb);
                            for &(expr, ls, idx) in &pairs {
                                if self.vm.closed_known(expr, ls).is_none()
                                    && let VmThunk::Done(done_v) = self.vm.vm_rt.thunks[idx as usize]
                                    && (self.vm.has_closed(expr, ls)
                                        || self.vm.vm_rt.val_rb_v.contains_key(&done_v.0)
                                        || matches!(
                                            done_v.tag(),
                                            TAG_NAT_SMALL
                                                | TAG_NAT_BIG
                                                | TAG_WORD_INLINE
                                                | TAG_WORD64
                                                | TAG_WORD_BIG
                                                | TAG_NULLARY
                                                | TAG_ATOM
                                        ))
                                    && let Ok(wb_v) = self.readback_val(done_v, &mut memo)
                                {
                                    cwb.push((expr, ls, wb_v));
                                }
                            }
                            self.vm.vm_rt.scratch_closed_wb = cwb;
                            self.vm.vm_rt.ast_to_writeback = pairs;
                        }
                        self.vm.vm_rt.readback_memo = memo;
                        self.vm.vm_rt.clear_eval_stacks();
                        v
                    }
                    Err(VmErr::Hard(err)) => {
                        self.vm.vm_rt.readback_memo = memo;
                        self.vm.vm_rt.reset_persistent();
                        return Err(err);
                    }
                    Err(VmErr::Bail) => {
                        self.vm.vm_rt.readback_memo = memo;
                        self.vm.vm_rt.unwind_bail();
                        (self.db.unary_nat_steps, self.db.unary_nat_max_lit) = saved_unary;
                        self.record_vm_bail(t, src);
                        return Ok(None);
                    }
                };
                Ok(Some((src, v)))
            }
            Err(VmErr::Bail) => {
                self.vm.vm_rt.unwind_bail();
                (self.db.unary_nat_steps, self.db.unary_nat_max_lit) = saved_unary;
                self.record_vm_bail(t, src);
                Ok(None)
            }
            Err(VmErr::Hard(err)) => {
                self.vm.vm_rt.reset_persistent();
                Err(err)
            }
        }
    }

    #[inline]
    fn vm_ast_thunk(&mut self, expr: E, ls: Ls) -> VmResult<VmVal> {
        if let Some(&v) = self.vm.vm_rt.closed_ast.get(&(expr, ls)) {
            return Ok(v);
        }
        if let Some(t) = self.vm.closed_known(expr, ls) {
            let v = VmVal::nbe(t);
            self.vm.vm_rt.closed_ast.insert((expr, ls), v);
            return Ok(v);
        }
        self.vm.vm_rt.alloc_ast_thunk(expr, ls)
    }

    fn record_vm_bail(&mut self, t: T, src: Src) {
        if let Src::Term(e, _) = src && self.db.node(e).loose_bvars == 0 {
            self.vm.vm_bailed.insert(e);
        } else {
            self.vm.vm_thunk_bailed.insert(t);
        }
    }

    fn open_unit(&mut self, e: E) -> VmResult<u32> {
        if let Some(&idx) = self.vm.vm_rt.anon_open_ids.get(&e) { return Ok(idx) }
        let unit = self.db.compile_open_cached(e, 0)?;
        let idx = self.vm.vm_rt.push_anon_unit(unit)?;
        self.vm.vm_rt.anon_open_ids.insert(e, idx);
        Ok(idx)
    }

    /// Lift an open `Src::Term(e, env)` into a compiled chunk thunk capturing `env` entries.
    fn lift_open_term(&mut self, e: E, env: N, ls: Ls) -> VmResult<VmVal> {
        // Below a binder a call often encloses a large certificate. Leave
        // its syntax in the arena and inspect only the demanded constructors.
        // A lambda still gets a compiled body and its precise capture list.
        if !self.vm.ctx.is_empty() && self.db.node(e).tag != Lam {
            return self.vm.vm_rt.alloc_thunk(VmThunk::OpenAst { expr: e, env });
        }
        let unit_idx = self.open_unit(e)?;
        let cap_len = self.vm.vm_rt.units[unit_idx as usize].chunks[0].cap_count;
        let cap_off = self.vm.vm_rt.heap.len();
        if cap_off + usize::from(cap_len) > MAX_VM_HEAP {
            return Err(VmErr::Hard(Error::Overflow));
        }
        for i in 0..usize::from(cap_len) {
            let db_i = u32::from(self.vm.vm_rt.units[unit_idx as usize].chunks[0].cap_db[i]);
            let t_i = self.vm.lookup(env, db_i)?;
            self.vm.vm_rt.heap.push(VmVal::nbe(t_i).0);
        }
        self.vm.vm_rt.alloc_thunk(VmThunk::Chunk {
            unit: unit_idx,
            chunk: 0,
            ls,
            cap_off: cap_off as u32,
            cap_len,
        })
    }

    /// Lift one layer of an NbE thunk (`Src::Term` / `Src::Node` / `Src::Done`) into a `VmVal`.
    fn lift_nbe_thunk(&mut self, t: T) -> VmResult<VmVal> {
        if let Some(&vm_v) = self.vm.vm_rt.t_to_vm.get(&t)
            && (self.vm.known(t).is_none()
                || (vm_v.tag() == TAG_THUNK
                    && matches!(self.vm.vm_rt.thunks[vm_v.payload() as usize], VmThunk::Done(_))))
        {
            return Ok(vm_v);
        }
        if let Some(v) = self.vm.known(t) {
            return self.lift_nbe_val(v, t);
        }
        match self.vm.thunk_src(t) {
            Src::Term(e, env) => {
                let ls = self.vm.env_ls(env);
                if self.db.node(e).loose_bvars == 0 {
                    self.vm_ast_thunk(e, ls)
                } else {
                    self.lift_open_term(e, env, ls)
                }
            }
            Src::Node(App, [f, x, ..]) => {
                // The main loop forces the head one application at a time.
                self.vm.vm_rt.alloc_thunk(VmThunk::App { f: VmVal::nbe(f), x: VmVal::nbe(x) })
            }
            Src::Node(ElimNat, [m, b, s, n]) => {
                let mode = if let Src::Term(step, _) = self.vm.thunk_src(s) {
                    if self.db.succ_step(step) {
                        NatMode::SuccStep
                    } else if self.db.add_step(step).is_some() {
                        return Err(VmErr::Bail);
                    } else if self.db.paired_step(step) {
                        NatMode::PairedStep
                    } else {
                        let sn = self.db.node(step);
                        if sn.tag == Lam
                            && self.db.node(E(sn.operands[1])).tag == Lam
                            && (self.db.node(E(self.db.node(E(sn.operands[1])).operands[1])).free_mask() & 1) == 0
                        {
                            NatMode::CaseOnly
                        } else {
                            NatMode::General
                        }
                    }
                } else {
                    NatMode::General
                };
                let mv = VmVal::nbe(m);
                let bv = VmVal::nbe(b);
                let sv = VmVal::nbe(s);
                let nv = VmVal::nbe(n);
                self.vm.vm_rt.alloc_elim_nat(mode, mv, bv, sv, nv)
            }
            Src::Node(tag @ (Fst | Snd), [p, ..]) => {
                let pv = VmVal::nbe(p);
                self.vm.vm_rt.alloc_thunk(VmThunk::ProjPair { p: pv, is_snd: tag == Snd })
            }
            _ => Err(VmErr::Bail),
        }
    }

    /// Lift an already-evaluated NbE `Val` into a `VmVal`.
    fn lift_nbe_val(&mut self, v: V, orig: T) -> VmResult<VmVal> {
        match self.vm.val(v) {
            Val::Lit(Num::Small(n)) => self.vm.vm_rt.make_nat_u64(n),
            Val::Lit(Num::Big(i)) => {
                let limbs = self.vm.words(Num::Big(i));
                self.vm.vm_rt.make_nat_limbs(&limbs)
            }
            Val::Atom(tag, l) => Ok(VmVal::atom(tag, l.0)),
            Val::Var(lvl) => Ok(VmVal::atom(Var, lvl)),
            Val::Word(w) => {
                let Some(&wt) = self.db.words.get(&w.family) else { return Err(VmErr::Bail) };
                let limbs = self.vm.words(w.bits);
                self.vm.vm_rt.make_word_limbs(w.family, wt, w.width, &limbs)
            }
            Val::Const(id, 0) => Ok(VmVal::nullary(id)),
            Val::Const(id, ls) => {
                let tag = if matches!(self.db.kinds.get(&id), Some(Kind::Ctor { .. })) {
                    TAG_CTOR
                } else {
                    TAG_PAP
                };
                self.vm.vm_rt.make_app_obj(tag, id, ls, &[])
            }
            Val::Plus(n, rest) => {
                let nv = match n {
                    Num::Small(k) => self.vm.vm_rt.make_nat_u64(k)?,
                    Num::Big(i) => {
                        let limbs = self.vm.words(Num::Big(i));
                        self.vm.vm_rt.make_nat_limbs(&limbs)?
                    }
                };
                let rv = VmVal::nbe(rest);
                self.vm.vm_rt.make_plus(nv, rv)
            }
            Val::Node(Pair, [ty, a, b, _]) => {
                let tyv = VmVal::nbe(ty);
                let av = VmVal::nbe(a);
                let bv = VmVal::nbe(b);
                self.vm.vm_rt.make_pair(tyv, av, bv)
            }
            Val::Node(tag, xs) => {
                let arity = tag.arity();
                let mut kids = [VmVal(0); 4];
                for i in 0..arity {
                    kids[i] = VmVal::nbe(xs[i]);
                }
                self.vm.vm_rt.make_node(tag, &kids[..arity])
            }
            Val::Bind { tag: Lam, body, env, .. } => {
                let unit_idx = if let Some(&idx) = self.vm.vm_rt.anon_lam_body_ids.get(&body) {
                    idx
                } else {
                    let unit = self.db.compile_open_cached(body, 2)?;
                    let idx = self.vm.vm_rt.push_anon_unit(unit)?;
                    self.vm.vm_rt.anon_lam_body_ids.insert(body, idx);
                    idx
                };
                let ls = self.vm.env_ls(env);
                let cap_len = usize::from(self.vm.vm_rt.units[unit_idx as usize].chunks[0].cap_count);
                let closure = VmVal::begin_closure(&mut self.vm.vm_rt.heap, unit_idx, 0, ls, 0, cap_len)?;
                for i in 0..cap_len {
                    let db_i = u32::from(self.vm.vm_rt.units[unit_idx as usize].chunks[0].cap_db[i]);
                    let t_i = self.vm.lookup(env, db_i)?;
                    self.vm.vm_rt.heap.push(VmVal::nbe(t_i).0);
                }
                Ok(closure)
            }
            Val::App { .. } => {
                let (head, args) = self.vm.spine(v);
                match self.vm.val(head) {
                    Val::Const(id, ls) => {
                        let mut vargs = Vec::with_capacity(args.len());
                        for a in args {
                            vargs.push(VmVal::nbe(a));
                        }
                        let tag = if matches!(self.db.kinds.get(&id), Some(Kind::Ctor { .. })) {
                            TAG_CTOR
                        } else {
                            TAG_PAP
                        };
                        self.vm.vm_rt.make_app_obj(tag, id, ls, &vargs)
                    }
                    Val::Var(lvl) => {
                        let mut acc = VmVal::atom(Var, lvl);
                        for a in args {
                            let av = VmVal::nbe(a);
                            acc = self.vm.vm_rt.make_node(App, &[acc, av])?;
                        }
                        Ok(acc)
                    }
                    _ => Ok(VmVal::nbe(orig)),
                }
            }
            _ => Ok(VmVal::nbe(orig)),
        }
    }

    fn resolve_unit_levels(&mut self, unit: u32, lvl_idx: u16, caller_ls: Ls) -> VmResult<Ls> {
        if lvl_idx == 0 { return Ok(0); }
        if let Some(&cached) = self.vm.vm_rt.ls_memo.get(&(caller_ls, unit, lvl_idx)) {
            return Ok(cached);
        }
        let args = self.vm.vm_rt.units[unit as usize].level_lists[lvl_idx as usize].to_vec();
        let ls = self.list_in(args, caller_ls)?;
        self.vm.vm_rt.ls_memo.insert((caller_ls, unit, lvl_idx), ls);
        Ok(ls)
    }

    /// Main iterative VM loop. Zero Rust recursion, zero per-op heap allocations.
    fn vm_eval_root(&mut self, root: VmVal, total_nat: bool, watermarks: (usize, usize)) -> VmResult<VmVal> {
        if total_nat {
            self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: root });
        }
        let mut active_frame: Option<VmFrame> = None;
        let mut cur_val: Option<VmVal> = None;
        let mut force_target: Option<VmVal> = Some(root);
        let (mut next_heap, mut next_thunk) = watermarks;

        loop {
            // Only here, with every live value in a root or the two
            // registers. Allow at least a quarter of an arena's worth of
            // new allocations between collections, even if most survived.
            let rt = &mut self.vm.vm_rt;
            if rt.heap.len() > next_heap || rt.thunks.len() > next_thunk {
                rt.collect(&mut cur_val, &mut force_target);
                next_heap = watermarks.0.max(rt.heap.len() + watermarks.0 / 3);
                next_thunk = watermarks.1.max(rt.thunks.len() + watermarks.1 / 3);
            }
            if self.vm.vm_rt.conts.len() > MAX_VM_CONTS {
                return Err(VmErr::Hard(Error::Depth));
            }

            // 1. Force a lazy value (`TAG_THUNK` or `TAG_NBE`) to WHNF.
            if let Some(target) = force_target.take() {
                match target.tag() {
                    TAG_THUNK => {
                        let idx = target.payload() as usize;
                        match self.vm.vm_rt.thunks[idx] {
                            VmThunk::Done(v) => { cur_val = Some(v); }
                            VmThunk::BlackHole => return Err(VmErr::Hard(Error::Depth)),
                            VmThunk::Ast { expr, ls } => {
                                self.f.tick()?;
                                if self.vm.vm_rt.ast_to_writeback.len() < MAX_CLOSED_WB {
                                    let en = self.db.node(expr);
                                    if matches!(en.tag, App | ElimNat | Fst | Snd)
                                        || (en.tag == Const
                                            && self.db.prefix.get(en.operands[0] as usize).is_some_and(|e| e.body.is_some()))
                                    {
                                        self.vm.vm_rt.ast_to_writeback.push((expr, ls, idx as u32));
                                    }
                                }
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                self.enter_ast(expr, self.vm.root(ls), &mut active_frame, &mut cur_val, &mut force_target)?;
                            }
                            VmThunk::OpenAst { expr, env } => {
                                self.f.tick()?;
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                self.enter_ast(expr, env, &mut active_frame, &mut cur_val, &mut force_target)?;
                            }
                            VmThunk::Chunk { unit, chunk, ls, cap_off, cap_len } => {
                                self.f.tick()?;
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                active_frame = Some(self.push_chunk_frame(unit, chunk, ls, cap_off, cap_len, &[])?);
                            }
                            VmThunk::LazyAst { unit, spec, ls, cap_off } => {
                                self.f.tick()?;
                                let expr = self.vm.vm_rt.units[unit as usize].lazy_specs[spec as usize].expr;
                                let open_unit = self.open_unit(expr)?;
                                let mut caps = std::mem::take(&mut self.vm.vm_rt.scratch_caps);
                                caps.clear();
                                {
                                    let rt = &self.vm.vm_rt;
                                    let sp = &rt.units[unit as usize].lazy_specs[spec as usize];
                                    let need_dbs = &rt.units[open_unit as usize].chunks[0].cap_db;
                                    for &need in need_dbs.iter() {
                                        let Ok(pos) = sp.cap_db.binary_search(&need) else {
                                            self.vm.vm_rt.scratch_caps = caps;
                                            return Err(VmErr::Bail);
                                        };
                                        caps.push(VmVal(rt.heap[cap_off as usize + pos]));
                                    }
                                }
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                let frame_res = self.push_chunk_frame_slice(open_unit, 0, ls, &caps, &[]);
                                self.vm.vm_rt.scratch_caps = caps;
                                active_frame = Some(frame_res?);
                            }
                            VmThunk::ElimNat { off, mode } => {
                                self.f.tick()?;
                                let h = off as usize;
                                let (m, b, s, pred) = (
                                    VmVal(self.vm.vm_rt.heap[h]),
                                    VmVal(self.vm.vm_rt.heap[h + 1]),
                                    VmVal(self.vm.vm_rt.heap[h + 2]),
                                    VmVal(self.vm.vm_rt.heap[h + 3]),
                                );
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                self.vm.vm_rt.push_switch_nat(mode, m, b, s, pred)?;
                                if matches!(mode, NatMode::SuccStep) {
                                    self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: pred });
                                }
                                force_target = Some(pred);
                            }
                            VmThunk::RecIh { rec_env, ctor, params, field_idx, member } => {
                                self.f.tick()?;
                                let fields_off = ctor.payload() as usize + 2 + usize::from(params);
                                let child = VmVal(self.vm.vm_rt.heap[fields_off + usize::from(field_idx)]);
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                let env_off = rec_env as usize;
                                let w0 = self.vm.vm_rt.heap[env_off];
                                let w1 = self.vm.vm_rt.heap[env_off + 1];
                                let first = (w0 >> 32) as u32;
                                let rec_id = first + u32::from(member);
                                let rec_ls = w1 as u32;
                                let prefix_len = (w1 >> 32) as usize;
                                let Some(&Kind::Rec { params, prefix, indices, .. }) = self.db.kinds.get(&rec_id) else {
                                    return Err(VmErr::Hard(Error::InvalidBlock));
                                };
                                if prefix != prefix_len {
                                    return Err(VmErr::Hard(Error::InvalidBlock));
                                }
                                let argc = prefix + indices + 1;
                                let args_off = self.vm.vm_rt.cont_args.len();
                                if args_off + 2 + argc > MAX_VM_CONTS * 4 {
                                    return Err(VmErr::Hard(Error::Depth));
                                }
                                self.vm.vm_rt.cont_args.push(u64::from(rec_id) | ((argc as u64) << 32));
                                self.vm.vm_rt.cont_args.push(u64::from(rec_ls));
                                for k in 0..prefix_len {
                                    let v = self.vm.vm_rt.heap[env_off + 2 + k];
                                    self.vm.vm_rt.cont_args.push(v);
                                }
                                for _ in 0..indices {
                                    self.vm.vm_rt.cont_args.push(u64::MAX);
                                }
                                self.vm.vm_rt.cont_args.push(child.0);
                                self.vm.vm_rt.conts.push(VmCont::SwitchRec {
                                    rec_env: Some(rec_env),
                                    params: params as u16,
                                    prefix: prefix as u16,
                                    indices: indices as u16,
                                    args_off: args_off as u32,
                                });
                                force_target = Some(child);
                            }
                            VmThunk::App { f, x } => {
                                self.f.tick()?;
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                self.vm.vm_rt.conts.push(VmCont::ApplyArg(x));
                                force_target = Some(f);
                            }
                            VmThunk::ProjPair { p, is_snd } => {
                                self.f.tick()?;
                                self.vm.vm_rt.enter_thunk(idx as u32);
                                self.vm.vm_rt.conts.push(VmCont::ProjPair(is_snd));
                                force_target = Some(p);
                            }
                        }
                    }
                    TAG_NBE => {
                        let nbe_t = T(target.payload() as u32);
                        if let Some(&vm_v) = self.vm.vm_rt.t_to_vm.get(&nbe_t)
                            && (self.vm.known(nbe_t).is_none()
                                || (vm_v.tag() == TAG_THUNK
                                    && matches!(self.vm.vm_rt.thunks[vm_v.payload() as usize], VmThunk::Done(_))))
                        {
                            force_target = Some(vm_v);
                        } else if let Some(&cached) = self.vm.vm_rt.nbe_lifted.get(&nbe_t) {
                            if cached == target {
                                cur_val = Some(target);
                            } else {
                                force_target = Some(cached);
                            }
                        } else {
                            self.f.tick()?;
                            let was_unknown = self.vm.known(nbe_t).is_none();
                            let lifted = self.lift_nbe_thunk(nbe_t)?;
                            if lifted == target {
                                if let Some(kv) = self.vm.known(nbe_t) && !matches!(self.vm.val(kv), Val::Var(_)) {
                                    self.vm.vm_rt.nbe_lifted.insert(nbe_t, target);
                                    cur_val = Some(target);
                                } else {
                                    return Err(VmErr::Bail);
                                }
                            } else {
                                self.vm.vm_rt.nbe_lifted.insert(nbe_t, lifted);
                                if was_unknown && lifted.tag() == TAG_THUNK {
                                    self.vm.vm_rt.nbe_to_writeback.push((nbe_t, lifted));
                                }
                                force_target = Some(lifted);
                            }
                        }
                    }
                    _ => { cur_val = Some(target); }
                }
                continue;
            }

            // 2. Deliver a WHNF value `v` to the top continuation (or finish if empty).
            if let Some(v) = cur_val.take() {
                match self.vm.vm_rt.conts.pop() {
                    None => return Ok(v),
                    Some(VmCont::Update(idx)) => {
                        let popped = self.vm.vm_rt.blackholes.pop();
                        debug_assert_eq!(popped.map(|(i, _)| i), Some(idx));
                        self.vm.vm_rt.thunks[idx as usize] = VmThunk::Done(v);
                        cur_val = Some(v);
                    }
                    Some(VmCont::MemoCall { start_rem }) => {
                        if let Some(key) = self.vm.vm_rt.call_memo_stack.pop() {
                            let spent = start_rem.saturating_sub(self.f.remaining());
                            let u = key.unit as usize;
                            if spent >= 16 || self.vm.vm_rt.vm_has_deferred_work(v) {
                                self.vm.vm_rt.unit_memo_state[u] = UNIT_MEMO_ACTIVE;
                                let mut canon = key;
                                for i in 0..usize::from(canon.argc) {
                                    canon.args[i] = self.vm.vm_rt.unwrap_done(VmVal(canon.args[i])).0;
                                }
                                self.vm.vm_rt.insert_call_memo(canon, v);
                            } else {
                                let st = self.vm.vm_rt.unit_memo_state[u];
                                if st > UNIT_MEMO_OFF && st < UNIT_MEMO_ACTIVE {
                                    let limit = if self.vm.vm_rt.units[u].chunks[0].memo == MEMO_LOOP {
                                        UNIT_MEMO_LOOP_LIMIT
                                    } else {
                                        UNIT_MEMO_CALL_LIMIT
                                    };
                                    self.vm.vm_rt.unit_memo_state[u] = if st >= limit { UNIT_MEMO_OFF } else { st + 1 };
                                }
                            }
                        }
                        cur_val = Some(v);
                    }
                    Some(VmCont::ReturnFrame(frame)) => {
                        self.vm.vm_rt.stack.push(v);
                        active_frame = Some(frame);
                    }
                    Some(VmCont::ApplyArg(arg)) => {
                        self.f.tick()?;
                        self.apply_one(v, arg, &mut active_frame, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::TotalNat { acc, orig }) => {
                        self.f.tick()?;
                        self.step_total_nat(acc, orig, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::ProjPair(is_snd)) => {
                        if v.tag() == TAG_PAIR {
                            let off = v.payload() as usize;
                            let field = VmVal(self.vm.vm_rt.heap[off + if is_snd { 2 } else { 1 }]);
                            force_target = Some(field);
                        } else {
                            let tag = if is_snd { Snd } else { Fst };
                            cur_val = Some(self.vm.vm_rt.make_node(tag, &[v])?);
                        }
                    }
                    Some(VmCont::StructProj { ctor, params, field, args_off }) => {
                        self.fire_struct_proj(ctor, params, field, args_off, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::SwitchRec { params, prefix, indices, args_off, rec_env }) => {
                        let off = args_off as usize;
                        let id = self.vm.vm_rt.cont_args[off] as u32;
                        let ls = self.vm.vm_rt.cont_args[off + 1] as u32;
                        self.fire_switch_rec(id, ls, params, prefix, indices, args_off, rec_env, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::SwitchNat { mode, off }) => {
                        let h = off as usize;
                        let (motive, base, step, orig_target) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                            VmVal(self.vm.vm_rt.cont_args[h + 3]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        self.fire_switch_nat(mode, motive, base, step, orig_target, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::AddStepConst(off)) => {
                        let h = off as usize;
                        let (motive, base, step, target) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                            VmVal(self.vm.vm_rt.cont_args[h + 3]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        self.fire_add_step_const(motive, base, step, target, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::AddStepTarget(off)) => {
                        let h = off as usize;
                        let (motive, base, step, addend, orig_target) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                            VmVal(self.vm.vm_rt.cont_args[h + 3]),
                            VmVal(self.vm.vm_rt.cont_args[h + 4]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        self.fire_add_step_target(motive, base, step, addend, orig_target, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::PairedSecond(off)) => {
                        let h = off as usize;
                        let (motive, base, step, orig_x, x, orig_y) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                            VmVal(self.vm.vm_rt.cont_args[h + 3]),
                            VmVal(self.vm.vm_rt.cont_args[h + 4]),
                            VmVal(self.vm.vm_rt.cont_args[h + 5]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        self.fire_paired_second(motive, base, step, orig_x, x, orig_y, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::ElimJ(off)) => {
                        let h = off as usize;
                        let (motive, base, orig_eq) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        if v.tag() == TAG_NODE && (self.vm.vm_rt.heap[v.payload() as usize] as u32) == Refl as u32 {
                            force_target = Some(base);
                        } else {
                            cur_val = Some(self.vm.vm_rt.make_node(J, &[motive, base, orig_eq])?);
                        }
                    }
                    Some(VmCont::ElimSquash(off)) => {
                        let h = off as usize;
                        let (motive, f, orig_sq) = (
                            VmVal(self.vm.vm_rt.cont_args[h]),
                            VmVal(self.vm.vm_rt.cont_args[h + 1]),
                            VmVal(self.vm.vm_rt.cont_args[h + 2]),
                        );
                        self.vm.vm_rt.cont_args.truncate(h);
                        if v.tag() == TAG_NODE && (self.vm.vm_rt.heap[v.payload() as usize] as u32) == MkSquash as u32 {
                            let x = VmVal(self.vm.vm_rt.heap[v.payload() as usize + 2]);
                            self.vm.vm_rt.conts.push(VmCont::ApplyArg(x));
                            force_target = Some(f);
                        } else {
                            cur_val = Some(self.vm.vm_rt.make_node(ElimSquash, &[motive, f, orig_sq])?);
                        }
                    }
                    Some(VmCont::UnsquashEmpty(orig_sq)) => {
                        if v.tag() == TAG_NODE && (self.vm.vm_rt.heap[v.payload() as usize] as u32) == MkSquash as u32 {
                            let x = VmVal(self.vm.vm_rt.heap[v.payload() as usize + 2]);
                            force_target = Some(x);
                        } else {
                            cur_val = Some(self.vm.vm_rt.make_node(UnsquashEmpty, &[orig_sq])?);
                        }
                    }
                    Some(VmCont::FastOp { id, op, args_off_step }) => {
                        self.f.tick()?;
                        let args_off = args_off_step & ((1 << 28) - 1);
                        let step = (args_off_step >> 28) as u8;
                        self.fire_fast_op(id, op, args_off, step, v, &mut active_frame, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::WholeWord(off)) => {
                        self.f.tick()?;
                        let h = off as usize;
                        let w0 = self.vm.vm_rt.cont_args[h];
                        let w1 = self.vm.vm_rt.cont_args[h + 1];
                        let family = w0 as u32;
                        let bits_off = (w0 >> 32) as u32;
                        let width = w1 as u32;
                        let reading_bit = (w1 >> 32) != 0;
                        let orig = VmVal(self.vm.vm_rt.cont_args[h + 2]);
                        let cur_cons = VmVal(self.vm.vm_rt.cont_args[h + 3]);
                        self.vm.vm_rt.cont_args.truncate(h);
                        self.step_whole_word(family, orig, cur_cons, bits_off, width, reading_bit, v, &mut cur_val, &mut force_target)?;
                    }
                    Some(VmCont::ZipGate { id, family, args_off, packed }) => {
                        self.f.tick()?;
                        let case_idx = (packed & 0xff) as u8;
                        let mask_cases = ((packed >> 8) & 0xff) as u8;
                        let out_bits = ((packed >> 16) & 0xff) as u8;
                        self.step_zip_gate(id, family, args_off, case_idx, mask_cases, out_bits, v, &mut active_frame, &mut cur_val, &mut force_target)?;
                    }
                }
                continue;
            }

            // 3. Tight inner loop executing straight-line bytecode in `active_frame`.
            let Some(mut frame) = active_frame.take() else {
                return Err(VmErr::Hard(Error::InvalidBlock));
            };
            loop {
                let op = self.vm.vm_rt.units[frame.unit as usize].code[frame.pc as usize];
                frame.pc += 1;
                match op {
                    VmOp::LoadSlot(s) => {
                        let rt = &mut self.vm.vm_rt;
                        let v = rt.slots[frame.slot_base as usize + usize::from(s)];
                        rt.stack.push(v);
                    }
                    VmOp::LoadForce(s) => {
                        let rt = &mut self.vm.vm_rt;
                        let slot_idx = frame.slot_base as usize + usize::from(s);
                        let raw = rt.slots[slot_idx];
                        let v = rt.unwrap_done(raw);
                        if v.0 != raw.0 {
                            rt.slots[slot_idx] = v;
                        }
                        if v.is_lazy() {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                            force_target = Some(v);
                            break;
                        }
                        rt.stack.push(v);
                    }
                    VmOp::StoreShared(s) => {
                        let rt = &mut self.vm.vm_rt;
                        let v = *rt.stack.last().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        rt.slots[frame.slot_base as usize + usize::from(s)] = v;
                    }
                    VmOp::PopSlot(s) => {
                        let rt = &mut self.vm.vm_rt;
                        let v = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        rt.slots[frame.slot_base as usize + usize::from(s)] = v;
                    }
                    VmOp::PushNat(n) => {
                        self.vm.vm_rt.stack.push(VmVal::nat_small(u64::from(n)));
                    }
                    VmOp::PushNatConst(idx) => {
                        let rt = &mut self.vm.vm_rt;
                        let v = match &rt.units[frame.unit as usize].nat_consts[idx as usize] {
                            NatConst::Small(n) => VmRuntime::alloc_nat_u64(&mut rt.heap, *n)?,
                            NatConst::Big(limbs) => {
                                self.f.charge(limbs.len() * 2)?;
                                VmRuntime::intern_nat_digits(&mut rt.heap, &mut rt.big_nat_intern, Digits::Slice(limbs))?
                            }
                        };
                        rt.stack.push(v);
                    }
                    VmOp::PushAtom(tag, l) => {
                        let l = if matches!(tag, Nat | Zero) { 0 } else { self.level_in(l, frame.ls)? };
                        self.vm.vm_rt.stack.push(VmVal::atom(tag, l));
                    }
                    VmOp::PushNullary(id) => {
                        self.vm.vm_rt.stack.push(VmVal::nullary(id));
                    }
                    VmOp::PushAst(expr) => {
                        let th = self.vm_ast_thunk(expr, frame.ls)?;
                        self.vm.vm_rt.stack.push(th);
                    }
                    VmOp::MakeThunk(sub) => {
                        let caps_off = self.copy_chunk_caps(&frame, sub)?;
                        let cap_len = self.vm.vm_rt.units[frame.unit as usize].chunks[sub as usize].cap_count;
                        let th = self.vm.vm_rt.alloc_thunk(VmThunk::Chunk {
                            unit: frame.unit,
                            chunk: sub,
                            ls: frame.ls,
                            cap_off: caps_off,
                            cap_len,
                        })?;
                        self.vm.vm_rt.stack.push(th);
                    }
                    VmOp::MakeLazyAst(spec) => {
                        let rt = &mut self.vm.vm_rt;
                        let cap_from = &rt.units[frame.unit as usize].lazy_specs[spec as usize].cap_from_parent;
                        let off = rt.heap.len();
                        if off + cap_from.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
                        let base = frame.slot_base as usize;
                        for &s in cap_from.iter() {
                            rt.heap.push(rt.slots[base + usize::from(s)].0);
                        }
                        let th = rt.alloc_thunk(VmThunk::LazyAst {
                            unit: frame.unit,
                            spec,
                            ls: frame.ls,
                            cap_off: off as u32,
                        })?;
                        rt.stack.push(th);
                    }
                    VmOp::MakeClosure(sub) => {
                        let rt = &mut self.vm.vm_rt;
                        let cap_from = &rt.units[frame.unit as usize].chunks[sub as usize].cap_from_parent;
                        let base = frame.slot_base as usize;
                        let closure = VmVal::begin_closure(&mut rt.heap, frame.unit, sub, frame.ls, 0, cap_from.len())?;
                        for &s in cap_from.iter() {
                            rt.heap.push(rt.slots[base + usize::from(s)].0);
                        }
                        rt.stack.push(closure);
                    }
                    VmOp::MakeBind(tag, sub) => {
                        let rt = &mut self.vm.vm_rt;
                        let dom = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let cap_from = &rt.units[frame.unit as usize].chunks[sub as usize].cap_from_parent;
                        let base = frame.slot_base as usize;
                        let off = rt.heap.len();
                        if off + 4 + cap_from.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
                        rt.heap.push(u64::from(tag as u32) | (u64::from(frame.unit) << 32));
                        rt.heap.push(u64::from(sub) | (u64::from(frame.ls) << 32));
                        rt.heap.push(dom.0);
                        rt.heap.push(cap_from.len() as u64);
                        for &s in cap_from.iter() {
                            rt.heap.push(rt.slots[base + usize::from(s)].0);
                        }
                        rt.stack.push(VmVal::new(TAG_BIND, off as u64));
                    }
                    VmOp::MakeCtor { id, lvl, argc } => {
                        let ls = self.resolve_unit_levels(frame.unit, lvl, frame.ls)?;
                        let rt = &mut self.vm.vm_rt;
                        let base = rt.stack.len() - usize::from(argc);
                        let off = rt.heap.len();
                        if off + 2 + usize::from(argc) > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
                        let v = if argc == 0 && ls == 0 {
                            VmVal::nullary(id)
                        } else {
                            rt.heap.push(u64::from(id) | (u64::from(argc) << 32));
                            rt.heap.push(u64::from(ls));
                            for i in base..rt.stack.len() {
                                rt.heap.push(rt.stack[i].0);
                            }
                            rt.stack.truncate(base);
                            VmVal::new(TAG_CTOR, off as u64)
                        };
                        rt.stack.push(v);
                    }
                    VmOp::MakePap { id, lvl, argc } => {
                        let ls = self.resolve_unit_levels(frame.unit, lvl, frame.ls)?;
                        let rt = &mut self.vm.vm_rt;
                        let base = rt.stack.len() - usize::from(argc);
                        let off = rt.heap.len();
                        if off + 2 + usize::from(argc) > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
                        rt.heap.push(u64::from(id) | (u64::from(argc) << 32));
                        rt.heap.push(u64::from(ls));
                        for i in base..rt.stack.len() {
                            rt.heap.push(rt.stack[i].0);
                        }
                        rt.stack.truncate(base);
                        rt.stack.push(VmVal::new(TAG_PAP, off as u64));
                    }
                    VmOp::MakePair => {
                        let rt = &mut self.vm.vm_rt;
                        let snd = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let fst = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let ty = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let p = rt.make_pair(ty, fst, snd)?;
                        rt.stack.push(p);
                    }
                    VmOp::MakeSucc => {
                        let rt = &mut self.vm.vm_rt;
                        let x = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let p = rt.make_plus(VmVal::nat_small(1), x)?;
                        rt.stack.push(p);
                    }
                    VmOp::MakeNode(tag, arity) => {
                        let rt = &mut self.vm.vm_rt;
                        let base = rt.stack.len() - usize::from(arity);
                        let mut kids = [VmVal(0); 4];
                        kids[..usize::from(arity)].copy_from_slice(&rt.stack[base..]);
                        rt.stack.truncate(base);
                        let v = rt.make_node(tag, &kids[..usize::from(arity)])?;
                        rt.stack.push(v);
                    }
                    VmOp::Force => {
                        let rt = &mut self.vm.vm_rt;
                        let raw = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let top = rt.unwrap_done(raw);
                        if top.is_lazy() {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                            force_target = Some(top);
                            break;
                        } else {
                            rt.stack.push(top);
                        }
                    }
                    VmOp::CallDef { id, lvl, argc, tail } => {
                        self.f.tick()?;
                        let ls = if lvl == 0 { 0 } else { self.resolve_unit_levels(frame.unit, lvl, frame.ls)? };
                        if self.count.is_none()
                            && let Some(&u_idx) = self.vm.vm_rt.def_to_unit.get(id as usize)
                            && u_idx < DEF_FAST
                            && let Some(entry) = self.db.prefix.get(id as usize)
                            && (if ls == 0 { entry.params == 0 } else { self.vm.levels(ls).len() == usize::from(entry.params) })
                        {
                            let rt = &mut self.vm.vm_rt;
                            let ch = &rt.units[u_idx as usize].chunks[0];
                            if rt.unit_memo_state[u_idx as usize] == UNIT_MEMO_OFF
                                && ch.cap_count == 0
                                && usize::from(argc) == usize::from(ch.arity)
                            {
                                let code_start = ch.code_start;
                                let shared_count = usize::from(ch.shared_count);
                                let total_slots = usize::from(argc) + shared_count;
                                let base = rt.stack.len() - usize::from(argc);
                                let slot_base = if tail {
                                    frame.slot_base as usize
                                } else {
                                    if rt.conts.len() >= MAX_VM_CONTS {
                                        return Err(VmErr::Hard(Error::Depth));
                                    }
                                    rt.slots.len()
                                };
                                if slot_base + total_slots > MAX_VM_FRAMES * 4 {
                                    return Err(VmErr::Hard(Error::Depth));
                                }
                                if tail {
                                    rt.slots.truncate(slot_base);
                                } else {
                                    rt.conts.push(VmCont::ReturnFrame(frame));
                                }
                                rt.slots.extend_from_slice(&rt.stack[base..]);
                                rt.stack.truncate(base);
                                for _ in 0..shared_count {
                                    rt.slots.push(VmVal(0));
                                }
                                frame = VmFrame { unit: u_idx, pc: code_start, ls, slot_base: slot_base as u32 };
                                continue;
                            }
                        }
                        let base = self.vm.vm_rt.stack.len() - usize::from(argc);
                        let mut args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                        args.clear();
                        args.extend_from_slice(&self.vm.vm_rt.stack[base..]);
                        self.vm.vm_rt.stack.truncate(base);
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        let res = self.call_def(id, ls, &args, &mut active_frame, &mut cur_val, &mut force_target);
                        self.vm.vm_rt.scratch_args = args;
                        res?;
                        break;
                    }
                    VmOp::FastCall { site, tail } => {
                        self.f.tick()?;
                        let fs = self.vm.vm_rt.units[frame.unit as usize].fast_sites[site as usize];
                        let need = fs.op.arity();
                        if self.count.is_none() && usize::from(fs.argc) == need {
                            let rt = &mut self.vm.vm_rt;
                            let base = rt.stack.len() - need;
                            match fs.op {
                                Op::Mul => {
                                    let a0 = rt.unwrap_done(rt.stack[base]);
                                    let a1 = rt.unwrap_done(rt.stack[base + 1]);
                                    if let (Some(x), Some(y)) = (rt.nat_as_u64(a0), rt.nat_as_u64(a1)) && x != 0 {
                                        let p = u128::from(x) * u128::from(y);
                                        if p > u128::from(u64::MAX) { self.f.tick()?; }
                                        let res = rt.make_nat_u128(p)?;
                                        rt.stack.truncate(base);
                                        rt.stack.push(res);
                                        continue;
                                    }
                                }
                                Op::Pow => {
                                    let a1 = rt.unwrap_done(rt.stack[base + 1]);
                                    if let Some(exp) = rt.nat_as_u64(a1) && exp != 0 {
                                        let a0 = rt.unwrap_done(rt.stack[base]);
                                        if let Some((av, None)) = rt.split_nat(a0) {
                                            let res = self.vm_nat_pow(av, VmVal::nat_small(exp))?;
                                            let rt = &mut self.vm.vm_rt;
                                            rt.stack.truncate(base);
                                            rt.stack.push(res);
                                            continue;
                                        }
                                    }
                                }
                                Op::DivMod => {
                                    let a0 = rt.unwrap_done(rt.stack[base]);
                                    let a1 = rt.unwrap_done(rt.stack[base + 1]);
                                    if let (Some(x), Some(y)) = (rt.nat_as_u64(a0), rt.nat_as_u64(a1))
                                        && y != 0
                                        && self.try_inline_divmod(fs.id, base, x, y)?
                                    {
                                        continue;
                                    }
                                }
                                Op::Word(family, word_op) => {
                                    if let Some(wt) = fs.wt {
                                        match word_op {
                                            WordOp::OfNat => {
                                                let a0 = rt.unwrap_done(rt.stack[base]);
                                                if let Some(w) = rt.nat_as_u64(a0).and_then(|n| u32::try_from(n).ok()).filter(|&n| n <= MAX_WIDTH) {
                                                    if w == 0 {
                                                        let res = rt.make_word_u64(family, wt, 0, 0)?;
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(res);
                                                        continue;
                                                    }
                                                    let a1 = rt.unwrap_done(rt.stack[base + 1]);
                                                    if let Some((n, None)) = rt.split_nat(a1) {
                                                        self.f.charge(w as usize / 16)?;
                                                        let res = rt.word_from_nat(family, wt, w, n)?;
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(res);
                                                        continue;
                                                    }
                                                }
                                            }
                                            WordOp::ToNat => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, _)) = rt.word_meta(wa) && f == family {
                                                    let res = rt.make_nat_digits(rt.word_digits(wa))?;
                                                    rt.stack.truncate(base);
                                                    rt.stack.push(res);
                                                    continue;
                                                }
                                            }
                                            WordOp::Get => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, w)) = rt.word_meta(wa) && f == family {
                                                    if w == 0 {
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(VmVal::nullary(wt.bit + 1));
                                                        continue;
                                                    }
                                                    let a2 = rt.unwrap_done(rt.stack[base + 2]);
                                                    if let Some((idx_v, None)) = rt.split_nat(a2) {
                                                        let b = rt.nat_as_u64(idx_v).is_some_and(|idx| idx < u64::from(w) && rt.word_bit(wa, idx as u32));
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(VmVal::nullary(wt.bit + 1 + u32::from(b)));
                                                        continue;
                                                    }
                                                }
                                            }
                                            WordOp::Map(table) => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, n)) = rt.word_meta(wa) && f == family {
                                                    if n >= 16 { self.f.charge(n as usize / 16)?; }
                                                    let res = rt.map_word(family, wt, n, wa, table)?;
                                                    rt.stack.truncate(base);
                                                    rt.stack.push(res);
                                                    continue;
                                                }
                                            }
                                            WordOp::Up(fill) => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, n)) = rt.word_meta(wa) && f == family {
                                                    if n >= 16 { self.f.charge(n as usize / 16)?; }
                                                    let res = rt.up_word(family, wt, n, wa, fill)?;
                                                    rt.stack.truncate(base);
                                                    rt.stack.push(res);
                                                    continue;
                                                }
                                            }
                                            WordOp::Down(top) => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, n)) = rt.word_meta(wa) && f == family {
                                                    if n >= 16 { self.f.charge(n as usize / 16)?; }
                                                    let res = rt.down_word(family, wt, n, wa, top)?;
                                                    rt.stack.truncate(base);
                                                    rt.stack.push(res);
                                                    continue;
                                                }
                                            }
                                            WordOp::Scan { out, next } => {
                                                let wa = rt.unwrap_done(rt.stack[base + 1]);
                                                if let Some((f, n)) = rt.word_meta(wa) && f == family {
                                                    if n == 0 {
                                                        let res = rt.make_word_u64(family, wt, 0, 0)?;
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(res);
                                                        continue;
                                                    }
                                                    let wb = rt.unwrap_done(rt.stack[base + 2]);
                                                    let wc = rt.unwrap_done(rt.stack[base + 3]);
                                                    if rt.word_meta(wb).is_some_and(|(fb, _)| fb == family)
                                                        && wc.tag() == TAG_NULLARY
                                                        && (wc.payload() as u32 == wt.bit + 1 || wc.payload() as u32 == wt.bit + 2)
                                                    {
                                                        if n >= 16 { self.f.charge(n as usize / 16)?; }
                                                        let carry_in = wc.payload() as u32 == wt.bit + 2;
                                                        let res = rt.scan_word(family, wt, n, wa, wb, carry_in, out, next)?;
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(res);
                                                        continue;
                                                    }
                                                }
                                            }
                                            WordOp::Zip => {
                                                let wa = rt.unwrap_done(rt.stack[base + 2]);
                                                if let Some((f, n)) = rt.word_meta(wa) && f == family {
                                                    if n == 0 {
                                                        let res = rt.make_word_u64(family, wt, 0, 0)?;
                                                        rt.stack.truncate(base);
                                                        rt.stack.push(res);
                                                        continue;
                                                    }
                                                    let wb = rt.unwrap_done(rt.stack[base + 3]);
                                                    if rt.word_meta(wb) == Some((family, n))
                                                        && let Some(gkey) = rt.gate_key(self.db, family, rt.stack[base + 1])
                                                        && let Some(&(known_mask, out_bits)) = rt.gate_memo.get(&gkey)
                                                    {
                                                        let mc = if known_mask == 15 { 15 } else { rt.zip_cases(wa, wb, n) };
                                                        if (known_mask & mc) == mc {
                                                            self.f.charge(2 * (n as usize / 64))?;
                                                            let res = rt.zip_word(family, wt, n, wa, wb, out_bits)?;
                                                            rt.stack.truncate(base);
                                                            rt.stack.push(res);
                                                            continue;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        self.count_opened(fs.id);
                        let base = self.vm.vm_rt.stack.len() - usize::from(fs.argc);
                        let mut args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                        args.clear();
                        args.extend_from_slice(&self.vm.vm_rt.stack[base..]);
                        self.vm.vm_rt.stack.truncate(base);
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        for &a in args[need..].iter().rev() {
                            self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                        }
                        let res = self.start_fast_op(fs.id, fs.op, &args[..need], &mut active_frame, &mut cur_val, &mut force_target);
                        self.vm.vm_rt.scratch_args = args;
                        res?;
                        break;
                    }
                    VmOp::CallChunk { chunk, argc, tail } => {
                        self.f.tick()?;
                        let base = self.vm.vm_rt.stack.len() - usize::from(argc);
                        let mut args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                        args.clear();
                        args.extend_from_slice(&self.vm.vm_rt.stack[base..]);
                        self.vm.vm_rt.stack.truncate(base);
                        let mut caps = std::mem::take(&mut self.vm.vm_rt.scratch_caps);
                        self.fill_chunk_caps(&frame, chunk, &mut caps);
                        let (unit, ls) = (frame.unit, frame.ls);
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        let nf = self.push_chunk_frame_slice(unit, chunk, ls, &caps, &args);
                        self.vm.vm_rt.scratch_caps = caps;
                        self.vm.vm_rt.scratch_args = args;
                        frame = nf?;
                    }
                    VmOp::Apply { argc, tail } => {
                        self.f.charge(usize::from(argc).max(1))?;
                        let rt = &mut self.vm.vm_rt;
                        let base = rt.stack.len() - usize::from(argc);
                        let f = rt.unwrap_done(rt.stack[base - 1]);
                        if f.tag() == TAG_CLOSURE {
                            let (unit, chunk, ls, applied, env) = f.closure(&rt.heap);
                            let ch = &rt.units[unit as usize].chunks[chunk as usize];
                            let arity = ch.arity;
                            if applied < arity && argc >= arity - applied {
                                let take = usize::from(arity - applied);
                                let extra = usize::from(argc) - take;
                                if rt.conts.len() + extra + usize::from(!tail) > MAX_VM_CONTS {
                                    return Err(VmErr::Hard(Error::Depth));
                                }
                                let code_start = ch.code_start;
                                let shared_count = usize::from(ch.shared_count);
                                let total_slots = env.len() + take + shared_count;
                                let new_slot_base = if tail {
                                    frame.slot_base as usize
                                } else {
                                    rt.slots.len()
                                };
                                if new_slot_base + total_slots > MAX_VM_FRAMES * 4 {
                                    return Err(VmErr::Hard(Error::Depth));
                                }
                                if !tail {
                                    rt.conts.push(VmCont::ReturnFrame(frame));
                                }
                                for i in (base + take..rt.stack.len()).rev() {
                                    rt.conts.push(VmCont::ApplyArg(rt.stack[i]));
                                }
                                if tail {
                                    rt.slots.truncate(new_slot_base);
                                }
                                rt.slots.extend(rt.heap[env].iter().copied().map(VmVal));
                                rt.slots.extend_from_slice(&rt.stack[base..base + take]);
                                rt.stack.truncate(base - 1);
                                for _ in 0..shared_count {
                                    rt.slots.push(VmVal(0));
                                }
                                frame = VmFrame { unit, pc: code_start, ls, slot_base: new_slot_base as u32 };
                                continue;
                            }
                        }
                        let cont_need = rt.conts.len() + usize::from(argc) + usize::from(!tail);
                        if cont_need > MAX_VM_CONTS { return Err(VmErr::Hard(Error::Depth)); }
                        if tail {
                            rt.slots.truncate(frame.slot_base as usize);
                        } else {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        for i in (base..rt.stack.len()).rev() {
                            let a = rt.stack[i];
                            rt.conts.push(VmCont::ApplyArg(a));
                        }
                        rt.stack.truncate(base - 1);
                        force_target = Some(f);
                        break;
                    }
                    VmOp::Fst { tail } | VmOp::Snd { tail } => {
                        self.f.tick()?;
                        let is_snd = matches!(op, VmOp::Snd { .. });
                        let rt = &mut self.vm.vm_rt;
                        let raw_p = rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let p = rt.unwrap_done(raw_p);
                        if p.tag() == TAG_PAIR {
                            let field = rt.unwrap_done(VmVal(rt.heap[p.payload() as usize + if is_snd { 2 } else { 1 }]));
                            if !field.is_lazy() {
                                rt.stack.push(field);
                                continue;
                            }
                            if tail {
                                rt.slots.truncate(frame.slot_base as usize);
                            } else {
                                rt.conts.push(VmCont::ReturnFrame(frame));
                            }
                            force_target = Some(field);
                            break;
                        }
                        if !p.is_lazy() {
                            let node = rt.make_node(if is_snd { Snd } else { Fst }, &[p])?;
                            rt.stack.push(node);
                            continue;
                        }
                        if tail {
                            rt.slots.truncate(frame.slot_base as usize);
                        } else {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        rt.conts.push(VmCont::ProjPair(is_snd));
                        force_target = Some(p);
                        break;
                    }
                    VmOp::StructProj { site, tail } => {
                        let ps = self.vm.vm_rt.units[frame.unit as usize].proj_sites[site as usize];
                        let extra_argc = usize::from(ps.extra_argc);
                        self.f.charge(1 + extra_argc)?;
                        let rt = &mut self.vm.vm_rt;
                        let extra_base = rt.stack.len() - extra_argc;
                        let target = rt.unwrap_done(rt.stack[extra_base - 1]);
                        if target.tag() == TAG_CTOR {
                            let off = target.payload() as usize;
                            let w0 = rt.heap[off];
                            if w0 as u32 == ps.ctor {
                                let idx = usize::from(ps.params) + usize::from(ps.field);
                                if idx >= (w0 >> 32) as usize {
                                    return Err(VmErr::Hard(Error::InvalidBlock));
                                }
                                let val = rt.unwrap_done(VmVal(rt.heap[off + 2 + idx]));
                                if extra_argc == 0 && !val.is_lazy() {
                                    rt.stack[extra_base - 1] = val;
                                    continue;
                                }
                                if rt.conts.len() + extra_argc + usize::from(!tail) > MAX_VM_CONTS {
                                    return Err(VmErr::Hard(Error::Depth));
                                }
                                if tail {
                                    rt.slots.truncate(frame.slot_base as usize);
                                } else {
                                    rt.conts.push(VmCont::ReturnFrame(frame));
                                }
                                for i in (extra_base..rt.stack.len()).rev() {
                                    rt.conts.push(VmCont::ApplyArg(rt.stack[i]));
                                }
                                rt.stack.truncate(extra_base - 1);
                                force_target = Some(val);
                                break;
                            }
                        }
                        if target.is_lazy() {
                            return Err(VmErr::Bail);
                        }
                        let pap = self.build_stuck_proj(&frame, ps, target, extra_base)?;
                        self.vm.vm_rt.stack.push(pap);
                        continue;
                    }
                    VmOp::BranchRec { site, tail } => {
                        self.f.tick()?;
                        let extra_argc = usize::from(self.vm.vm_rt.units[frame.unit as usize].branch_sites[site as usize].extra_argc);
                        let extra_base = self.vm.vm_rt.stack.len() - extra_argc;
                        let mut target = self.vm.vm_rt.unwrap_done(self.vm.vm_rt.stack[extra_base - 1]);
                        // Packed words are recursive constructors too.
                        if matches!(target.tag(), TAG_WORD_INLINE | TAG_WORD64 | TAG_WORD_BIG) {
                            target = self.open_vm_word(target)?;
                        }
                        let (made, values_off, values_len) = match target.tag() {
                            TAG_NULLARY => (target.payload() as u32, 0usize, 0usize),
                            TAG_CTOR => {
                                let off = target.payload() as usize;
                                let w0 = self.vm.vm_rt.heap[off];
                                (w0 as u32, off + 2, (w0 >> 32) as usize)
                            }
                            _ => (u32::MAX, 0, 0),
                        };
                        let (p, arm_info, stuck_chunk) = {
                            let s = &self.vm.vm_rt.units[frame.unit as usize].branch_sites[site as usize];
                            let p = usize::from(s.params);
                            let matched = s.arms.iter().find(|a| a.ctor_id == made && values_len == p + usize::from(a.field_count));
                            let arm_info = matched.map(|arm| (
                                usize::from(s.prefix) + usize::from(s.indices) + 1 + values_len + extra_argc,
                                arm.chunk,
                                usize::from(arm.field_count),
                                usize::from(arm.absorbed),
                            ));
                            (p, arm_info, s.stuck_chunk)
                        };
                        if let Some((charge_n, arm_chunk, field_count, absorbed)) = arm_info {
                            self.f.charge(charge_n)?;
                            let rt = &mut self.vm.vm_rt;
                            let need_conts = extra_argc + (field_count - absorbed) + usize::from(!tail);
                            if rt.conts.len() + need_conts > MAX_VM_CONTS {
                                return Err(VmErr::Hard(Error::Depth));
                            }
                            let ch = &rt.units[frame.unit as usize].chunks[arm_chunk as usize];
                            let cap_count = ch.cap_from_parent.len();
                            let shared_count = usize::from(ch.shared_count);
                            let total_slots = cap_count + absorbed + shared_count;
                            let code_start = ch.code_start;
                            let old_base = frame.slot_base as usize;
                            let new_slot_base = if tail { old_base } else { rt.slots.len() };
                            if new_slot_base + total_slots > MAX_VM_FRAMES * 4 {
                                return Err(VmErr::Hard(Error::Depth));
                            }
                            if !tail {
                                rt.conts.push(VmCont::ReturnFrame(frame));
                            }
                            for i in (extra_base..rt.stack.len()).rev() {
                                rt.conts.push(VmCont::ApplyArg(rt.stack[i]));
                            }
                            rt.stack.truncate(extra_base - 1);
                            for fi in (absorbed..field_count).rev() {
                                rt.conts.push(VmCont::ApplyArg(VmVal(rt.heap[values_off + p + fi])));
                            }
                            if tail {
                                rt.scratch_caps.clear();
                                for &cs in ch.cap_from_parent.iter() {
                                    rt.scratch_caps.push(rt.slots[old_base + usize::from(cs)]);
                                }
                                rt.slots.truncate(old_base);
                                rt.slots.extend_from_slice(&rt.scratch_caps);
                            } else {
                                for &cs in ch.cap_from_parent.iter() {
                                    let v = rt.slots[old_base + usize::from(cs)];
                                    rt.slots.push(v);
                                }
                            }
                            for fi in 0..absorbed {
                                rt.slots.push(VmVal(rt.heap[values_off + p + fi]));
                            }
                            for _ in 0..shared_count {
                                rt.slots.push(VmVal(0));
                            }
                            frame = VmFrame { unit: frame.unit, pc: code_start, ls: frame.ls, slot_base: new_slot_base as u32 };
                            continue;
                        }
                        // Cold stuck path: enter `stuck_chunk` passing `target` as slot `cap_count`.
                        if extra_argc > 0 {
                            self.f.charge(extra_argc)?;
                        }
                        let rt = &mut self.vm.vm_rt;
                        let need_conts = extra_argc + usize::from(!tail);
                        if rt.conts.len() + need_conts > MAX_VM_CONTS {
                            return Err(VmErr::Hard(Error::Depth));
                        }
                        let ch = &rt.units[frame.unit as usize].chunks[stuck_chunk as usize];
                        let cap_count = ch.cap_from_parent.len();
                        let shared_count = usize::from(ch.shared_count);
                        let total_slots = cap_count + 1 + shared_count;
                        let code_start = ch.code_start;
                        let old_base = frame.slot_base as usize;
                        let new_slot_base = if tail { old_base } else { rt.slots.len() };
                        if new_slot_base + total_slots > MAX_VM_FRAMES * 4 {
                            return Err(VmErr::Hard(Error::Depth));
                        }
                        if !tail {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        for i in (extra_base..rt.stack.len()).rev() {
                            rt.conts.push(VmCont::ApplyArg(rt.stack[i]));
                        }
                        rt.stack.truncate(extra_base - 1);
                        if tail {
                            rt.scratch_caps.clear();
                            for &cs in ch.cap_from_parent.iter() {
                                rt.scratch_caps.push(rt.slots[old_base + usize::from(cs)]);
                            }
                            rt.slots.truncate(old_base);
                            rt.slots.extend_from_slice(&rt.scratch_caps);
                        } else {
                            for &cs in ch.cap_from_parent.iter() {
                                let v = rt.slots[old_base + usize::from(cs)];
                                rt.slots.push(v);
                            }
                        }
                        rt.slots.push(target);
                        for _ in 0..shared_count {
                            rt.slots.push(VmVal(0));
                        }
                        frame = VmFrame { unit: frame.unit, pc: code_start, ls: frame.ls, slot_base: new_slot_base as u32 };
                        continue;
                    }
                    VmOp::SwitchRec { site, tail } => {
                        let SwitchRecSite { id, lvl, params, prefix, indices, argc } =
                            self.vm.vm_rt.units[frame.unit as usize].switch_sites[site as usize];
                        let extra = usize::from(argc).saturating_sub(usize::from(prefix) + usize::from(indices) + 1);
                        self.f.charge(1 + extra)?;
                        let ls = if lvl == 0 { 0 } else { self.resolve_unit_levels(frame.unit, lvl, frame.ls)? };
                        let rt = &mut self.vm.vm_rt;
                        let base = rt.stack.len() - usize::from(argc);
                        let target_pos = usize::from(prefix) + usize::from(indices);
                        let target = rt.unwrap_done(rt.stack[base + target_pos]);
                        let saved_argc = target_pos + 1;
                        let args_off = rt.cont_args.len();
                        if args_off + 2 + saved_argc > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
                        rt.cont_args.push(u64::from(id) | ((saved_argc as u64) << 32));
                        rt.cont_args.push(u64::from(ls));
                        for i in base..base + saved_argc {
                            rt.cont_args.push(rt.stack[i].0);
                        }
                        if tail {
                            rt.slots.truncate(frame.slot_base as usize);
                        } else {
                            rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        for i in (base + saved_argc..rt.stack.len()).rev() {
                            rt.conts.push(VmCont::ApplyArg(rt.stack[i]));
                        }
                        rt.stack.truncate(base);
                        if !target.is_lazy() {
                            self.fire_switch_rec(id, ls, params, prefix, indices, args_off as u32, None, target, &mut cur_val, &mut force_target)?;
                        } else {
                            rt.conts.push(VmCont::SwitchRec {
                                rec_env: None,
                                params, prefix, indices, args_off: args_off as u32,
                            });
                            force_target = Some(target);
                        }
                        break;
                    }
                    VmOp::SwitchNat { mode, argc, tail } => {
                        self.f.charge(1 + usize::from(argc))?;
                        let base = self.vm.vm_rt.stack.len() - usize::from(argc);
                        let mut extra = std::mem::take(&mut self.vm.vm_rt.scratch_extra);
                        extra.clear();
                        extra.extend_from_slice(&self.vm.vm_rt.stack[base..]);
                        self.vm.vm_rt.stack.truncate(base);
                        let raw_target = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let target = self.vm.vm_rt.unwrap_done(raw_target);
                        let step = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let base_v = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let motive = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let mut caps = std::mem::take(&mut self.vm.vm_rt.scratch_caps);
                        let add_sub = if let NatMode::AddStep(sub) = mode {
                            self.fill_chunk_caps(&frame, sub, &mut caps);
                            Some((frame.unit, sub, frame.ls))
                        } else {
                            None
                        };
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        if argc == 1 && mode == NatMode::General && target.tag() == TAG_NAT_SMALL
                            && let Some(v) = self.tail_nat(target.payload(), base_v, step, extra[0], (next_heap, next_thunk))?
                        {
                            self.vm.vm_rt.scratch_extra = extra;
                            self.vm.vm_rt.scratch_caps = caps;
                            force_target = Some(v);
                            break;
                        }
                        for &a in extra.iter().rev() {
                            self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                        }
                        self.vm.vm_rt.scratch_extra = extra;
                        if let Some((u, sub, ls)) = add_sub {
                            self.vm.vm_rt.push_add_step_const(motive, base_v, step, target)?;
                            self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: VmVal::nat_small(0) });
                            let nf = self.push_chunk_frame_slice(u, sub, ls, &caps, &[]);
                            self.vm.vm_rt.scratch_caps = caps;
                            frame = nf?;
                        } else {
                            self.vm.vm_rt.scratch_caps = caps;
                            let need_total = matches!(mode, NatMode::SuccStep) && (target.is_lazy() || target.tag() == TAG_PLUS);
                            if !target.is_lazy() && !need_total {
                                self.fire_switch_nat(mode, motive, base_v, step, target, target, &mut cur_val, &mut force_target)?;
                            } else {
                                self.vm.vm_rt.push_switch_nat(mode, motive, base_v, step, target)?;
                                if need_total {
                                    self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: target });
                                }
                                force_target = Some(target);
                            }
                            break;
                        }
                    }
                    VmOp::ElimJ { tail } => {
                        self.f.tick()?;
                        let eq = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let base = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let motive = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        self.vm.vm_rt.push_elim_j(motive, base, eq)?;
                        force_target = Some(eq);
                        break;
                    }
                    VmOp::ElimSquash { tail } => {
                        self.f.tick()?;
                        let sq = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let f = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let motive = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        self.vm.vm_rt.push_elim_squash(motive, f, sq)?;
                        force_target = Some(sq);
                        break;
                    }
                    VmOp::UnsquashEmpty { tail } => {
                        self.f.tick()?;
                        let sq = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        if tail {
                            self.pop_frame_slots(frame);
                        } else {
                            self.vm.vm_rt.conts.push(VmCont::ReturnFrame(frame));
                        }
                        self.vm.vm_rt.conts.push(VmCont::UnsquashEmpty(sq));
                        force_target = Some(sq);
                        break;
                    }
                    VmOp::Bail => return Err(VmErr::Bail),
                    VmOp::Return => {
                        let ret = self.vm.vm_rt.stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        self.pop_frame_slots(frame);
                        cur_val = Some(ret);
                        break;
                    }
                }
            }
        }
    }

    #[inline]
    fn try_inline_divmod(&mut self, id: u32, base: usize, x: u64, y: u64) -> VmResult<bool> {
        if !self.vm.vm_rt.divmod_pack.contains_key(&id) {
            let Parts::Pair(pack, _) = self.parts(id, Op::DivMod)? else {
                return Err(VmErr::Hard(Error::InvalidBlock));
            };
            let (head, args) = self.vm.spine(pack);
            let entry = match self.vm.val(head) {
                Val::Const(ctor_id, ls) if matches!(self.db.kinds.get(&ctor_id), Some(Kind::Ctor { .. })) => {
                    let prefix: Box<[VmVal]> = args.into_iter().map(VmVal::nbe).collect();
                    Some(DivModPack { ctor_id, ls, prefix })
                }
                _ => None,
            };
            self.vm.vm_rt.divmod_pack.insert(id, entry);
        }
        let rt = &mut self.vm.vm_rt;
        let Some(Some(pack)) = rt.divmod_pack.get(&id) else {
            return Ok(false);
        };
        let (ctor_id, ls, pref_len) = (pack.ctor_id, pack.ls, pack.prefix.len());
        self.f.tick()?;
        let q = rt.make_nat_u64(x / y)?;
        let r = rt.make_nat_u64(x % y)?;
        let argc = pref_len + 2;
        let off = rt.heap.len();
        if off + 2 + argc > MAX_VM_HEAP {
            return Err(VmErr::Hard(Error::Overflow));
        }
        rt.heap.push(u64::from(ctor_id) | ((argc as u64) << 32));
        rt.heap.push(u64::from(ls));
        if pref_len > 0 {
            let Some(Some(pack)) = rt.divmod_pack.get(&id) else { unreachable!() };
            for &p in &pack.prefix {
                rt.heap.push(p.0);
            }
        }
        rt.heap.push(q.0);
        rt.heap.push(r.0);
        rt.stack.truncate(base);
        rt.stack.push(VmVal::new(TAG_CTOR, off as u64));
        Ok(true)
    }

    #[cold]
    fn build_stuck_proj(
        &mut self,
        frame: &VmFrame,
        ps: ProjSite,
        target: VmVal,
        extra_base: usize,
    ) -> VmResult<VmVal> {
        let ls = if ps.lvl == 0 { 0 } else { self.resolve_unit_levels(frame.unit, ps.lvl, frame.ls)? };
        let mut pap_args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
        pap_args.clear();
        let res = (|| -> VmResult<VmVal> {
            for i in 0..usize::from(ps.params) {
                let spec = self.vm.vm_rt.units[frame.unit as usize].proj_stuck_args[ps.stuck_args as usize + i];
                let v = match spec {
                    StuckProjArg::Slot(s) => self.vm.vm_rt.slots[frame.slot_base as usize + usize::from(s)],
                    StuckProjArg::Closed(e) => self.closed_stuck_arg(e, frame.ls)?,
                    StuckProjArg::Lazy(sp) => {
                        let rt = &mut self.vm.vm_rt;
                        let cap_from = &rt.units[frame.unit as usize].lazy_specs[sp as usize].cap_from_parent;
                        let off = rt.heap.len();
                        if off + cap_from.len() > MAX_VM_HEAP {
                            return Err(VmErr::Hard(Error::Overflow));
                        }
                        let base = frame.slot_base as usize;
                        for &s in cap_from.iter() {
                            rt.heap.push(rt.slots[base + usize::from(s)].0);
                        }
                        rt.alloc_thunk(VmThunk::LazyAst {
                            unit: frame.unit,
                            spec: sp,
                            ls: frame.ls,
                            cap_off: off as u32,
                        })?
                    }
                };
                pap_args.push(v);
            }
            pap_args.push(target);
            let rt = &mut self.vm.vm_rt;
            pap_args.extend_from_slice(&rt.stack[extra_base..]);
            rt.stack.truncate(extra_base - 1);
            rt.make_app_obj(TAG_PAP, ps.id, ls, &pap_args)
        })();
        self.vm.vm_rt.scratch_args = pap_args;
        res
    }

    fn closed_stuck_arg(&mut self, e: E, ls: Ls) -> VmResult<VmVal> {
        let n = self.db.node(e);
        match n.tag {
            Zero => Ok(VmVal::atom(Zero, 0)),
            Nat => Ok(VmVal::atom(Nat, 0)),
            NatLit => self.vm.vm_rt.make_nat_u64(wide(n.operands[0], n.operands[1])),
            NatBig => {
                let limbs = self.db.words(n);
                self.f.charge(limbs.len() * 2)?;
                self.vm.vm_rt.make_nat_limbs(&limbs)
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                let l = self.level_in(n.operands[0], ls)?;
                Ok(VmVal::atom(n.tag, l))
            }
            Const if self.db.arguments(n).is_empty()
                && self.db.prefix.get(n.operands[0] as usize).is_some_and(|en| en.body.is_none()) =>
            {
                Ok(VmVal::nullary(n.operands[0]))
            }
            _ => self.vm_ast_thunk(e, ls),
        }
    }

    #[inline]
    fn pop_frame_slots(&mut self, frame: VmFrame) {
        self.vm.vm_rt.slots.truncate(frame.slot_base as usize);
    }

    #[inline]
    fn fill_chunk_caps(&self, frame: &VmFrame, sub: u16, out: &mut Vec<VmVal>) {
        out.clear();
        let ch = &self.vm.vm_rt.units[frame.unit as usize].chunks[sub as usize];
        let base = frame.slot_base as usize;
        for &s in ch.cap_from_parent.iter() {
            out.push(self.vm.vm_rt.slots[base + usize::from(s)]);
        }
    }

    #[inline]
    fn copy_chunk_caps(&mut self, frame: &VmFrame, sub: u16) -> VmResult<u32> {
        let rt = &mut self.vm.vm_rt;
        let cap_from = &rt.units[frame.unit as usize].chunks[sub as usize].cap_from_parent;
        let base = frame.slot_base as usize;
        let off = rt.heap.len();
        if off + cap_from.len() > MAX_VM_HEAP { return Err(VmErr::Hard(Error::Overflow)); }
        for &s in cap_from.iter() {
            rt.heap.push(rt.slots[base + usize::from(s)].0);
        }
        Ok(off as u32)
    }

    fn push_chunk_frame(&mut self, unit: u32, chunk: u16, ls: Ls, cap_off: u32, cap_len: u16, args: &[VmVal]) -> VmResult<VmFrame> {
        let rt = &mut self.vm.vm_rt;
        let ch = &rt.units[unit as usize].chunks[chunk as usize];
        let (code_start, total_slots, shared_count) = (ch.code_start, ch.cap_count + ch.arity + ch.shared_count, ch.shared_count);
        let slot_base = rt.slots.len();
        if slot_base + usize::from(total_slots) > MAX_VM_FRAMES * 4 {
            return Err(VmErr::Hard(Error::Depth));
        }
        let c0 = cap_off as usize;
        for i in 0..usize::from(cap_len) {
            rt.slots.push(VmVal(rt.heap[c0 + i]));
        }
        rt.slots.extend_from_slice(args);
        for _ in 0..usize::from(shared_count) {
            rt.slots.push(VmVal(0));
        }
        Ok(VmFrame { unit, pc: code_start, ls, slot_base: slot_base as u32 })
    }

    fn push_chunk_frame_slice(&mut self, unit: u32, chunk: u16, ls: Ls, caps: &[VmVal], args: &[VmVal]) -> VmResult<VmFrame> {
        let rt = &mut self.vm.vm_rt;
        let ch = &rt.units[unit as usize].chunks[chunk as usize];
        let (code_start, total_slots, shared_count) = (ch.code_start, ch.cap_count + ch.arity + ch.shared_count, ch.shared_count);
        let slot_base = rt.slots.len();
        if slot_base + usize::from(total_slots) > MAX_VM_FRAMES * 4 {
            return Err(VmErr::Hard(Error::Depth));
        }
        rt.slots.extend_from_slice(caps);
        rt.slots.extend_from_slice(args);
        for _ in 0..usize::from(shared_count) {
            rt.slots.push(VmVal(0));
        }
        Ok(VmFrame { unit, pc: code_start, ls, slot_base: slot_base as u32 })
    }

    /// Evaluate an arena expression directly without compiling data terms.
    fn enter_ast(
        &mut self,
        expr: E,
        env: N,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let ls = self.vm.env_ls(env);
        let mut cur = expr;
        let mut args = Vec::new();
        while self.db.node(cur).tag == App {
            let cn = self.db.node(cur);
            args.push(E(cn.operands[1]));
            cur = E(cn.operands[0]);
        }
        args.reverse();
        self.f.charge(args.len())?;
        let hn = self.db.node(cur);
        match hn.tag {
            Const => {
                let id = hn.operands[0];
                let entry = self.db.prefix.get(id as usize).ok_or(VmErr::Hard(Error::Unknown(id)))?;
                let params_u = entry.params;
                let has_body = entry.body.is_some();
                let lvl_args = self.db.arguments(hn);
                if lvl_args.len() != usize::from(params_u) {
                    return Err(VmErr::Hard(Error::Level));
                }
                let c_ls = if lvl_args.is_empty() { 0 } else { self.list_in(lvl_args.to_vec(), ls)? };
                if has_body {
                    let mut vargs = Vec::with_capacity(args.len());
                    for a in args { vargs.push(self.ast_lazy(a, env)?); }
                    return self.call_def(id, c_ls, &vargs, active_frame, cur_val, force_target);
                }
                let kind_tag = match self.db.kinds.get(&id) {
                    Some(&Kind::StructProj { params, .. }) if args.len() > params => 1u8,
                    Some(&Kind::Rec { prefix, indices, .. }) if args.len() > prefix + indices => 2,
                    Some(&Kind::Proj { target, .. }) if args.len() > target => 3,
                    Some(Kind::Ctor { .. }) => 4,
                    _ => 5,
                };
                match kind_tag {
                    1 => {
                        let Some(&Kind::StructProj { ctor, params, field }) = self.db.kinds.get(&id) else { unreachable!() };
                        let mut vargs = Vec::with_capacity(args.len());
                        for a in args { vargs.push(self.ast_lazy(a, env)?); }
                        let saved_argc = params + 1;
                        let args_off = self.vm.vm_rt.cont_args.len();
                        if args_off + 2 + saved_argc > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
                        self.vm.vm_rt.cont_args.push(u64::from(id) | ((saved_argc as u64) << 32));
                        self.vm.vm_rt.cont_args.push(u64::from(c_ls));
                        for &v in &vargs[..saved_argc] { self.vm.vm_rt.cont_args.push(v.0); }
                        for &a in vargs[saved_argc..].iter().rev() {
                            self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                        }
                        self.vm.vm_rt.conts.push(VmCont::StructProj {
                            ctor, params: params as u16, field: field as u16, args_off: args_off as u32,
                        });
                        *force_target = Some(vargs[params]);
                    }
                    2 => {
                        let Some(&Kind::Rec { params, prefix, indices, .. }) = self.db.kinds.get(&id) else { unreachable!() };
                        let target_pos = prefix + indices;
                        let saved_argc = target_pos + 1;
                        self.f.charge(args.len() + 6)?;
                        let mut vargs = Vec::with_capacity(args.len());
                        for a in args { vargs.push(self.ast_lazy(a, env)?); }
                        let args_off = self.vm.vm_rt.cont_args.len();
                        if args_off + 2 + saved_argc > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
                        self.vm.vm_rt.cont_args.push(u64::from(id) | ((saved_argc as u64) << 32));
                        self.vm.vm_rt.cont_args.push(u64::from(c_ls));
                        for &v in &vargs[..saved_argc] { self.vm.vm_rt.cont_args.push(v.0); }
                        for &a in vargs[saved_argc..].iter().rev() {
                            self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                        }
                        self.vm.vm_rt.conts.push(VmCont::SwitchRec {
                            rec_env: None,
                            params: params as u16, prefix: prefix as u16, indices: indices as u16,
                            args_off: args_off as u32,
                        });
                        *force_target = Some(vargs[target_pos]);
                    }
                    3 => return Err(VmErr::Bail),
                    4 => {
                        if args.is_empty() && c_ls == 0 {
                            *cur_val = Some(VmVal::nullary(id));
                        } else {
                            let mut vargs = Vec::with_capacity(args.len());
                            for a in args { vargs.push(self.ast_lazy(a, env)?); }
                            *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_CTOR, id, c_ls, &vargs)?);
                        }
                    }
                    _ => {
                        if args.is_empty() && c_ls == 0 {
                            *cur_val = Some(VmVal::nullary(id));
                        } else {
                            let mut vargs = Vec::with_capacity(args.len());
                            for a in args { vargs.push(self.ast_lazy(a, env)?); }
                            *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_PAP, id, c_ls, &vargs)?);
                        }
                    }
                }
            }
            Zero if args.is_empty() => { *cur_val = Some(VmVal::atom(Zero, 0)); }
            NatLit if args.is_empty() => {
                *cur_val = Some(self.vm.vm_rt.make_nat_u64(wide(hn.operands[0], hn.operands[1]))?);
            }
            NatBig if args.is_empty() => {
                self.f.charge(self.db.arguments(hn).len())?;
                let limbs = self.db.words(hn);
                *cur_val = Some(self.vm.vm_rt.make_nat_limbs(&limbs)?);
            }
            Succ if args.is_empty() => {
                let x = self.ast_lazy(E(hn.operands[0]), env)?;
                *cur_val = Some(self.vm.vm_rt.make_plus(VmVal::nat_small(1), x)?);
            }
            Sort | Unit | Triv | Empty | SEmpty if args.is_empty() => {
                let l = self.level_in(hn.operands[0], ls)?;
                *cur_val = Some(VmVal::atom(hn.tag, l));
            }
            Nat if args.is_empty() => { *cur_val = Some(VmVal::atom(Nat, 0)); }
            Pair if args.is_empty() => {
                let ty = self.ast_lazy(E(hn.operands[0]), env)?;
                let a = self.ast_lazy(E(hn.operands[1]), env)?;
                let b = self.ast_lazy(E(hn.operands[2]), env)?;
                *cur_val = Some(self.vm.vm_rt.make_pair(ty, a, b)?);
            }
            Fst | Snd => {
                let p = self.ast_lazy(E(hn.operands[0]), env)?;
                for a in args.into_iter().rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                self.vm.vm_rt.conts.push(VmCont::ProjPair(hn.tag == Snd));
                *force_target = Some(p);
            }
            ElimNat => {
                let [m, b, s, t] = hn.operands.map(E);
                let mv = self.ast_lazy(m, env)?;
                let bv = self.ast_lazy(b, env)?;
                let sv = self.ast_lazy(s, env)?;
                let tv = self.ast_lazy(t, env)?;
                for a in args.into_iter().rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                if let Some(c) = self.db.add_step(s) && self.db.node(c).loose_bvars == 0 {
                    let cv = self.ast_lazy(c, env)?;
                    self.vm.vm_rt.push_add_step_const(mv, bv, sv, tv)?;
                    self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: cv });
                    *force_target = Some(cv);
                } else {
                    let mode = if self.db.succ_step(s) {
                        NatMode::SuccStep
                    } else if self.db.paired_step(s) {
                        NatMode::PairedStep
                    } else {
                        let sn = self.db.node(s);
                        if sn.tag == Lam
                            && self.db.node(E(sn.operands[1])).tag == Lam
                            && self.db.node(E(self.db.node(E(sn.operands[1])).operands[1])).free & 1 == 0
                        {
                            NatMode::CaseOnly
                        } else {
                            NatMode::General
                        }
                    };
                    self.vm.vm_rt.push_switch_nat(mode, mv, bv, sv, tv)?;
                    if matches!(mode, NatMode::SuccStep) {
                        self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: tv });
                    }
                    *force_target = Some(tv);
                }
            }
            J => {
                let [m, b, eq, _] = hn.operands.map(E);
                let (mv, bv, eqv) = (self.ast_lazy(m, env)?, self.ast_lazy(b, env)?, self.ast_lazy(eq, env)?);
                for a in args.into_iter().rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                self.vm.vm_rt.push_elim_j(mv, bv, eqv)?;
                *force_target = Some(eqv);
            }
            ElimSquash => {
                let [m, f, sq, _] = hn.operands.map(E);
                let (mv, fv, sqv) = (self.ast_lazy(m, env)?, self.ast_lazy(f, env)?, self.ast_lazy(sq, env)?);
                for a in args.into_iter().rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                self.vm.vm_rt.push_elim_squash(mv, fv, sqv)?;
                *force_target = Some(sqv);
            }
            UnsquashEmpty => {
                let sqv = self.ast_lazy(E(hn.operands[0]), env)?;
                for a in args.into_iter().rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                self.vm.vm_rt.conts.push(VmCont::UnsquashEmpty(sqv));
                *force_target = Some(sqv);
            }
            Var | Lam if hn.loose_bvars != 0 => {
                // Beta-reduce the first argument in its original environment.
                // Other arguments on the spine still belong to that environment.
                let mut rest = args.into_iter();
                let f = if hn.tag == Var {
                    VmVal::nbe(self.delay(cur, env)?)
                } else if let Some(arg) = rest.next() {
                    let t = self.delay(arg, env)?;
                    VmVal::nbe(self.close(E(hn.operands[1]), env, t)?)
                } else {
                    self.lift_open_term(cur, env, ls)?
                };
                for a in rest.rev() {
                    let av = self.ast_lazy(a, env)?;
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(av));
                }
                *force_target = Some(f);
            }
            Lam => {
                let unit_idx = if let Some(&idx) = self.vm.vm_rt.anon_lam_ids.get(&cur) {
                    idx
                } else {
                    let u = self.db.compile_open_cached(cur, 3)?;
                    let idx = self.vm.vm_rt.push_anon_unit(u)?;
                    self.vm.vm_rt.anon_lam_ids.insert(cur, idx);
                    idx
                };
                let arity = usize::from(self.vm.vm_rt.units[unit_idx as usize].chunks[0].arity);
                let mut vargs = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                vargs.clear();
                for a in args { vargs.push(self.ast_lazy(a, env)?); }
                let res = if vargs.len() >= arity {
                    for &a in vargs[arity..].iter().rev() {
                        self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                    }
                    self.push_chunk_frame_slice(unit_idx, 0, ls, &[], &vargs[..arity]).map(|f| {
                        *active_frame = Some(f);
                    })
                } else {
                    self.vm.vm_rt.make_closure(unit_idx, 0, ls, vargs.len() as u16, &vargs).map(|cl| {
                        *cur_val = Some(cl);
                    })
                };
                self.vm.vm_rt.scratch_args = vargs;
                res?;
            }
            Pi | Sigma if args.is_empty() => {
                let t = self.delay(cur, env)?;
                *cur_val = Some(VmVal::nbe(t));
            }
            Id | Refl | SEq | SRefl | Squash | MkSquash | ElimEmpty | ElimSEmpty if args.is_empty() => {
                let arity = hn.tag.arity();
                let mut kids = [VmVal(0); 4];
                for i in 0..arity { kids[i] = self.ast_lazy(E(hn.operands[i]), env)?; }
                *cur_val = Some(self.vm.vm_rt.make_node(hn.tag, &kids[..arity])?);
            }
            _ => return Err(VmErr::Bail),
        }
        Ok(())
    }

    #[inline]
    fn ast_lazy(&mut self, e: E, env: N) -> VmResult<VmVal> {
        let n = self.db.node(e);
        if n.loose_bvars != 0 {
            // Reuse NbE's table for open calls. Unforced children can go
            // straight back to NbE with their original thunk identity.
            return Ok(VmVal::nbe(self.delay(e, env)?));
        }
        match n.tag {
            Zero => Ok(VmVal::atom(Zero, 0)),
            NatLit => self.vm.vm_rt.make_nat_u64(wide(n.operands[0], n.operands[1])),
            Nat => Ok(VmVal::atom(Nat, 0)),
            Const if self.db.arguments(n).is_empty()
                && self.db.prefix.get(n.operands[0] as usize).is_some_and(|en| en.body.is_none()) =>
            {
                Ok(VmVal::nullary(n.operands[0]))
            }
            _ => self.vm_ast_thunk(e, self.vm.env_ls(env)),
        }
    }

    fn call_def(
        &mut self,
        id: u32,
        ls: Ls,
        args: &[VmVal],
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        // Verify visibility (`Arena::open` can temporarily hide slots!).
        let Some(entry) = self.db.prefix.get(id as usize) else {
            return Err(VmErr::Hard(Error::Unknown(id)));
        };
        if self.vm.levels(ls).len() != usize::from(entry.params) {
            return Err(VmErr::Hard(Error::Level));
        }
        self.count_opened(id);
        // Direct O(1) dispatch for already-interned non-fast Defs (skips db.fast & unit_ids HashMaps).
        if let Some(&u_idx) = self.vm.vm_rt.def_to_unit.get(id as usize) && u_idx < DEF_FAST {
            return self.dispatch_unit(u_idx, ls, args, active_frame, cur_val);
        }
        // FastOp / WordOp dispatch when saturated!
        if let Some(&op) = self.db.fast.get(&id) {
            self.vm.vm_rt.mark_def_fast(id);
            let need = op.arity();
            if args.len() >= need {
                for &a in args[need..].iter().rev() {
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                }
                return self.start_fast_op(id, op, &args[..need], active_frame, cur_val, force_target);
            }
            // Under-applied FastOp: pack as PAP so it still runs fast once saturated!
            *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_PAP, id, ls, args)?);
            return Ok(());
        }
        if let Some(&unit_idx) = self.vm.vm_rt.unit_ids.get(&id) {
            let k = id as usize;
            if k >= self.vm.vm_rt.def_to_unit.len() {
                self.vm.vm_rt.def_to_unit.resize(k + 1, DEF_UNLOADED);
            }
            self.vm.vm_rt.def_to_unit[k] = unit_idx;
            return self.dispatch_unit(unit_idx, ls, args, active_frame, cur_val);
        }
        let compiled = self.db.compile_def(id)?;
        let VmDef::Compiled(ref unit) = *compiled else { return Err(VmErr::Bail) };
        let unit_idx = self.vm.vm_rt.intern_unit(id, unit.clone(), true)?;
        self.dispatch_unit(unit_idx, ls, args, active_frame, cur_val)
    }

    fn enter_compiled_def(
        &mut self,
        id: u32,
        ls: Ls,
        args: &[VmVal],
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
    ) -> VmResult<()> {
        if let Some(&unit_idx) = self.vm.vm_rt.unit_ids.get(&id) {
            return self.dispatch_unit(unit_idx, ls, args, active_frame, cur_val);
        }
        let compiled = self.db.compile_def(id)?;
        let VmDef::Compiled(ref unit) = *compiled else { return Err(VmErr::Bail) };
        let unit_idx = self.vm.vm_rt.intern_unit(id, unit.clone(), false)?;
        self.dispatch_unit(unit_idx, ls, args, active_frame, cur_val)
    }

    fn dispatch_unit(
        &mut self,
        unit_idx: u32,
        ls: Ls,
        args: &[VmVal],
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let arity = usize::from(self.vm.vm_rt.units[unit_idx as usize].chunks[0].arity);
        let memo_state = self.vm.vm_rt.unit_memo_state[unit_idx as usize];
        if args.len() >= arity {
            if memo_state != UNIT_MEMO_OFF && args.len() <= 6 {
                let mut key_args = [0u64; 6];
                for (dst, &a) in key_args.iter_mut().zip(args) {
                    *dst = self.vm.vm_rt.unwrap_done(a).0;
                }
                let key = CallKey { unit: unit_idx, ls, argc: args.len() as u8, args: key_args };
                if memo_state == UNIT_MEMO_ACTIVE
                    && let Some(cached) = self.vm.vm_rt.lookup_call_memo(&key)
                {
                    *cur_val = Some(cached);
                    return Ok(());
                }
                self.vm.vm_rt.call_memo_stack.push(key);
                self.vm.vm_rt.conts.push(VmCont::MemoCall { start_rem: self.f.remaining() });
            }
            for &a in args[arity..].iter().rev() {
                self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
            }
            *active_frame = Some(self.push_chunk_frame_slice(unit_idx, 0, ls, &[], &args[..arity])?);
        } else if let Some(frame) = self.partial_frame(unit_idx, ls, args)? {
            *active_frame = Some(frame);
        } else {
            let cl = self.vm.vm_rt.make_closure(unit_idx, 0, ls, args.len() as u16, args)?;
            *cur_val = Some(cl);
        }
        Ok(())
    }

    /// A definition compiled as one multi-argument function may be called in
    /// stages. Compile the remaining lambda in the environment of this call
    /// so its invariant thunks are shared by all uses of the resulting closure.
    /// They stay lazy, even if the closure is never applied.
    fn partial_frame(&mut self, unit: u32, ls: Ls, args: &[VmVal]) -> VmResult<Option<VmFrame>> {
        if args.is_empty() { return Ok(None) }
        let mut e = self.vm.vm_rt.units[unit as usize].chunks[0].orig_expr;
        for _ in args {
            let n = self.db.node(e);
            if n.tag != Lam { return Ok(None) }
            e = E(n.operands[1]);
        }
        let n = self.db.node(e);
        if n.tag != Lam || n.loose_bvars == 0 { return Ok(None) }
        let open = match self.open_unit(e) {
            Ok(idx) => idx,
            Err(VmErr::Bail) => return Ok(None),
            Err(err) => return Err(err),
        };
        let ch = &self.vm.vm_rt.units[open as usize].chunks[0];
        if ch.shared_count == 0 { return Ok(None) }
        // Index zero in the residual expression names the last argument
        // supplied. Keep gaps in the variable indices, and the original levels.
        let mut caps = std::mem::take(&mut self.vm.vm_rt.scratch_caps);
        caps.clear();
        for &i in &ch.cap_db {
            caps.push(*args.iter().rev().nth(usize::from(i)).ok_or(VmErr::Bail)?);
        }
        let frame = self.push_chunk_frame_slice(open, 0, ls, &caps, &[]);
        self.vm.vm_rt.scratch_caps = caps;
        frame.map(Some)
    }

    /// Apply a WHNF value `f` to one lazy argument `arg`.
    fn apply_one(
        &mut self,
        f: VmVal,
        arg: VmVal,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        match f.tag() {
            TAG_CLOSURE => {
                let rt = &mut self.vm.vm_rt;
                let (unit, chunk, ls, applied, env) = f.closure(&rt.heap);
                let ch = &rt.units[unit as usize].chunks[chunk as usize];
                let (arity, code_start, total_slots, shared_count) =
                    (ch.arity, ch.code_start, ch.cap_count + ch.arity + ch.shared_count, ch.shared_count);
                let mut new_applied = applied + 1;
                // Count consecutive `ApplyArg`s waiting on `conts` to saturate in one shot!
                let mut extra_apply = 0u16;
                while new_applied + extra_apply < arity {
                    let idx = rt.conts.len().checked_sub(1 + usize::from(extra_apply));
                    if let Some(i) = idx && matches!(rt.conts[i], VmCont::ApplyArg(_)) {
                        extra_apply += 1;
                    } else {
                        break;
                    }
                }
                new_applied += extra_apply;
                if new_applied == arity {
                    // Saturated! Copy captures + applied args + arg + popped ApplyArgs directly into `slots`!
                    let slot_base = rt.slots.len();
                    if slot_base + usize::from(total_slots) > MAX_VM_FRAMES * 4 {
                        return Err(VmErr::Hard(Error::Depth));
                    }
                    rt.slots.extend(rt.heap[env].iter().copied().map(VmVal));
                    rt.slots.push(arg);
                    for _ in 0..extra_apply {
                        let Some(VmCont::ApplyArg(a)) = rt.conts.pop() else { unreachable!() };
                        rt.slots.push(a);
                    }
                    for _ in 0..usize::from(shared_count) {
                        rt.slots.push(VmVal(0));
                    }
                    *active_frame = Some(VmFrame { unit, pc: code_start, ls, slot_base: slot_base as u32 });
                } else {
                    let total_new = env.len() + 1 + usize::from(extra_apply);
                    let closure = VmVal::begin_closure(&mut rt.heap, unit, chunk, ls, new_applied, total_new)?;
                    rt.heap.extend_from_within(env);
                    rt.heap.push(arg.0);
                    for _ in 0..extra_apply {
                        let Some(VmCont::ApplyArg(a)) = rt.conts.pop() else { unreachable!() };
                        rt.heap.push(a.0);
                    }
                    *cur_val = Some(closure);
                }
            }
            TAG_NULLARY => {
                let id = f.payload() as u32;
                let mut args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                args.clear();
                args.push(arg);
                while let Some(VmCont::ApplyArg(_)) = self.vm.vm_rt.conts.last() {
                    let Some(VmCont::ApplyArg(a)) = self.vm.vm_rt.conts.pop() else { unreachable!() };
                    args.push(a);
                }
                let res = self.apply_const(id, 0, 0, &args, active_frame, cur_val, force_target);
                self.vm.vm_rt.scratch_args = args;
                res?;
            }
            TAG_CTOR | TAG_PAP => {
                let off = f.payload() as usize;
                let w0 = self.vm.vm_rt.heap[off];
                let id = w0 as u32;
                let argc = (w0 >> 32) as usize;
                let ls = self.vm.vm_rt.heap[off + 1] as u32;
                let mut args = std::mem::take(&mut self.vm.vm_rt.scratch_args);
                args.clear();
                for i in 0..argc { args.push(VmVal(self.vm.vm_rt.heap[off + 2 + i])); }
                args.push(arg);
                while let Some(VmCont::ApplyArg(_)) = self.vm.vm_rt.conts.last() {
                    let Some(VmCont::ApplyArg(a)) = self.vm.vm_rt.conts.pop() else { unreachable!() };
                    args.push(a);
                }
                let res = self.apply_const(id, ls, argc, &args, active_frame, cur_val, force_target);
                self.vm.vm_rt.scratch_args = args;
                res?;
            }
            TAG_NODE | TAG_ATOM => {
                *cur_val = Some(self.vm.vm_rt.make_node(App, &[f, arg])?);
            }
            TAG_NBE => {
                // Closed lambda from Ast/NBE: try compiling if it's a closed Lam.
                let nbe_t = T(f.payload() as u32);
                if let Src::Term(e, env) = self.vm.thunk_src(nbe_t)
                    && self.db.node(e).loose_bvars == 0 && self.db.node(e).tag == Lam
                {
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(arg));
                    return self.enter_ast(e, env, active_frame, cur_val, force_target);
                }
                return Err(VmErr::Bail);
            }
            _ => return Err(VmErr::Bail),
        }
        Ok(())
    }

    fn apply_const(
        &mut self,
        id: u32,
        ls: Ls,
        old_argc: usize,
        args: &[VmVal],
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        if let Some(&op) = self.db.fast.get(&id) {
            let need = op.arity();
            if old_argc < need && args.len() >= need {
                for &a in args[need..].iter().rev() {
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                }
                return self.start_fast_op(id, op, &args[..need], active_frame, cur_val, force_target);
            }
            *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_PAP, id, ls, args)?);
            return Ok(());
        }
        let kind_tag = match self.db.kinds.get(&id) {
            Some(&Kind::StructProj { params, .. }) if old_argc <= params && args.len() > params => 1u8,
            Some(&Kind::Rec { prefix, indices, .. }) if old_argc <= prefix + indices && args.len() > prefix + indices => 2,
            Some(&Kind::Proj { target, .. }) if old_argc <= target && args.len() > target => 3,
            Some(Kind::Ctor { .. }) => 4,
            _ => 5,
        };
        match kind_tag {
            1 => {
                let Some(&Kind::StructProj { ctor, params, field }) = self.db.kinds.get(&id) else { unreachable!() };
                let saved_argc = params + 1;
                let args_off = self.vm.vm_rt.cont_args.len();
                if args_off + 2 + saved_argc > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
                self.vm.vm_rt.cont_args.push(u64::from(id) | ((saved_argc as u64) << 32));
                self.vm.vm_rt.cont_args.push(u64::from(ls));
                for &a in &args[..saved_argc] { self.vm.vm_rt.cont_args.push(a.0); }
                for &a in args[saved_argc..].iter().rev() {
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                }
                self.vm.vm_rt.conts.push(VmCont::StructProj {
                    ctor, params: params as u16, field: field as u16, args_off: args_off as u32,
                });
                *force_target = Some(args[params]);
            }
            2 => {
                let Some(&Kind::Rec { params, prefix, indices, .. }) = self.db.kinds.get(&id) else { unreachable!() };
                let target_pos = prefix + indices;
                let saved_argc = target_pos + 1;
                let args_off = self.vm.vm_rt.cont_args.len();
                if args_off + 2 + saved_argc > MAX_VM_CONTS * 4 { return Err(VmErr::Hard(Error::Depth)); }
                self.vm.vm_rt.cont_args.push(u64::from(id) | ((saved_argc as u64) << 32));
                self.vm.vm_rt.cont_args.push(u64::from(ls));
                for &a in &args[..saved_argc] { self.vm.vm_rt.cont_args.push(a.0); }
                for &a in args[saved_argc..].iter().rev() {
                    self.vm.vm_rt.conts.push(VmCont::ApplyArg(a));
                }
                self.vm.vm_rt.conts.push(VmCont::SwitchRec {
                    rec_env: None,
                    params: params as u16, prefix: prefix as u16, indices: indices as u16,
                    args_off: args_off as u32,
                });
                *force_target = Some(args[target_pos]);
            }
            3 => return Err(VmErr::Bail),
            4 => {
                *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_CTOR, id, ls, args)?);
            }
            _ => {
                *cur_val = Some(self.vm.vm_rt.make_app_obj(TAG_PAP, id, ls, args)?);
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------------
    // Eliminators: StructProj, SwitchRec, SwitchNat, TotalNat
    // ------------------------------------------------------------------------

    fn copy_cont_pap_to_heap(&mut self, args_off: u32) -> VmResult<VmVal> {
        let rt = &mut self.vm.vm_rt;
        let off = args_off as usize;
        let a_len = (rt.cont_args[off] >> 32) as usize;
        for k in 0..a_len {
            if rt.cont_args[off + 2 + k] == u64::MAX {
                rt.cont_args.truncate(off);
                return Err(VmErr::Bail);
            }
        }
        let pap_off = rt.heap.len();
        if pap_off + 2 + a_len > MAX_VM_HEAP {
            rt.cont_args.truncate(off);
            return Err(VmErr::Hard(Error::Overflow));
        }
        rt.heap.extend_from_slice(&rt.cont_args[off..off + 2 + a_len]);
        rt.cont_args.truncate(off);
        Ok(VmVal::new(TAG_PAP, pap_off as u64))
    }

    fn fire_struct_proj(
        &mut self,
        ctor: u32,
        params: u16,
        field: u16,
        args_off: u32,
        v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        if v.tag() == TAG_CTOR {
            let off = v.payload() as usize;
            let w0 = self.vm.vm_rt.heap[off];
            let made = w0 as u32;
            let argc = (w0 >> 32) as usize;
            if made == ctor {
                let idx = usize::from(params) + usize::from(field);
                if idx >= argc { return Err(VmErr::Hard(Error::InvalidBlock)); }
                let fv = VmVal(self.vm.vm_rt.heap[off + 2 + idx]);
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *force_target = Some(fv);
                return Ok(());
            }
        }
        *cur_val = Some(self.copy_cont_pap_to_heap(args_off)?);
        Ok(())
    }

    fn fire_switch_rec(
        &mut self,
        id: u32,
        ls: Ls,
        params: u16,
        prefix: u16,
        indices: u16,
        args_off: u32,
        rec_env: Option<u32>,
        mut v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        // Open packed Word one bit in O(1) if scrutinee is a Word!
        if matches!(v.tag(), TAG_WORD_INLINE | TAG_WORD64 | TAG_WORD_BIG) {
            v = self.open_vm_word(v)?;
        }
        let (made, values_off, values_len) = match v.tag() {
            TAG_NULLARY => (v.payload() as u32, 0usize, 0usize),
            TAG_CTOR => {
                let off = v.payload() as usize;
                let w0 = self.vm.vm_rt.heap[off];
                (w0 as u32, off + 2, (w0 >> 32) as usize)
            }
            _ => {
                *cur_val = Some(self.copy_cont_pap_to_heap(args_off)?);
                return Ok(());
            }
        };
        let Some(Kind::Ctor { rec, minor, fields }) = self.db.kinds.get(&made) else {
            *cur_val = Some(self.copy_cont_pap_to_heap(args_off)?);
            return Ok(());
        };
        let (rec, minor) = (*rec, *minor);
        let p = usize::from(params);
        if rec != id || values_len != p + fields.len() {
            *cur_val = Some(self.copy_cont_pap_to_heap(args_off)?);
            return Ok(());
        }
        self.f.charge(usize::from(prefix) + usize::from(indices) + 1 + values_len)?;
        let field_count = fields.len();
        let has_rec = fields.iter().any(|f| matches!(f, FieldDecl::Rec { .. }));
        let a_off = args_off as usize;
        if has_rec {
            let Some(&Kind::Rec { first, .. }) = self.db.kinds.get(&id) else {
                return Err(VmErr::Hard(Error::InvalidBlock));
            };
            let mut rec_fields = std::mem::take(&mut self.vm.vm_rt.scratch_rec_fields);
            rec_fields.clear();
            let mut need_rec_env = false;
            for (fi, f) in fields.iter().enumerate() {
                if let FieldDecl::Rec { member, tele, .. } = f {
                    let has_tele = !tele.is_empty();
                    if !has_tele { need_rec_env = true; }
                    rec_fields.push((fi as u16, *member, has_tele));
                }
            }
            // Two hypotheses for the same child can turn a shared term
            // into a tree of calls. Even sharing the hypotheses would
            // still repeat the applications when they return functions.
            // Below a binder let NbE keep the original sharing instead.
            if rec_fields.len() > 1 && indices == 0 && !self.vm.ctx.is_empty() {
                // Different children can share a subtree as well. For
                // instance, folding the two predecessors of a number
                // revisits the smaller one after entering the larger.
                if let Some(prefix) = rec_env {
                    let rt = &mut self.vm.vm_rt;
                    let branch = Some((prefix, v));
                    if rt.branches.contains(&branch) {
                        rt.scratch_rec_fields = rec_fields;
                        return Err(VmErr::Bail);
                    }
                    rt.branches = [branch, rt.branches[0]];
                }
                let mut last = None;
                for &(fi, member, has_tele) in &rec_fields {
                    if has_tele || first + u32::from(member) != id { continue; }
                    let child = VmVal(self.vm.vm_rt.heap[values_off + p + usize::from(fi)]);
                    if last == Some(child) && matches!(child.tag(), TAG_THUNK | TAG_CTOR) {
                        self.vm.vm_rt.scratch_rec_fields = rec_fields;
                        return Err(VmErr::Bail);
                    }
                    last = Some(child);
                }
            }
            let pref = usize::from(prefix);
            // Forcing a recursive hypothesis uses exactly the prefix and
            // universe levels of its parent. Siblings and descendants can
            // share them, including across members of a mutual block.
            let rec_env = if let Some(env) = rec_env {
                env
            } else if need_rec_env {
                let env_off = self.vm.vm_rt.heap.len();
                if env_off + 2 + pref > MAX_VM_HEAP {
                    self.vm.vm_rt.scratch_rec_fields = rec_fields;
                    return Err(VmErr::Hard(Error::Overflow));
                }
                self.vm.vm_rt.heap.push(u64::from(id) | (u64::from(first) << 32));
                self.vm.vm_rt.heap.push(u64::from(ls) | (u64::from(prefix) << 32));
                for k in 0..pref {
                    let pv = self.vm.vm_rt.cont_args[a_off + 2 + k];
                    self.vm.vm_rt.heap.push(pv);
                }
                env_off as u32
            } else {
                0
            };
            let env_n = pref + field_count;
            let mut err = None;
            for &(fi, member, has_tele) in rec_fields.iter().rev() {
                if has_tele {
                    let u_res: VmResult<u32> = if let Some(&u_idx) = self.vm.vm_rt.rec_ih_units.get(&(made, fi)) {
                        Ok(u_idx)
                    } else {
                        (|| {
                            let templates = self.templates(made)?;
                            let Some(tmpl) = templates.get(usize::from(fi)).copied().flatten() else {
                                return Err(VmErr::Hard(Error::InvalidBlock));
                            };
                            let unit = self.db.compile_open_cached(tmpl, 1)?;
                            let u_idx = self.vm.vm_rt.push_anon_unit(unit)?;
                            self.vm.vm_rt.rec_ih_units.insert((made, fi), u_idx);
                            Ok(u_idx)
                        })()
                    };
                    match u_res {
                        Ok(u_idx) => {
                            let rt = &mut self.vm.vm_rt;
                            let cap_db = &rt.units[u_idx as usize].chunks[0].cap_db;
                            let closure = match VmVal::begin_closure(&mut rt.heap, u_idx, 0, ls, 0, cap_db.len()) {
                                Ok(v) => v,
                                Err(e) => { err = Some(e); break; }
                            };
                            for &db_i in cap_db.iter() {
                                let Some(pos) = env_n.checked_sub(1 + usize::from(db_i)) else {
                                    err = Some(VmErr::Hard(Error::InvalidBlock));
                                    break;
                                };
                                let v = if pos < pref {
                                    rt.cont_args[a_off + 2 + pos]
                                } else {
                                    rt.heap[values_off + p + (pos - pref)]
                                };
                                rt.heap.push(v);
                            }
                            if err.is_some() { break; }
                            rt.conts.push(VmCont::ApplyArg(closure));
                        }
                        Err(e) => { err = Some(e); break; }
                    }
                } else {
                    debug_assert_eq!(v.tag(), TAG_CTOR);
                    let ih = VmThunk::RecIh { rec_env, ctor: v, params, field_idx: fi, member };
                    match self.vm.vm_rt.alloc_thunk(ih) {
                        Ok(ih) => self.vm.vm_rt.conts.push(VmCont::ApplyArg(ih)),
                        Err(e) => { err = Some(e); break; }
                    }
                }
            }
            self.vm.vm_rt.scratch_rec_fields = rec_fields;
            if let Some(e) = err { return Err(e); }
        }
        // Push constructor fields `values[params..]` in reverse so field 0 is applied first.
        for fi in (0..field_count).rev() {
            let fv = VmVal(self.vm.vm_rt.heap[values_off + p + fi]);
            self.vm.vm_rt.conts.push(VmCont::ApplyArg(fv));
        }
        let minor_val = VmVal(self.vm.vm_rt.cont_args[a_off + 2 + minor]);
        self.vm.vm_rt.cont_args.truncate(a_off);
        *force_target = Some(minor_val);
        Ok(())
    }

    fn open_vm_word(&mut self, v: VmVal) -> VmResult<VmVal> {
        let Some((family, width)) = self.vm.vm_rt.word_meta(v) else { return Ok(v) };
        let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
        if width == 0 {
            return Ok(VmVal::nullary(wt.nil));
        }
        self.f.charge(width as usize / 16)?;
        let bit0 = self.vm.vm_rt.word_bit(v, 0);
        let rest = if width <= 64 {
            let (_, _, bits) = self.vm.vm_rt.word_u64(v).ok_or(VmErr::Hard(Error::InvalidBlock))?;
            self.vm.vm_rt.make_word_u64(family, wt, width - 1, bits >> 1)?
        } else if width == 65 {
            let x = self.vm.vm_rt.word_digits(v);
            let xs = x.get(&self.vm.vm_rt.heap);
            let w0 = xs.first().copied().unwrap_or(0);
            let w1 = xs.get(1).copied().unwrap_or(0);
            self.vm.vm_rt.make_word_u64(family, wt, 64, (w0 >> 1) | ((w1 & 1) << 63))?
        } else {
            let x = self.vm.vm_rt.word_digits(v);
            let len = x.get(&self.vm.vm_rt.heap).len();
            self.vm.vm_rt.wide_word(family, width - 1, len, |src, dst| {
                let xs = x.get(src);
                for (i, d) in dst.iter_mut().enumerate() {
                    let cur = xs.get(i).copied().unwrap_or(0);
                    let next_lo = xs.get(i + 1).copied().unwrap_or(0) & 1;
                    *d = (cur >> 1) | (next_lo << 63);
                }
            })?
        };
        let w_arg = VmVal::nat_small(u64::from(width - 1));
        let b_arg = VmVal::nullary(wt.bit + 1 + u32::from(bit0));
        self.vm.vm_rt.make_app_obj(TAG_CTOR, wt.cons, 0, &[w_arg, b_arg, rest])
    }

    fn step_total_nat(
        &mut self,
        acc: VmVal,
        orig: VmVal,
        v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        match self.vm.vm_rt.split_nat(v) {
            Some((m, Some(rest))) => {
                let next_acc = self.vm_nat_add(acc, m)?;
                self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: next_acc, orig: rest });
                *force_target = Some(rest);
            }
            Some((m, None)) if self.vm.vm_rt.nat_is_zero(acc) => {
                *cur_val = Some(m);
            }
            _ if self.vm.vm_rt.nat_is_zero(acc) => {
                *cur_val = Some(v);
            }
            Some((m, None)) => {
                *cur_val = Some(self.vm_nat_add(acc, m)?);
            }
            None => {
                let stuck = if orig.is_lazy() { orig } else { v };
                *cur_val = Some(self.vm.vm_rt.make_plus(acc, stuck)?);
            }
        }
        Ok(())
    }

    /// For base = λ a. a and step = λ k ih a. ih (body k a), only
    /// the delayed argument of each tail call survives. For `n = 2`
    /// this builds `body 0 (body 1 acc)`, with both applications lazy.
    /// The argument may also capture the step's environment, never ih.
    fn tail_nat(&mut self, n: u64, base: VmVal, step: VmVal, mut acc: VmVal, limits: (usize, usize)) -> VmResult<Option<VmVal>> {
        let rt = &mut self.vm.vm_rt;
        if !(8..=MAX_VM_FRAMES as u64).contains(&n) || base.tag() != TAG_CLOSURE || step.tag() != TAG_CLOSURE {
            return Ok(None)
        }
        let (b, ix, _, applied, _) = base.closure(&rt.heap);
        let unit = &rt.units[b as usize];
        let c = &unit.chunks[ix as usize];
        if applied != 0 || c.arity != 1 || !matches!(
            &unit.code[c.code_start as usize..][..c.code_len as usize],
            [VmOp::LoadForce(s), VmOp::Return] if *s == c.cap_count
        ) { return Ok(None) }

        let (unit, ix, ls, applied, env) = step.closure(&rt.heap);
        let code = &rt.units[unit as usize];
        let c = &code.chunks[ix as usize];
        if applied != 0 || c.arity != 3 { return Ok(None) }
        let [VmOp::LoadForce(ih), VmOp::MakeThunk(chunk), VmOp::Apply { argc: 1, tail: true }, VmOp::Return] =
            &code.code[c.code_start as usize..][..c.code_len as usize] else { return Ok(None) };
        let k = usize::from(c.cap_count);
        if usize::from(*ih) != k + 1 { return Ok(None) }
        let chunk = *chunk;
        let body = &code.chunks[chunk as usize];
        let caps = &body.cap_from_parent;
        if caps.iter().any(|&s| usize::from(s) == k + 1 || usize::from(s) > k + 2) { return Ok(None) }

        // Three unit charges per iteration: apply the step, force its ih,
        // apply the result. Use the ordinary path if any can fail, or if
        // the new thunks might cross a collection point.
        let count = n as usize;
        if self.f.remaining() < n * 3
            || count > limits.1.min(MAX_VM_THUNKS).saturating_sub(rt.thunks.len())
            || count.saturating_mul(caps.len()) > limits.0.min(MAX_VM_HEAP).saturating_sub(rt.heap.len())
        { return Ok(None) }
        self.f.charge(count * 3)?;
        let cap_len = body.cap_count;
        for i in (0..n).rev() {
            let cap_off = rt.heap.len() as u32;
            for &s in caps {
                let word = match usize::from(s) {
                    slot if slot < k => rt.heap[env.start + slot],
                    slot if slot == k => VmVal::nat_small(i).0,
                    _ => acc.0,
                };
                rt.heap.push(word);
            }
            let idx = rt.thunks.len();
            if idx >= MAX_VM_THUNKS { return Err(VmErr::Hard(Error::Overflow)); }
            rt.thunks.push(VmThunk::Chunk { unit, chunk, cap_len, ls, cap_off });
            acc = VmVal::thunk(idx as u32);
        }
        if n >= 64 {
            self.db.unary_nat_steps += n - 63;
            self.db.unary_nat_max_lit = self.db.unary_nat_max_lit.max(n);
        }
        #[cfg(test)]
        { rt.tail_steps += count; }
        Ok(Some(acc))
    }

    fn fire_switch_nat(
        &mut self,
        mode: NatMode,
        motive: VmVal,
        base: VmVal,
        step: VmVal,
        orig_target: VmVal,
        v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some((n, rest)) = self.vm.vm_rt.split_nat(v) else {
            *cur_val = Some(self.vm.vm_rt.make_node(ElimNat, &[motive, base, step, orig_target])?);
            return Ok(());
        };
        if self.vm.vm_rt.nat_is_zero(n) {
            if let Some(r) = rest {
                self.vm.vm_rt.push_switch_nat(mode, motive, base, step, r)?;
                *force_target = Some(r);
            } else {
                *force_target = Some(base);
            }
            return Ok(());
        }
        match mode {
            NatMode::SuccStep => {
                let b = match rest {
                    None => base,
                    Some(x) => self.vm.vm_rt.alloc_elim_nat(NatMode::SuccStep, motive, base, step, x)?,
                };
                *cur_val = Some(self.vm_nat_sum(n, b)?);
                return Ok(());
            }
            NatMode::PairedStep => {
                if let Some(VmCont::ApplyArg(y)) = self.vm.vm_rt.conts.last().copied() {
                    self.vm.vm_rt.conts.pop();
                    self.vm.vm_rt.push_paired_second(motive, base, step, orig_target, v, y)?;
                    *force_target = Some(y);
                    return Ok(());
                }
            }
            NatMode::CaseOnly => {
                let n1 = self.vm_nat_sub_one(n)?;
                let pred = self.vm_nat_join(n1, rest)?;
                // `CaseOnly` ignores `ih` (`Var(0)`): pass dummy 0, skip `ih` alloc & unary warning!
                self.vm.vm_rt.conts.push(VmCont::ApplyArg(VmVal::nat_small(0)));
                self.vm.vm_rt.conts.push(VmCont::ApplyArg(pred));
                *force_target = Some(step);
                return Ok(());
            }
            NatMode::AddStep(_) | NatMode::General => {}
        }
        // Track fallback unary `ElimNat` steps matching `value.rs:932-942`.
        match self.vm.vm_rt.nat_as_u64(n) {
            Some(k) if k >= 64 => {
                self.db.unary_nat_steps += 1;
                self.db.unary_nat_max_lit = self.db.unary_nat_max_lit.max(k);
            }
            None => {
                self.db.unary_nat_steps += 1;
                self.db.unary_nat_max_lit = u64::MAX;
            }
            _ => {}
        }
        let n1 = self.vm_nat_sub_one(n)?;
        let pred = self.vm_nat_join(n1, rest)?;
        let ih = self.vm.vm_rt.alloc_elim_nat(mode, motive, base, step, pred)?;
        self.vm.vm_rt.conts.push(VmCont::ApplyArg(ih));
        self.vm.vm_rt.conts.push(VmCont::ApplyArg(pred));
        *force_target = Some(step);
        Ok(())
    }

    fn fire_add_step_const(
        &mut self,
        motive: VmVal,
        base: VmVal,
        step: VmVal,
        target: VmVal,
        c_val: VmVal,
        _cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some((m, None)) = self.vm.vm_rt.split_nat(c_val) else {
            self.vm.vm_rt.push_switch_nat(NatMode::General, motive, base, step, target)?;
            *force_target = Some(target);
            return Ok(());
        };
        self.vm.vm_rt.push_add_step_target(motive, base, step, m, target)?;
        self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: target });
        *force_target = Some(target);
        Ok(())
    }

    fn fire_add_step_target(
        &mut self,
        motive: VmVal,
        base: VmVal,
        step: VmVal,
        addend: VmVal,
        orig_target: VmVal,
        v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some((n, rest)) = self.vm.vm_rt.split_nat(v) else {
            *cur_val = Some(self.vm.vm_rt.make_node(ElimNat, &[motive, base, step, orig_target])?);
            return Ok(());
        };
        let b = match rest {
            None => base,
            Some(r) => self.vm.vm_rt.alloc_elim_nat(NatMode::General, motive, base, step, r)?,
        };
        if self.vm.vm_rt.nat_is_zero(n) || self.vm.vm_rt.nat_is_zero(addend) {
            *force_target = Some(b);
            return Ok(());
        }
        let delta = self.vm_nat_mul(n, addend)?;
        *cur_val = Some(self.vm_nat_sum(delta, b)?);
        Ok(())
    }

    /// Gather already-evaluated `Plus` chains (matching `value.rs::gathered`) without
    /// forcing any unevaluated thunks, and memoize the collapsed value back into `orig` / `v`.
    fn gather_vm_nat(&mut self, v: VmVal, orig: VmVal) -> VmResult<Option<(VmVal, Option<VmVal>)>> {
        let Some((first, mut rest)) = self.vm.vm_rt.split_nat(v) else {
            return Ok(None);
        };
        let mut acc = first;
        let mut collapsed = false;
        while let Some(r) = rest {
            let next_v = match r.tag() {
                TAG_THUNK => match self.vm.vm_rt.thunks[r.payload() as usize] {
                    VmThunk::Done(inner) => inner,
                    _ => break,
                },
                TAG_NAT_SMALL | TAG_NAT_BIG | TAG_PLUS | TAG_ATOM => r,
                _ => break,
            };
            let Some((m, next_rest)) = self.vm.vm_rt.split_nat(next_v) else { break };
            self.f.tick()?;
            acc = self.vm_nat_add(acc, m)?;
            rest = next_rest;
            collapsed = true;
        }
        if collapsed && !self.vm_nat_cmp(acc, first)?.is_eq() {
            if orig.tag() == TAG_THUNK {
                let joined = self.vm_nat_join(acc, rest)?;
                self.vm.vm_rt.thunks[orig.payload() as usize] = VmThunk::Done(joined);
            }
            if v.tag() == TAG_PLUS {
                let off = v.payload() as usize;
                self.vm.vm_rt.heap[off] = acc.0;
                self.vm.vm_rt.heap[off + 1] = rest.map_or(PLUS_EXACT, |r| r.0);
                self.vm.vm_rt.val_rb_v.remove(&v.0);
                self.vm.vm_rt.val_rb_t.remove(&v.0);
            }
        }
        Ok(Some((acc, rest)))
    }

    fn fire_paired_second(
        &mut self,
        motive: VmVal,
        base: VmVal,
        step: VmVal,
        orig_x: VmVal,
        x: VmVal,
        orig_y: VmVal,
        y: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let (Some((n, rest_x)), Some((m, rest_y))) = (self.gather_vm_nat(x, orig_x)?, self.gather_vm_nat(y, orig_y)?) else {
            // `y` is stuck: peel 1 step of `x` with `y` back on ApplyArg!
            self.vm.vm_rt.conts.push(VmCont::ApplyArg(orig_y));
            return self.fire_switch_nat(NatMode::General, motive, base, step, orig_x, x, cur_val, force_target);
        };
        if self.vm.vm_rt.nat_is_zero(m) {
            self.vm.vm_rt.conts.push(VmCont::ApplyArg(orig_y));
            return self.fire_switch_nat(NatMode::General, motive, base, step, orig_x, x, cur_val, force_target);
        }
        let k = if self.vm_nat_cmp(n, m)?.is_lt() { n } else { m };
        let n2 = self.vm_nat_sub(n, k)?;
        let m2 = self.vm_nat_sub(m, k)?;
        let x2 = self.vm_nat_join(n2, rest_x)?;
        let y2 = self.vm_nat_join(m2, rest_y)?;
        self.vm.vm_rt.conts.push(VmCont::ApplyArg(y2));
        if self.vm.vm_rt.nat_is_zero(n2) && rest_x.is_none() {
            *force_target = Some(base);
        } else {
            let mode = if self.vm.vm_rt.nat_is_zero(m2) && rest_y.is_none() {
                NatMode::General
            } else {
                NatMode::PairedStep
            };
            self.vm.vm_rt.push_switch_nat(mode, motive, base, step, x2)?;
            *force_target = Some(x2);
        }
        Ok(())
    }

    // ------------------------------------------------------------------------
    // FastOp & WordOp Native Execution
    // ------------------------------------------------------------------------

    fn start_fast_op(
        &mut self,
        id: u32,
        op: Op,
        args: &[VmVal],
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let mut row = [0u64; 4];
        for (dst, &a) in row.iter_mut().zip(args) { *dst = a.0; }
        let args_off = self.vm.vm_rt.alloc_cont_args(&row)?;
        self.step_fast_op(id, op, args_off, 0, active_frame, cur_val, force_target)
    }

    fn step_fast_op(
        &mut self,
        id: u32,
        op: Op,
        args_off: u32,
        mut step: u8,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let wants = op.wants();
        while let Some(&(at, want)) = wants.get(usize::from(step)) {
            let raw = VmVal(self.vm.vm_rt.cont_args[args_off as usize + at]);
            let arg = self.vm.vm_rt.unwrap_done(raw);
            if !arg.is_lazy() {
                match (want, op) {
                    (Want::Word, Op::Word(family, word_op)) => {
                        if let Some((f, w)) = self.vm.vm_rt.word_meta(arg) && f == family {
                            self.vm.vm_rt.cont_args[args_off as usize + at] = arg.0;
                            if step == 0 && w == 0 {
                                return self.finish_fast_op(id, Op::Word(family, word_op), args_off, active_frame, cur_val, force_target);
                            }
                            step += 1;
                            continue;
                        }
                    }
                    (Want::Number, Op::Word(family, word_op)) => {
                        if let Some((n, None)) = self.vm.vm_rt.split_nat(arg) {
                            self.vm.vm_rt.cont_args[args_off as usize + at] = n.0;
                            if step == 0 && self.vm.vm_rt.nat_is_zero(n) {
                                return self.finish_fast_op(id, Op::Word(family, word_op), args_off, active_frame, cur_val, force_target);
                            }
                            step += 1;
                            continue;
                        }
                    }
                    (Want::Bit, Op::Word(family, _)) => {
                        if let Some(&wt) = self.db.words.get(&family)
                            && arg.tag() == TAG_NULLARY
                            && (arg.payload() as u32 == wt.bit + 1 || arg.payload() as u32 == wt.bit + 2)
                        {
                            self.vm.vm_rt.cont_args[args_off as usize + at] = arg.0;
                            step += 1;
                            continue;
                        }
                    }
                    (Want::Number, _) => {
                        if let Some((n, None)) = self.vm.vm_rt.split_nat(arg)
                            && !(self.vm.vm_rt.nat_is_zero(n) && (step == 0 || !matches!(op, Op::Mul | Op::Pow)))
                            && (step == 0
                                || !matches!(op, Op::Mul | Op::DivMod)
                                || matches!(self.vm.vm_rt.split_nat(VmVal(self.vm.vm_rt.cont_args[args_off as usize])), Some((_, None))))
                        {
                            self.vm.vm_rt.cont_args[args_off as usize + at] = n.0;
                            step += 1;
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            self.vm.vm_rt.push_fast_op(id, op, args_off, step);
            match (want, op) {
                (Want::Number, _) => {
                    self.vm.vm_rt.conts.push(VmCont::TotalNat { acc: VmVal::nat_small(0), orig: arg });
                    *force_target = Some(arg);
                }
                (Want::Word, Op::Word(family, _)) => {
                    let bits_off = self.vm.vm_rt.pack_bits.len() as u32;
                    self.vm.vm_rt.push_whole_word(family, raw, arg, bits_off, 0, false)?;
                    *force_target = Some(arg);
                }
                _ => { *force_target = Some(arg); }
            }
            return Ok(());
        }
        self.finish_fast_op(id, op, args_off, active_frame, cur_val, force_target)
    }

    fn fire_fast_op(
        &mut self,
        id: u32,
        op: Op,
        args_off: u32,
        step: u8,
        v: VmVal,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let wants = op.wants();
        let (at, want) = wants[usize::from(step)];
        // Store evaluated argument back into `args_off[at]`.
        self.vm.vm_rt.cont_args[args_off as usize + at] = v.0;
        if let Op::Word(family, word_op) = op {
            let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
            let ok = match want {
                Want::Number => {
                    if let Some((n, None)) = self.vm.vm_rt.split_nat(v) {
                        self.vm.vm_rt.cont_args[args_off as usize + at] = n.0;
                        true
                    } else {
                        false
                    }
                }
                Want::Word => self.vm.vm_rt.word_meta(v).is_some_and(|(f, _)| f == family),
                Want::Bit => v.tag() == TAG_NULLARY && (v.payload() as u32 == wt.bit + 1 || v.payload() as u32 == wt.bit + 2),
            };
            if !ok {
                return self.unfold_fast_op(id, op.arity(), args_off, active_frame, cur_val);
            }
            // Width-0 short-circuit: don't force remaining arguments!
            let no_bits = self.vm.vm_rt.word_meta(v).is_some_and(|(_, w)| w == 0)
                || (matches!(want, Want::Number) && self.vm.vm_rt.nat_is_zero(v));
            if step == 0 && no_bits {
                return self.finish_fast_op(id, Op::Word(family, word_op), args_off, active_frame, cur_val, force_target);
            }
            return self.step_fast_op(id, op, args_off, step + 1, active_frame, cur_val, force_target);
        }
        // Numeric FastOps: Mul, Pow, DivMod, Digit.
        if op == Op::DivMod && step == 1 {
            let a0 = VmVal(self.vm.vm_rt.cont_args[args_off as usize]);
            if matches!(self.vm.vm_rt.split_nat(a0), Some((_, Some(_)))) {
                return Err(VmErr::Bail);
            }
        }
        if op == Op::Mul && step == 1 {
            let a0 = VmVal(self.vm.vm_rt.cont_args[args_off as usize]);
            if let Some((n, Some(rest))) = self.vm.vm_rt.split_nat(a0) {
                if !self.vm.vm_rt.nat_is_zero(n) && let Some((m, None)) = self.vm.vm_rt.split_nat(v) {
                    if self.vm.vm_rt.nat_is_zero(m) {
                        self.vm.vm_rt.cont_args[args_off as usize] = rest.0;
                        return self.unfold_fast_op(id, 2, args_off, active_frame, cur_val);
                    }
                    self.vm.vm_rt.cont_args.truncate(args_off as usize);
                    let p = self.vm_nat_mul(n, m)?;
                    let f_expr = self.db.constant(id, &[])?;
                    let f = self.vm_ast_thunk(f_expr, 0)?;
                    let app1 = self.vm.vm_rt.alloc_thunk(VmThunk::App { f, x: rest })?;
                    let base = self.vm.vm_rt.alloc_thunk(VmThunk::App { f: app1, x: v })?;
                    *cur_val = Some(self.vm.vm_rt.make_plus(p, base)?);
                    return Ok(());
                }
                return self.unfold_fast_op(id, 2, args_off, active_frame, cur_val);
            }
        }
        match self.vm.vm_rt.split_nat(v) {
            Some((n, None)) if self.vm.vm_rt.nat_is_zero(n) && (step == 0 || !matches!(op, Op::Mul | Op::Pow)) => {
                self.unfold_fast_op(id, op.arity(), args_off, active_frame, cur_val)
            }
            Some((n, None)) => {
                self.vm.vm_rt.cont_args[args_off as usize + at] = n.0;
                self.step_fast_op(id, op, args_off, step + 1, active_frame, cur_val, force_target)
            }
            Some((n, Some(_))) if matches!(op, Op::DivMod | Op::Mul) && step == 0 && !self.vm.vm_rt.nat_is_zero(n) => {
                self.step_fast_op(id, op, args_off, step + 1, active_frame, cur_val, force_target)
            }
            _ => self.unfold_fast_op(id, op.arity(), args_off, active_frame, cur_val),
        }
    }

    fn unfold_fast_op(
        &mut self,
        id: u32,
        arity: usize,
        args_off: u32,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let mut args = [VmVal(0); 4];
        for (i, dst) in args.iter_mut().take(arity).enumerate() {
            *dst = VmVal(self.vm.vm_rt.cont_args[args_off as usize + i]);
        }
        self.vm.vm_rt.cont_args.truncate(args_off as usize);
        let compiled = self.db.compile_def(id)?;
        let VmDef::Compiled(_) = *compiled else { return Err(VmErr::Bail) };
        self.enter_compiled_def(id, 0, &args[..arity], active_frame, cur_val)
    }

    fn finish_fast_op(
        &mut self,
        id: u32,
        op: Op,
        args_off: u32,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        match op {
            Op::Mul => {
                let a = VmVal(self.vm.vm_rt.cont_args[args_off as usize]);
                let b = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 1]);
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(self.vm_nat_mul(a, b)?);
            }
            Op::Pow => {
                let a = VmVal(self.vm.vm_rt.cont_args[args_off as usize]);
                let n = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 1]);
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(self.vm_nat_pow(a, n)?);
            }
            Op::DivMod | Op::Digit => {
                let a = VmVal(self.vm.vm_rt.cont_args[args_off as usize]);
                let b = if op == Op::Digit {
                    VmVal::nat_small(2)
                } else {
                    VmVal(self.vm.vm_rt.cont_args[args_off as usize + 1])
                };
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                let (q, r) = self.vm_nat_divmod(a, b)?;
                let parts = self.parts(id, op)?;
                match parts {
                    Parts::Tagged(tags) if op == Op::Digit => {
                        let tag_v = tags[usize::from(!self.vm.vm_rt.nat_is_zero(r))];
                        let tag_t = self.vm.settled(tag_v)?;
                        let tag_vm = self.lift_nbe_val(tag_v, tag_t)?;
                        self.vm.vm_rt.conts.push(VmCont::ApplyArg(q));
                        *cur_val = Some(tag_vm);
                    }
                    Parts::Pair(pack, bits) => {
                        let r_val = if op == Op::Digit {
                            let bt = bits[usize::from(!self.vm.vm_rt.nat_is_zero(r))];
                            VmVal::nbe(bt)
                        } else {
                            r
                        };
                        let pack_t = self.vm.settled(pack)?;
                        let pack_vm = self.lift_nbe_val(pack, pack_t)?;
                        self.vm.vm_rt.conts.push(VmCont::ApplyArg(r_val));
                        self.vm.vm_rt.conts.push(VmCont::ApplyArg(q));
                        *cur_val = Some(pack_vm);
                    }
                    Parts::Tagged(_) => return Err(VmErr::Hard(Error::InvalidBlock)),
                }
            }
            Op::Word(family, word_op) => {
                self.compute_vm_word(id, family, word_op, args_off, active_frame, cur_val, force_target)?;
            }
        }
        Ok(())
    }

    fn step_whole_word(
        &mut self,
        family: u32,
        orig: VmVal,
        cur_cons: VmVal,
        bits_off: u32,
        width: u32,
        reading_bit: bool,
        v: VmVal,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
        if !reading_bit && width == 0 && self.vm.vm_rt.word_meta(v).is_some_and(|(f, _)| f == family) {
            *cur_val = Some(v);
            return Ok(());
        }
        if reading_bit {
            let bit_val = if v.tag() == TAG_NULLARY {
                let id = v.payload() as u32;
                if id == wt.bit + 1 { Some(false) } else if id == wt.bit + 2 { Some(true) } else { None }
            } else {
                None
            };
            let Some(b) = bit_val else {
                self.vm.vm_rt.pack_bits.truncate(bits_off as usize);
                *cur_val = Some(orig);
                return Ok(());
            };
            if width >= MAX_WIDTH {
                self.vm.vm_rt.pack_bits.truncate(bits_off as usize);
                *cur_val = Some(orig);
                return Ok(());
            }
            let limb_idx = bits_off as usize + (width as usize / 64);
            if limb_idx >= self.vm.vm_rt.pack_bits.len() {
                self.vm.vm_rt.pack_bits.push(0);
            }
            if b {
                self.vm.vm_rt.pack_bits[limb_idx] |= 1u64 << (width % 64);
            }
            // Advance to tail `rest` of `cur_cons = cons(w, b, rest)`.
            let rest = VmVal(self.vm.vm_rt.heap[cur_cons.payload() as usize + 2 + 2]);
            self.vm.vm_rt.push_whole_word(family, orig, rest, bits_off, width + 1, false)?;
            *force_target = Some(rest);
            return Ok(());
        }
        // `!reading_bit`: inspect tail `v`.
        if v.tag() == TAG_NULLARY && v.payload() as u32 == wt.nil {
            self.f.charge(width as usize / 16)?;
            let packed = if width <= 64 {
                let w0 = self.vm.vm_rt.pack_bits.get(bits_off as usize).copied().unwrap_or(0);
                self.vm.vm_rt.pack_bits.truncate(bits_off as usize);
                self.vm.vm_rt.make_word_u64(family, wt, width, w0)?
            } else {
                let mut pb = std::mem::take(&mut self.vm.vm_rt.pack_bits);
                let res = self.vm.vm_rt.make_word_limbs(family, wt, width, &pb[bits_off as usize..]);
                pb.truncate(bits_off as usize);
                self.vm.vm_rt.pack_bits = pb;
                res?
            };
            if orig.tag() == TAG_THUNK {
                self.vm.vm_rt.thunks[orig.payload() as usize] = VmThunk::Done(packed);
            }
            *cur_val = Some(packed);
            return Ok(());
        }
        if let Some((f, tail_w)) = self.vm.vm_rt.word_meta(v) && f == family {
            let Some(total_w) = width.checked_add(tail_w).filter(|&w| w <= MAX_WIDTH) else {
                self.vm.vm_rt.pack_bits.truncate(bits_off as usize);
                *cur_val = Some(orig);
                return Ok(());
            };
            self.f.charge(total_w as usize / 16)?;
            let mut pb = std::mem::take(&mut self.vm.vm_rt.pack_bits);
            let base_off = bits_off as usize;
            let need = total_w.div_ceil(64) as usize;
            if pb.len() < base_off + need {
                pb.resize(base_off + need, 0);
            }
            {
                let limbs = &mut pb[base_off..base_off + need];
                let tail_d = self.vm.vm_rt.word_digits(v);
                let tail_limbs = tail_d.get(&self.vm.vm_rt.heap);
                let shift_w = (width / 64) as usize;
                let shift_b = width % 64;
                for (i, &tl) in tail_limbs.iter().enumerate() {
                    if shift_w + i < need { limbs[shift_w + i] |= tl << shift_b; }
                    if shift_b != 0 && shift_w + i + 1 < need {
                        limbs[shift_w + i + 1] |= tl >> (64 - shift_b);
                    }
                }
            }
            let res = self.vm.vm_rt.make_word_limbs(family, wt, total_w, &pb[base_off..base_off + need]);
            pb.truncate(base_off);
            self.vm.vm_rt.pack_bits = pb;
            let packed = res?;
            if orig.tag() == TAG_THUNK {
                self.vm.vm_rt.thunks[orig.payload() as usize] = VmThunk::Done(packed);
            }
            *cur_val = Some(packed);
            return Ok(());
        }
        if v.tag() == TAG_CTOR {
            let off = v.payload() as usize;
            let w0 = self.vm.vm_rt.heap[off];
            if w0 as u32 == wt.cons && (w0 >> 32) == 3 {
                let bit_arg = VmVal(self.vm.vm_rt.heap[off + 2 + 1]);
                self.vm.vm_rt.push_whole_word(family, orig, v, bits_off, width, true)?;
                *force_target = Some(bit_arg);
                return Ok(());
            }
        }
        // Partial / stuck word: leave as-is so `fire_fast_op` unfolds!
        self.vm.vm_rt.pack_bits.truncate(bits_off as usize);
        *cur_val = Some(orig);
        Ok(())
    }

    fn compute_vm_word(
        &mut self,
        id: u32,
        family: u32,
        word_op: WordOp,
        args_off: u32,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
        let arg = |rt: &VmRuntime, i: usize| VmVal(rt.cont_args[args_off as usize + i]);
        if word_op == WordOp::OfNat {
            let a0 = arg(&self.vm.vm_rt, 0);
            let Some(n) = self.vm.vm_rt.nat_as_u64(a0).and_then(|n| u32::try_from(n).ok()).filter(|&n| n <= MAX_WIDTH) else {
                return self.unfold_fast_op(id, 2, args_off, active_frame, cur_val);
            };
            self.f.charge(n as usize / 16)?;
            if n == 0 {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(self.vm.vm_rt.make_word_u64(family, wt, 0, 0)?);
                return Ok(());
            }
            let a1 = arg(&self.vm.vm_rt, 1);
            let Some((x, None)) = self.vm.vm_rt.split_nat(a1) else {
                return self.unfold_fast_op(id, 2, args_off, active_frame, cur_val);
            };
            self.vm.vm_rt.cont_args.truncate(args_off as usize);
            *cur_val = Some(self.vm.vm_rt.word_from_nat(family, wt, n, x)?);
            return Ok(());
        }
        let first_idx = word_op.wants()[0].0;
        let wa = arg(&self.vm.vm_rt, first_idx);
        let Some((_, n)) = self.vm.vm_rt.word_meta(wa) else {
            return Err(VmErr::Hard(Error::InvalidBlock));
        };
        match word_op {
            WordOp::OfNat => unreachable!(),
            WordOp::ToNat => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                let rt = &mut self.vm.vm_rt;
                *cur_val = Some(rt.make_nat_digits(rt.word_digits(wa))?);
            }
            WordOp::Get => {
                let b = if n == 0 {
                    false
                } else {
                    let idx_v = arg(&self.vm.vm_rt, 2);
                    matches!(self.vm.vm_rt.nat_as_u64(idx_v), Some(i) if i < u64::from(n) && self.vm.vm_rt.word_bit(wa, i as u32))
                };
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(VmVal::nullary(wt.bit + 1 + u32::from(b)));
            }
            WordOp::Map(table) => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                self.f.charge(n as usize / 16)?;
                *cur_val = Some(self.vm.vm_rt.map_word(family, wt, n, wa, table)?);
            }
            WordOp::Up(fill) => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                self.f.charge(n as usize / 16)?;
                *cur_val = Some(self.vm.vm_rt.up_word(family, wt, n, wa, fill)?);
            }
            WordOp::Down(top) => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                self.f.charge(n as usize / 16)?;
                *cur_val = Some(self.vm.vm_rt.down_word(family, wt, n, wa, top)?);
            }
            WordOp::Zip if n == 0 => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(self.vm.vm_rt.make_word_u64(family, wt, 0, 0)?);
            }
            WordOp::Zip => {
                let wb = arg(&self.vm.vm_rt, 3);
                self.f.charge(n as usize / 64)?;
                let rt = &self.vm.vm_rt;
                let (known, init_out) = if self.count.is_none()
                    && let Some(key) = rt.gate_key(self.db, family, arg(rt, 1))
                {
                    rt.gate_memo.get(&key).copied().unwrap_or_default()
                } else { (0, 0) };
                let missing_cases = if known == 15 { 0 } else { rt.zip_cases(wa, wb, n) & !known };
                self.launch_next_zip_case(id, family, args_off, 0, missing_cases, init_out, cur_val, force_target)?;
            }
            WordOp::Scan { .. } if n == 0 => {
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                *cur_val = Some(self.vm.vm_rt.make_word_u64(family, wt, 0, 0)?);
            }
            WordOp::Scan { out, next } => {
                let wb = arg(&self.vm.vm_rt, 2);
                let wc = arg(&self.vm.vm_rt, 3);
                self.vm.vm_rt.cont_args.truncate(args_off as usize);
                let carry_in = wc.payload() as u32 == wt.bit + 2;
                self.f.charge(n as usize / 16)?;
                *cur_val = Some(self.vm.vm_rt.scan_word(family, wt, n, wa, wb, carry_in, out, next)?);
            }
        }
        Ok(())
    }

    fn launch_next_zip_case(
        &mut self,
        id: u32,
        family: u32,
        args_off: u32,
        mut idx: u8,
        mask_cases: u8,
        out_bits: u8,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
        while idx < 4 && (mask_cases & (1 << idx)) == 0 {
            idx += 1;
        }
        if idx < 4 {
            let gate = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 1]);
            let b0 = VmVal::nullary(wt.bit + 1 + u32::from((idx & 1) != 0));
            let b1 = VmVal::nullary(wt.bit + 1 + u32::from((idx & 2) != 0));
            self.vm.vm_rt.push_zip_gate(id, family, args_off, idx, mask_cases, out_bits);
            self.vm.vm_rt.conts.push(VmCont::ApplyArg(b1));
            self.vm.vm_rt.conts.push(VmCont::ApplyArg(b0));
            *force_target = Some(gate);
            return Ok(());
        }
        // All occurring gate cases evaluated! Combine `wa` and `wb` with `out_bits` table.
        let wa = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 2]);
        let wb = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 3]);
        self.vm.vm_rt.cont_args.truncate(args_off as usize);
        let (_, n) = self.vm.vm_rt.word_meta(wa).ok_or(VmErr::Hard(Error::InvalidBlock))?;
        self.f.charge(n as usize / 64)?;
        *cur_val = Some(self.vm.vm_rt.zip_word(family, wt, n, wa, wb, out_bits)?);
        Ok(())
    }

    fn step_zip_gate(
        &mut self,
        id: u32,
        family: u32,
        args_off: u32,
        case_idx: u8,
        mask_cases: u8,
        mut out_bits: u8,
        v: VmVal,
        active_frame: &mut Option<VmFrame>,
        cur_val: &mut Option<VmVal>,
        force_target: &mut Option<VmVal>,
    ) -> VmResult<()> {
        let Some(&wt) = self.db.words.get(&family) else { return Err(VmErr::Bail) };
        let b = if v.tag() == TAG_NULLARY {
            let cid = v.payload() as u32;
            if cid == wt.bit + 1 { Some(false) } else if cid == wt.bit + 2 { Some(true) } else { None }
        } else {
            None
        };
        let Some(on) = b else {
            return self.unfold_fast_op(id, 4, args_off, active_frame, cur_val);
        };
        if self.count.is_none() {
            let gate = VmVal(self.vm.vm_rt.cont_args[args_off as usize + 1]);
            if let Some(gkey) = self.vm.vm_rt.gate_key(self.db, family, gate) {
                let entry = self.vm.vm_rt.gate_memo.entry(gkey).or_insert((0, 0));
                entry.0 |= 1 << case_idx;
                if on { entry.1 |= 1 << case_idx; } else { entry.1 &= !(1 << case_idx); }
            }
        }
        if on { out_bits |= 1 << case_idx; }
        self.launch_next_zip_case(id, family, args_off, case_idx + 1, mask_cases, out_bits, cur_val, force_target)
    }

    // ------------------------------------------------------------------------
    // Nat arithmetic on VmVal
    // ------------------------------------------------------------------------

    fn vm_nat_cmp(&mut self, a: VmVal, b: VmVal) -> VmResult<std::cmp::Ordering> {
        if let (Some(x), Some(y)) = (self.vm.vm_rt.nat_as_u64(a), self.vm.vm_rt.nat_as_u64(b)) {
            return Ok(x.cmp(&y));
        }
        let rt = &self.vm.vm_rt;
        let (x, y) = (rt.nat_digits(a), rt.nat_digits(b));
        let (la, lb) = (x.get(&rt.heap), y.get(&rt.heap));
        self.f.charge(la.len() + lb.len())?;
        Ok(crate::nat::cmp(la, lb))
    }

    fn vm_nat_add(&mut self, a: VmVal, b: VmVal) -> VmResult<VmVal> {
        if let (Some(x), Some(y)) = (self.vm.vm_rt.nat_as_u64(a), self.vm.vm_rt.nat_as_u64(b)) {
            let s = u128::from(x) + u128::from(y);
            if s > u128::from(u64::MAX) { self.f.charge(2)?; }
            return self.vm.vm_rt.make_nat_u128(s);
        }
        let rt = &self.vm.vm_rt;
        let (x, y) = (rt.nat_digits(a), rt.nat_digits(b));
        let (la, lb) = (x.get(&rt.heap), y.get(&rt.heap));
        if la.len() + lb.len() > (1 << 14) + 1 { return Err(VmErr::Hard(Error::Overflow)); }
        self.f.charge(la.len() + lb.len())?;
        self.vm.vm_rt.make_nat_limbs(&crate::nat::add(la, lb))
    }

    fn vm_nat_sub_one(&mut self, a: VmVal) -> VmResult<VmVal> {
        if let Some(x) = self.vm.vm_rt.nat_as_u64(a) {
            return x.checked_sub(1).ok_or(VmErr::Hard(Error::InvalidBlock)).and_then(|v| self.vm.vm_rt.make_nat_u64(v));
        }
        self.vm_nat_sub(a, VmVal::nat_small(1))
    }

    fn vm_nat_sub(&mut self, a: VmVal, b: VmVal) -> VmResult<VmVal> {
        if let (Some(x), Some(y)) = (self.vm.vm_rt.nat_as_u64(a), self.vm.vm_rt.nat_as_u64(b)) {
            return x.checked_sub(y).ok_or(VmErr::Hard(Error::InvalidBlock)).and_then(|v| self.vm.vm_rt.make_nat_u64(v));
        }
        let rt = &self.vm.vm_rt;
        let (x, y) = (rt.nat_digits(a), rt.nat_digits(b));
        let (la, lb) = (x.get(&rt.heap), y.get(&rt.heap));
        self.f.charge(la.len() + lb.len())?;
        let d = crate::nat::sub(la, lb).ok_or(VmErr::Hard(Error::InvalidBlock))?;
        self.vm.vm_rt.make_nat_limbs(&d)
    }

    fn vm_nat_mul(&mut self, a: VmVal, b: VmVal) -> VmResult<VmVal> {
        if let (Some(x), Some(y)) = (self.vm.vm_rt.nat_as_u64(a), self.vm.vm_rt.nat_as_u64(b)) {
            let p = u128::from(x) * u128::from(y);
            if p > u128::from(u64::MAX) { self.f.tick()?; }
            return self.vm.vm_rt.make_nat_u128(p);
        }
        let rt = &self.vm.vm_rt;
        let (x, y) = (rt.nat_digits(a), rt.nat_digits(b));
        let (la, lb) = (x.get(&rt.heap), y.get(&rt.heap));
        if la.len() + lb.len() > (1 << 14) + 1 { return Err(VmErr::Hard(Error::Overflow)); }
        self.f.charge(la.len() * lb.len())?;
        self.vm.vm_rt.make_nat_limbs(&crate::nat::mul(la, lb))
    }

    fn vm_nat_divmod(&mut self, a: VmVal, b: VmVal) -> VmResult<(VmVal, VmVal)> {
        if let (Some(x), Some(y)) = (self.vm.vm_rt.nat_as_u64(a), self.vm.vm_rt.nat_as_u64(b)) && y != 0 {
            return Ok((self.vm.vm_rt.make_nat_u64(x / y)?, self.vm.vm_rt.make_nat_u64(x % y)?));
        }
        if let Some(&res) = self.vm.vm_rt.divmod_memo.get(&(a.0, b.0)) {
            return Ok(res);
        }
        let rt = &self.vm.vm_rt;
        let (x, y) = (rt.nat_digits(a), rt.nat_digits(b));
        let (la, lb) = (x.get(&rt.heap), y.get(&rt.heap));
        self.f.charge(la.len() * lb.len())?;
        if lb.len() > 1 { self.f.charge(3 * la.len() * lb.len())?; }
        let (q, r) = crate::nat::divide(la, lb).ok_or(VmErr::Hard(Error::InvalidBlock))?;
        let res = (self.vm.vm_rt.make_nat_limbs(&q)?, self.vm.vm_rt.make_nat_limbs(&r)?);
        if self.vm.vm_rt.divmod_memo.len() < MAX_DIVMOD_MEMO {
            self.vm.vm_rt.divmod_memo.insert((a.0, b.0), res);
        }
        Ok(res)
    }

    fn vm_nat_pow(&mut self, a: VmVal, n: VmVal) -> VmResult<VmVal> {
        if let Some(0 | 1) = self.vm.vm_rt.nat_as_u64(a) { return Ok(a); }
        let Some(mut exp) = self.vm.vm_rt.nat_as_u64(n) else {
            return Err(VmErr::Hard(Error::Overflow));
        };
        if self.vm.vm_rt.nat_as_u64(a) == Some(2) {
            if exp < 64 { return self.vm.vm_rt.make_nat_u64(1u64 << exp); }
            if exp < 128 {
                self.f.charge(2)?;
                return self.vm.vm_rt.make_nat_u128(1u128 << exp);
            }
            let Some(words) = (exp / 64).checked_add(1).and_then(|w| usize::try_from(w).ok()).filter(|&w| w <= (1 << 14)) else {
                return Err(VmErr::Hard(Error::Overflow));
            };
            self.f.charge(words)?;
            let mut out = vec![0u64; words];
            out[words - 1] = 1u64 << (exp % 64);
            return self.vm.vm_rt.make_nat_limbs(&out);
        }
        let (mut sq, mut out) = (a, VmVal::nat_small(1));
        loop {
            if exp & 1 == 1 { out = self.vm_nat_mul(out, sq)?; }
            exp >>= 1;
            if exp == 0 { return Ok(out); }
            sq = self.vm_nat_mul(sq, sq)?;
        }
    }

    fn vm_nat_sum(&mut self, n: VmVal, base: VmVal) -> VmResult<VmVal> {
        let resolved = match base.tag() {
            TAG_THUNK => match self.vm.vm_rt.thunks[base.payload() as usize] {
                VmThunk::Done(v) => Some(v),
                _ => None,
            },
            TAG_NBE => None,
            _ => Some(base),
        };
        if let Some(bv) = resolved && let Some((m, rest)) = self.vm.vm_rt.split_nat(bv) {
            let s = self.vm_nat_add(n, m)?;
            return match rest {
                None => Ok(s),
                Some(r) => self.vm.vm_rt.make_plus(s, r),
            };
        }
        self.vm.vm_rt.make_plus(n, base)
    }

    fn vm_nat_join(&mut self, n: VmVal, rest: Option<VmVal>) -> VmResult<VmVal> {
        match rest {
            Some(r) if self.vm.vm_rt.nat_is_zero(n) => Ok(r),
            Some(r) => self.vm.vm_rt.make_plus(n, r),
            None => Ok(n),
        }
    }

    // ------------------------------------------------------------------------
    // Readback from VmVal / VmThunk -> NbE V / T (iterative, DAG-sharing)
    // ------------------------------------------------------------------------

    fn readback_val(&mut self, root: VmVal, memo: &mut HashMap<u32, T>) -> VmResult<V> {
        enum RbTask {
            Val(VmVal),
            Thunk(VmVal),
            Finish(RbFinish),
        }
        enum RbFinish {
            Settle(Option<u32>),
            SettleVal(u64),
            CacheVal(u64),
            AppObj { id: u32, ls: Ls, argc: u32 },
            Pair,
            Plus(Num),
            NodeApp,
            Node { tag: Tag, arity: u8 },
            Closure { unit: u32, chunk: u16, ls: Ls, cap_count: u16, applied: u16 },
            Bind { tag: Tag, unit: u32, chunk: u16, ls: Ls, cap_len: u16 },
            ThunkChunk { idx: u32, unit: u32, chunk: u16, ls: Ls, cap_len: u16 },
            ThunkLazyAst { idx: u32, unit: u32, spec: u16, ls: Ls, cap_len: u16 },
            ThunkElimNat(u32),
            ThunkRecIh { idx: u32, ctor_id: u32, field_idx: u16, rec_ls: Ls, pref_len: u16, fields_len: u16 },
            ThunkApp(u32),
            ThunkProjPair { idx: u32, is_snd: bool },
        }

        let mut tasks: Vec<RbTask> = vec![RbTask::Val(root)];
        let mut v_stack: Vec<V> = Vec::new();
        let mut t_stack: Vec<T> = Vec::new();

        while let Some(task) = tasks.pop() {
            if tasks.len() > MAX_VM_CONTS {
                return Err(VmErr::Hard(Error::Depth));
            }
            match task {
                RbTask::Val(mut v) => {
                    while v.tag() == TAG_THUNK {
                        let idx = v.payload() as usize;
                        match self.vm.vm_rt.thunks[idx] {
                            VmThunk::Done(inner) => v = inner,
                            _ => return Err(VmErr::Bail),
                        }
                    }
                    let tag = v.tag();
                    let is_heap = matches!(
                        tag,
                        TAG_NAT_BIG | TAG_WORD64 | TAG_WORD_BIG | TAG_CTOR | TAG_PAP
                            | TAG_PAIR | TAG_PLUS | TAG_NODE | TAG_CLOSURE | TAG_BIND
                    );
                    if is_heap && let Some(&cached_v) = self.vm.vm_rt.val_rb_v.get(&v.0) {
                        v_stack.push(cached_v);
                        continue;
                    }
                    match tag {
                        TAG_NAT_SMALL => v_stack.push(self.vm.value(Val::Lit(Num::Small(v.payload())))?),
                        TAG_NAT_BIG => {
                            let num = match self.vm.vm_rt.nat_digits(v) {
                                Digits::One(w) => Num::Small(w),
                                Digits::Stored(off) => self.vm.number_from_vm_heap(off)?,
                                Digits::Slice(xs) => self.vm.number_slice(xs)?,
                            };
                            let nb = self.vm.value(Val::Lit(num))?;
                            self.vm.vm_rt.val_rb_v.insert(v.0, nb);
                            v_stack.push(nb);
                        }
                        TAG_WORD_INLINE | TAG_WORD64 | TAG_WORD_BIG => {
                            let (family, width) = self.vm.vm_rt.word_meta(v).ok_or(VmErr::Hard(Error::InvalidBlock))?;
                            let bits = match self.vm.vm_rt.word_digits(v) {
                                Digits::One(w) => Num::Small(w),
                                Digits::Stored(off) => self.vm.number_from_vm_heap(off)?,
                                Digits::Slice(xs) => self.vm.number_slice(xs)?,
                            };
                            let nb = self.vm.value(Val::Word(Word { family, width, bits }))?;
                            if is_heap { self.vm.vm_rt.val_rb_v.insert(v.0, nb); }
                            v_stack.push(nb);
                        }
                        TAG_NULLARY => {
                            let id = v.payload() as u32;
                            if self.db.prefix.get(id as usize).is_some_and(|e| e.body.is_some()) {
                                return Err(VmErr::Bail);
                            }
                            v_stack.push(self.vm.value(Val::Const(id, 0))?);
                        }
                        TAG_ATOM => {
                            let p = v.payload();
                            let tag_u = (p >> 32) as usize;
                            let tag = Tag::ALL.get(tag_u).copied().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                            let nb = if tag == Var {
                                self.vm.value(Val::Var(p as u32))?
                            } else {
                                self.vm.value(Val::Atom(tag, LevelId(p as u32)))?
                            };
                            v_stack.push(nb);
                        }
                        TAG_CTOR | TAG_PAP => {
                            let off = v.payload() as usize;
                            let w0 = self.vm.vm_rt.heap[off];
                            let id = w0 as u32;
                            if tag == TAG_PAP
                                && self.db.prefix.get(id as usize).is_some_and(|e| e.body.is_some())
                            {
                                return Err(VmErr::Bail);
                            }
                            let argc = (w0 >> 32) as u32;
                            let ls = self.vm.vm_rt.heap[off + 1] as u32;
                            tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                            tasks.push(RbTask::Finish(RbFinish::AppObj { id, ls, argc }));
                            for i in (0..argc as usize).rev() {
                                tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[off + 2 + i])));
                            }
                        }
                        TAG_PAIR => {
                            let off = v.payload() as usize;
                            let ty = VmVal(self.vm.vm_rt.heap[off]);
                            let a = VmVal(self.vm.vm_rt.heap[off + 1]);
                            let b = VmVal(self.vm.vm_rt.heap[off + 2]);
                            tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                            tasks.push(RbTask::Finish(RbFinish::Pair));
                            tasks.push(RbTask::Thunk(b));
                            tasks.push(RbTask::Thunk(a));
                            tasks.push(RbTask::Thunk(ty));
                        }
                        TAG_PLUS => {
                            let off = v.payload() as usize;
                            let nv = VmVal(self.vm.vm_rt.heap[off]);
                            let rv_raw = self.vm.vm_rt.heap[off + 1];
                            let num = match self.vm.vm_rt.nat_digits(nv) {
                                Digits::One(k) => Num::Small(k),
                                Digits::Stored(off) => self.vm.number_from_vm_heap(off)?,
                                Digits::Slice(xs) => self.vm.number_slice(xs)?,
                            };
                            if rv_raw == PLUS_EXACT {
                                let lit = self.vm.value(Val::Lit(num))?;
                                self.vm.vm_rt.val_rb_v.insert(v.0, lit);
                                v_stack.push(lit);
                            } else {
                                tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                                tasks.push(RbTask::Finish(RbFinish::Plus(num)));
                                tasks.push(RbTask::Thunk(VmVal(rv_raw)));
                            }
                        }
                        TAG_NODE => {
                            let off = v.payload() as usize;
                            let w0 = self.vm.vm_rt.heap[off];
                            let ntag = Tag::ALL.get((w0 as u32) as usize).copied().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                            tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                            if ntag == App {
                                let fv = VmVal(self.vm.vm_rt.heap[off + 1]);
                                let xv = VmVal(self.vm.vm_rt.heap[off + 2]);
                                tasks.push(RbTask::Finish(RbFinish::NodeApp));
                                tasks.push(RbTask::Thunk(xv));
                                tasks.push(RbTask::Val(fv));
                            } else {
                                let arity = (w0 >> 32) as u8;
                                tasks.push(RbTask::Finish(RbFinish::Node { tag: ntag, arity }));
                                for i in (0..usize::from(arity)).rev() {
                                    tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[off + 1 + i])));
                                }
                            }
                        }
                        TAG_CLOSURE => {
                            let (unit, chunk, ls, applied, env) = v.closure(&self.vm.vm_rt.heap);
                            let (is_lam_body, cap_count, real_cap_count) = {
                                let ch = &self.vm.vm_rt.units[unit as usize].chunks[chunk as usize];
                                (ch.is_lam_body, ch.cap_count, ch.cap_db.len() as u16)
                            };
                            if is_lam_body {
                                return Err(VmErr::Bail);
                            }
                            tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                            tasks.push(RbTask::Finish(RbFinish::Closure {
                                unit,
                                chunk,
                                ls,
                                cap_count: real_cap_count,
                                applied,
                            }));
                            let values = &self.vm.vm_rt.heap[env];
                            for &a in values[usize::from(cap_count)..].iter().rev() {
                                tasks.push(RbTask::Thunk(VmVal(a)));
                            }
                            for &c in values[..usize::from(real_cap_count)].iter().rev() {
                                tasks.push(RbTask::Thunk(VmVal(c)));
                            }
                        }
                        TAG_BIND => {
                            let off = v.payload() as usize;
                            let w0 = self.vm.vm_rt.heap[off];
                            let w1 = self.vm.vm_rt.heap[off + 1];
                            let btag = Tag::ALL.get((w0 as u32) as usize).copied().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                            let unit = (w0 >> 32) as u32;
                            let chunk = w1 as u16;
                            let ls = (w1 >> 32) as u32;
                            let dom_vm = VmVal(self.vm.vm_rt.heap[off + 2]);
                            let cap_len = self.vm.vm_rt.heap[off + 3] as u16;
                            tasks.push(RbTask::Finish(RbFinish::CacheVal(v.0)));
                            tasks.push(RbTask::Finish(RbFinish::Bind { tag: btag, unit, chunk, ls, cap_len }));
                            tasks.push(RbTask::Thunk(dom_vm));
                            for i in (0..usize::from(cap_len)).rev() {
                                tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[off + 4 + i])));
                            }
                        }
                        TAG_NBE => {
                            let t = T(v.payload() as u32);
                            let nb = if let Some(known) = self.vm.known(t) {
                                known
                            } else {
                                match self.vm.thunk_src(t) {
                                    Src::Term(e, env) => {
                                        let n = self.db.node(e);
                                        if matches!(n.tag, Pi | Sigma | Lam) {
                                            let dom = self.delay(E(n.operands[0]), env)?;
                                            self.vm.value(Val::Bind { tag: n.tag, dom, body: E(n.operands[1]), env })?
                                        } else {
                                            return Err(VmErr::Bail);
                                        }
                                    }
                                    _ => return Err(VmErr::Bail),
                                }
                            };
                            v_stack.push(nb);
                        }
                        _ => return Err(VmErr::Hard(Error::InvalidBlock)),
                    }
                }
                RbTask::Thunk(v) => {
                    match v.tag() {
                        TAG_NBE => t_stack.push(T(v.payload() as u32)),
                        TAG_THUNK => {
                            let idx = v.payload() as u32;
                            if let Some(&t) = memo.get(&idx)
                                && (!matches!(self.vm.vm_rt.thunks[idx as usize], VmThunk::Done(_))
                                    || self.vm.known(t).is_some())
                            {
                                t_stack.push(t);
                                continue;
                            }
                            match self.vm.vm_rt.thunks[idx as usize] {
                                VmThunk::Done(val) => {
                                    tasks.push(RbTask::Finish(RbFinish::Settle(Some(idx))));
                                    tasks.push(RbTask::Val(val));
                                }
                                VmThunk::Ast { expr, ls } => {
                                    let t = self.delay(expr, self.vm.root(ls))?;
                                    memo.insert(idx, t);
                                    self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                                    t_stack.push(t);
                                }
                                VmThunk::OpenAst { expr, env } => {
                                    let t = self.delay(expr, env)?;
                                    memo.insert(idx, t);
                                    t_stack.push(t);
                                }
                                VmThunk::Chunk { unit, chunk, ls, cap_off, .. } => {
                                    let real_cap_len = self.vm.vm_rt.units[unit as usize].chunks[chunk as usize].cap_db.len() as u16;
                                    tasks.push(RbTask::Finish(RbFinish::ThunkChunk {
                                        idx,
                                        unit,
                                        chunk,
                                        ls,
                                        cap_len: real_cap_len,
                                    }));
                                    for i in (0..usize::from(real_cap_len)).rev() {
                                        tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[cap_off as usize + i])));
                                    }
                                }
                                VmThunk::LazyAst { unit, spec, ls, cap_off } => {
                                    let cap_len = self.vm.vm_rt.units[unit as usize].lazy_specs[spec as usize].cap_db.len() as u16;
                                    tasks.push(RbTask::Finish(RbFinish::ThunkLazyAst {
                                        idx,
                                        unit,
                                        spec,
                                        ls,
                                        cap_len,
                                    }));
                                    for i in (0..usize::from(cap_len)).rev() {
                                        tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[cap_off as usize + i])));
                                    }
                                }
                                VmThunk::ElimNat { off, .. } => {
                                    let h = off as usize;
                                    let motive = VmVal(self.vm.vm_rt.heap[h]);
                                    let base = VmVal(self.vm.vm_rt.heap[h + 1]);
                                    let step = VmVal(self.vm.vm_rt.heap[h + 2]);
                                    let pred = VmVal(self.vm.vm_rt.heap[h + 3]);
                                    tasks.push(RbTask::Finish(RbFinish::ThunkElimNat(idx)));
                                    tasks.push(RbTask::Thunk(pred));
                                    tasks.push(RbTask::Thunk(step));
                                    tasks.push(RbTask::Thunk(base));
                                    tasks.push(RbTask::Thunk(motive));
                                }
                                VmThunk::RecIh { rec_env, ctor, params, field_idx, .. } => {
                                    let off = ctor.payload() as usize;
                                    let header = self.vm.vm_rt.heap[off];
                                    let ctor_id = header as u32;
                                    let fields_len = ((header >> 32) as usize - usize::from(params)) as u16;
                                    let fields_off = off + 2 + usize::from(params);
                                    let env_off = rec_env as usize;
                                    let w1 = self.vm.vm_rt.heap[env_off + 1];
                                    let rec_ls = w1 as u32;
                                    let pref_len = (w1 >> 32) as u16;
                                    tasks.push(RbTask::Finish(RbFinish::ThunkRecIh {
                                        idx, ctor_id, field_idx, rec_ls, pref_len, fields_len,
                                    }));
                                    for k in (0..usize::from(fields_len)).rev() {
                                        tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[fields_off + k])));
                                    }
                                    for k in (0..usize::from(pref_len)).rev() {
                                        tasks.push(RbTask::Thunk(VmVal(self.vm.vm_rt.heap[env_off + 2 + k])));
                                    }
                                }
                                VmThunk::App { f, x } => {
                                    tasks.push(RbTask::Finish(RbFinish::ThunkApp(idx)));
                                    tasks.push(RbTask::Thunk(x));
                                    tasks.push(RbTask::Thunk(f));
                                }
                                VmThunk::ProjPair { p, is_snd } => {
                                    tasks.push(RbTask::Finish(RbFinish::ThunkProjPair { idx, is_snd }));
                                    tasks.push(RbTask::Thunk(p));
                                }
                                VmThunk::BlackHole => return Err(VmErr::Hard(Error::Depth)),
                            }
                        }
                        _ => {
                            if let Some(&t) = self.vm.vm_rt.val_rb_t.get(&v.0) {
                                t_stack.push(t);
                            } else {
                                tasks.push(RbTask::Finish(RbFinish::SettleVal(v.0)));
                                tasks.push(RbTask::Val(v));
                            }
                        }
                    }
                }
                RbTask::Finish(fin) => match fin {
                    RbFinish::Settle(idx) => {
                        let nb = v_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let t = self.vm.settled(nb)?;
                        if let Some(i) = idx { memo.insert(i, t); }
                        t_stack.push(t);
                    }
                    RbFinish::SettleVal(raw) => {
                        let nb = v_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let t = self.vm.settled(nb)?;
                        if self.vm.vm_rt.val_rb_t.len() < (1 << 18) {
                            self.vm.vm_rt.val_rb_t.insert(raw, t);
                        }
                        t_stack.push(t);
                    }
                    RbFinish::CacheVal(raw) => {
                        if let Some(&nb) = v_stack.last() {
                            self.vm.vm_rt.val_rb_v.insert(raw, nb);
                        }
                    }
                    RbFinish::AppObj { id, ls, argc } => {
                        let base = t_stack.len() - argc as usize;
                        let head = self.vm.value(Val::Const(id, ls))?;
                        let mut app = head;
                        for (i, &t) in t_stack[base..].iter().enumerate() {
                            app = self.vm.value(Val::App { f: app, x: t, head, n: i as u32 + 1 })?;
                        }
                        t_stack.truncate(base);
                        v_stack.push(app);
                    }
                    RbFinish::Pair => {
                        let base = t_stack.len() - 3;
                        let row = [t_stack[base], t_stack[base + 1], t_stack[base + 2], value::NONE];
                        t_stack.truncate(base);
                        v_stack.push(self.vm.value(Val::Node(Pair, row))?);
                    }
                    RbFinish::Plus(num) => {
                        let rest = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        v_stack.push(self.vm.value(Val::Plus(num, rest))?);
                    }
                    RbFinish::NodeApp => {
                        let f_nb = v_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let x_t = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let (head, n) = match self.vm.val(f_nb) {
                            Val::App { head, n, .. } => (head, n + 1),
                            _ => (f_nb, 1),
                        };
                        v_stack.push(self.vm.value(Val::App { f: f_nb, x: x_t, head, n })?);
                    }
                    RbFinish::Node { tag, arity } => {
                        let n = usize::from(arity);
                        let base = t_stack.len() - n;
                        let mut row = [value::NONE; 4];
                        row[..n].copy_from_slice(&t_stack[base..]);
                        t_stack.truncate(base);
                        v_stack.push(self.vm.value(Val::Node(tag, row))?);
                    }
                    RbFinish::Closure { unit, chunk, ls, cap_count, applied } => {
                        let cc = usize::from(cap_count);
                        let ap = usize::from(applied);
                        let base = t_stack.len() - (cc + ap);
                        let unit_arc = self.vm.vm_rt.units[unit as usize].clone();
                        let ch = &unit_arc.chunks[chunk as usize];
                        let mut env = self.build_readback_env_ts(ls, ch.orig_loose, &ch.cap_db, &t_stack[base..base + cc])?;
                        let mut cur = ch.orig_expr;
                        for &t in &t_stack[base + cc..base + cc + ap] {
                            env = self.vm.extend(env, t)?;
                            cur = E(self.db.node(cur).operands[1]);
                        }
                        t_stack.truncate(base);
                        let cn = self.db.node(cur);
                        debug_assert_eq!(cn.tag, Lam);
                        let dom = self.delay(E(cn.operands[0]), env)?;
                        v_stack.push(self.vm.value(Val::Bind { tag: Lam, dom, body: E(cn.operands[1]), env })?);
                    }
                    RbFinish::Bind { tag, unit, chunk, ls, cap_len } => {
                        let dom = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let cl = usize::from(cap_len);
                        let base = t_stack.len() - cl;
                        let unit_arc = self.vm.vm_rt.units[unit as usize].clone();
                        let ch = &unit_arc.chunks[chunk as usize];
                        let env = self.build_readback_env_ts(ls, ch.orig_loose, &ch.cap_db, &t_stack[base..])?;
                        t_stack.truncate(base);
                        let body = E(self.db.node(ch.orig_expr).operands[1]);
                        v_stack.push(self.vm.value(Val::Bind { tag, dom, body, env })?);
                    }
                    RbFinish::ThunkChunk { idx, unit, chunk, ls, cap_len } => {
                        let cl = usize::from(cap_len);
                        let base = t_stack.len() - cl;
                        let unit_arc = self.vm.vm_rt.units[unit as usize].clone();
                        let ch = &unit_arc.chunks[chunk as usize];
                        let env = self.build_readback_env_ts(ls, ch.orig_loose, &ch.cap_db, &t_stack[base..])?;
                        t_stack.truncate(base);
                        let t = self.delay(ch.orig_expr, env)?;
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                    RbFinish::ThunkLazyAst { idx, unit, spec, ls, cap_len } => {
                        let cl = usize::from(cap_len);
                        let base = t_stack.len() - cl;
                        let unit_arc = self.vm.vm_rt.units[unit as usize].clone();
                        let sp = &unit_arc.lazy_specs[spec as usize];
                        let env = self.build_readback_env_ts(ls, sp.orig_loose, &sp.cap_db, &t_stack[base..])?;
                        t_stack.truncate(base);
                        let t = self.delay(sp.expr, env)?;
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                    RbFinish::ThunkElimNat(idx) => {
                        let base = t_stack.len() - 4;
                        let t = self.vm.node(ElimNat, &t_stack[base..base + 4])?;
                        t_stack.truncate(base);
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                    RbFinish::ThunkRecIh { idx, ctor_id, field_idx, rec_ls, pref_len, fields_len } => {
                        let pf = usize::from(pref_len);
                        let fl = usize::from(fields_len);
                        let base = t_stack.len() - (pf + fl);
                        let templates = self.templates(ctor_id)?;
                        let Some(tmpl) = templates.get(usize::from(field_idx)).copied().flatten() else {
                            return Err(VmErr::Hard(Error::InvalidBlock));
                        };
                        let env = self.telescope(rec_ls, &t_stack[base..base + pf])?;
                        let env = t_stack[base + pf..base + pf + fl].iter().try_fold(env, |env, &x| self.vm.extend(env, x))?;
                        t_stack.truncate(base);
                        let t = self.delay(tmpl, env)?;
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                    RbFinish::ThunkApp(idx) => {
                        let xt = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let ft = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let t = self.vm.apply(ft, xt)?;
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                    RbFinish::ThunkProjPair { idx, is_snd } => {
                        let pt = t_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))?;
                        let t = self.vm.node(if is_snd { Snd } else { Fst }, &[pt])?;
                        memo.insert(idx, t);
                        self.vm.vm_rt.t_to_vm.entry(t).or_insert(VmVal::thunk(idx));
                        t_stack.push(t);
                    }
                },
            }
        }
        v_stack.pop().ok_or(VmErr::Hard(Error::InvalidBlock))
    }

    /// Reconstruct an NbE environment `env` of length `orig_loose` under `ls`
    /// where captured de Bruijn indices `cap_db[i]` map to `cap_ts[i]`, and any
    /// unmentioned gaps get a dummy closed thunk (never accessed by `orig_expr`).
    fn build_readback_env_ts(
        &mut self,
        ls: Ls,
        orig_loose: u32,
        cap_db: &[u16],
        cap_ts: &[T],
    ) -> VmResult<N> {
        let mut env = self.vm.root(ls);
        if orig_loose == 0 { return Ok(env); }
        let mut by_db = vec![None; orig_loose as usize];
        for (&db_i, &t) in cap_db.iter().zip(cap_ts) {
            by_db[usize::from(db_i)] = Some(t);
        }
        let dummy = self.vm.done(Val::Atom(Zero, LevelId(0)))?;
        // Outermost (`orig_loose - 1`) first, innermost (`0`) last.
        for db_i in (0..orig_loose as usize).rev() {
            let t = by_db[db_i].unwrap_or(dummy);
            env = self.vm.extend(env, t)?;
        }
        Ok(env)
    }

    /// Differential verification under `Arena::doubts`: re-evaluate `src` in NbE
    /// and assert `same_result(v_vm, v_nbe)` matches.
    #[cold]
    fn vm_recheck(&mut self, _t: T, src: Src, total_nat: bool, v_vm: V) {
        let vm_head = match self.vm.val(v_vm) {
            Val::App { head, .. } => self.vm.val(head),
            other => other,
        };
        if let Val::Const(id, _) = vm_head {
            assert!(
                self.db.prefix.get(id as usize).is_none_or(|e| e.body.is_none()),
                "VM returned unreduced transparent Def {id} as WHNF head"
            );
        }
        let limits = std::mem::replace(&mut self.f, Fuel::new(1 << 28));
        let (count, open, trying) = (self.count.take(), self.open.take(), std::mem::take(&mut self.trying));
        let saved_unary = (self.db.unary_nat_steps, self.db.unary_nat_max_lit);
        self.vm.in_vm_recheck = true;
        let mut same = std::mem::take(&mut self.vm.recheck_same);
        let mut same_vals = std::mem::take(&mut self.vm.recheck_same_vals);
        let mut v_nbe_out = None;
        let check = self.vm.fresh_thunk_from_src(src).and_then(|fresh_t| {
            let v_nbe = if total_nat { self.force_nat(fresh_t)? } else { self.force(fresh_t)? };
            v_nbe_out = Some(v_nbe);
            self.same_result(v_vm, v_nbe, &mut same, &mut same_vals)
        });
        self.vm.recheck_same = same;
        self.vm.recheck_same_vals = same_vals;
        self.vm.in_vm_recheck = false;
        if self.vm.spelled_truncated {
            self.vm.spelled.clear();
            self.vm.spelled_truncated = false;
        }
        (self.f, self.count, self.open, self.trying) = (limits, count, open, trying);
        (self.db.unary_nat_steps, self.db.unary_nat_max_lit) = saved_unary;
        match check {
            Err(Error::Fuel | Error::Depth | Error::Overflow) => {
                if let Some(d) = &mut self.db.doubts { d.unfinished += 1; }
            }
            Ok(true) => {
                if let Some(d) = &mut self.db.doubts { d.vm_checks += 1; }
            }
            other => {
                let vm_val = self.vm.val(v_vm);
                let nbe_val = v_nbe_out.map(|v| self.vm.val(v));
                panic!(
                    "VM result disagrees with NbE: check={other:?} decl={} total_nat={total_nat} whole={} vm_val={vm_val:?} nbe_val={nbe_val:?}",
                    self.db.prefix.len(),
                    self.vm.whole,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Run the compiled code directly. Falling back to the ordinary
    // evaluator could hide a bad capture by still giving the right answer.
    fn run_nat(call: &k1::Expr, limits: (usize, usize), gas: u64) -> (Option<u64>, u64, usize) {
        let mut db = Arena::new(true);
        db.doubts = Some(Default::default());
        let e = db.import(call).unwrap();
        let code = Compiler::compile_root(&db, e).ok().unwrap();
        assert_eq!((code.chunks[0].cap_count, code.chunks[0].arity), (0, 0));
        let mut c = db.checker(0, Fuel::new(gas));
        let t = c.delay(e, c.vm.env()).unwrap();
        let unit = c.vm.vm_rt.push_anon_unit(Arc::new(code)).ok().unwrap();
        let root = c.vm.vm_rt.alloc_thunk(VmThunk::Chunk {
            unit, chunk: 0, ls: 0, cap_off: 0, cap_len: 0,
        }).ok().unwrap();
        let result = match c.vm_eval_root(root, true, limits) {
            Ok(v) => v,
            Err(VmErr::Hard(Error::Fuel)) => return (None, c.f.remaining(), 0),
            _ => panic!("unexpected VM exit"),
        };
        let fuel = c.f.remaining();
        let steps = c.vm.vm_rt.tail_steps;
        let v = c.readback_val(result, &mut Default::default()).ok().unwrap();
        let Val::Lit(Num::Small(n)) = c.vm.val(v) else { panic!("expected a small number") };
        c.vm_recheck(t, c.vm.thunk_src(t), true, v);
        assert_eq!(c.db.doubts.as_ref().unwrap().vm_checks, 1);
        (Some(n), fuel, steps)
    }

    #[test]
    fn the_argument_of_a_tail_call_can_use_the_hypothesis_again() {
        use k1::Node::*;
        let n = Nat.expr();
        let delay = |b| Lam(n.clone(), b).expr();
        let state = Pi(n.clone(), n.clone()).expr();
        // F(k+1, a) = F(k, F(k, a+1)). The inner call needs the real F(k).
        let arg = App(Var(1).expr(), Succ(Var(0).expr()).expr()).expr();
        let step = delay(Lam(state.clone(), delay(App(Var(1).expr(), arg).expr())).expr());
        let fold = ElimNat(delay(state), delay(Var(0).expr()), step, NatLit(8).expr()).expr();
        let call = App(fold, NatLit(1).expr()).expr();
        let limits = (PERSIST_HEAP_WATERMARK, PERSIST_THUNK_WATERMARK);
        let (answer, _, steps) = run_nat(&call, limits, 1_000_000);
        assert_eq!(steps, 0);
        assert_eq!(answer, Some(256));
        assert_eq!(k1::Env::default().def_eq(0, &call, &NatLit(256).expr(), 1_000_000), Ok(true));
    }

    #[test]
    fn tail_calls_spend_the_same_fuel_with_tiny_collection_thresholds() {
        use k1::Node::*;
        let n = Nat.expr();
        let delay = |b| Lam(n.clone(), b).expr();
        let plus = |a, b| ElimNat(delay(n.clone()), b, delay(delay(Succ(Var(0).expr()).expr())), a).expr();
        let state = Pi(n.clone(), n.clone()).expr();
        let arg = plus(Var(2).expr(), Var(0).expr());
        let step = delay(Lam(state.clone(), delay(App(Var(1).expr(), arg).expr())).expr());
        let fold = ElimNat(delay(state), delay(Var(0).expr()), step, NatLit(8).expr()).expr();
        let call = App(fold, NatLit(3).expr()).expr();
        let run = |limits, gas| run_nat(&call, limits, gas);
        let usual = (PERSIST_HEAP_WATERMARK, PERSIST_THUNK_WATERMARK);
        let tiny = (32, 4);
        let (answer, left, steps) = run(usual, 1_000_000);
        assert_eq!(answer, Some(31));
        assert_eq!(steps, 8);
        assert_eq!(run(tiny, 1_000_000).2, 0);
        let need = 1_000_000 - left;
        for gas in [10, 20, need - 1, need, need + 1, 1_000_000] {
            let (answer, rest, _) = run(usual, gas);
            let (other, rest_of_other, _) = run(tiny, gas);
            assert_eq!((answer, rest), (other, rest_of_other));
            assert_eq!(answer.is_some(), gas >= need);
        }
    }

    #[test]
    fn queried_spines_built_by_nbe_keep_their_environment() {
        use k1::Node::*;
        for n in [3, 4] {
            let ctx = [Nat.expr(), Nat.expr()];
            let f = (0..n).fold(Var(n + 1).expr(), |body, _| Lam(Nat.expr(), body).expr());
            let arg = NatLit(7).expr();
            let call = f.clone().apps((0..n).map(|_| arg.clone()));
            let expected = k1::Env::default().whnf_in(0, &ctx, &call, 100_000).unwrap();
            assert_eq!(expected, Var(1).expr());
            let mut db = Arena::new(true);
            db.doubts = Some(Default::default());
            let (f, arg) = (db.import(&f).unwrap(), db.import(&arg).unwrap());
            let mut c = db.checker(0, Fuel::new(100_000));
            c.enter(&ctx).unwrap();
            let mut t = c.delay(f, c.vm.env()).unwrap();
            let a = c.delay(arg, c.vm.env()).unwrap();
            for _ in 0..n { t = c.vm.apply(t, a).unwrap(); }
            assert_eq!(c.open_redex(t), n == 3);
            let head = c.force(t).unwrap();
            let quoted = c.quote(head).unwrap();
            assert_eq!(c.db.export(quoted).unwrap(), expected);
            assert_eq!(c.db.doubts.unwrap().unfinished, 0);
        }
    }

    #[test]
    fn a_branch_has_slots_for_fields_and_captures_only() {
        let scope = ChunkScope {
            skipped_ihs: 2,
            arity: 3,
            cap_count: 2,
            cap_map: [(8, 0), (3, 1)].into_iter().collect(),
            shared_slots: HashMap::default(),
            hoisted_slots: HashMap::default(),
            hoisted_list: vec![],
            next_shared: 0,
            uses: HashMap::default(),
        };
        assert_eq!([0, 1].map(|i| scope.resolve_var(i)), [None, None]);
        assert_eq!([2, 3, 4].map(|i| scope.resolve_var(i)), [Some(4), Some(3), Some(2)]);
        assert_eq!([5, 8, 13].map(|i| scope.resolve_var(i)), [None, Some(1), Some(0)]);
    }

    #[test]
    fn only_gate_inputs_present_inside_the_width_are_needed() {
        let mut rt = VmRuntime::default();
        let wt = WordType { nil: 0, cons: 1, bit: 2, of_nat: None };
        for width in [1, 48, 49, 63, 64, 65, 127, 128, 129, 257] {
            for (x, y) in [
                (&[0][..], &[0][..]),
                (&[u64::MAX, u64::MAX, u64::MAX, u64::MAX, 1], &[0]),
                (&[0b0011, 0, 9], &[0b0101, 3]),
                (&[3, 0], &[0, 1, 1, 0, 1]),
                (&[0, 1], &[0, 3, 0, 0, 1]),
                (&[1, 2, 4], &[1, 2, 4]),
                (&[1, 0, 4], &[1, 0, 2, 1]),
            ] {
                let a = rt.make_word_limbs(3, wt, width, x).ok().unwrap();
                let b = rt.make_word_limbs(3, wt, width, y).ok().unwrap();
                let mut cases = 0;
                for table in 0..16 {
                    let z = rt.zip_word(3, wt, width, a, b, table).ok().unwrap();
                    let mut expected = vec![0u64; width.div_ceil(64) as usize];
                    for i in 0..width as usize {
                        let bit = |xs: &[u64]| (xs.get(i / 64).copied().unwrap_or(0) >> (i % 64)) & 1;
                        let pair = bit(x) + 2 * bit(y);
                        cases |= 1 << pair;
                        if table & (1 << pair) != 0 { expected[i / 64] |= 1 << (i % 64); }
                    }
                    while expected.last() == Some(&0) { expected.pop(); }
                    assert_eq!(rt.word_meta(z), Some((3, width)));
                    assert_eq!(rt.word_limbs(z), expected, "{width} bits, table {table}");
                }
                assert_eq!(rt.zip_cases(a, b, width), cases, "{width} bits");
            }
        }
    }

    #[test]
    fn captures_across_the_mask_boundary() {
        let mut db = Arena::new(true);
        for index in [3, 62, 63, 64, 67] {
            // The body mentions both its argument and a distant variable.
            // Repeated shifts can move a bit out of the high bucket while
            // the shifted mask still overestimates the set of free indices.
            let mut term = k1::Node::Var(index).expr().app(k1::Node::Var(0).expr());
            for depth in 0..=index {
                let x = db.import(&term).unwrap();
                let mut found = vec![];
                Compiler::new(&db).collect_free(x, 1, &mut found).ok().unwrap();
                assert_eq!(found, index.checked_sub(depth + 1).into_iter().collect::<Vec<_>>());
                term = k1::Node::Lam(k1::Node::Nat.expr(), term).expr();
            }
        }
    }

    #[test]
    fn empty_closures_keep_the_full_level_index() {
        let mut heap = vec![17];
        for ls in [0, 2047, 2048, u32::MAX] {
            let off = heap.len();
            let v = VmVal::begin_closure(&mut heap, u32::MAX, u16::MAX, ls, 0, 0).ok().unwrap();
            let (unit, chunk, levels, applied, env) = v.closure(&heap);
            assert_eq!((unit, chunk, levels, applied), (u32::MAX, u16::MAX, ls, 0));
            assert!(env.is_empty());
            assert_eq!(heap.len(), if ls < 2048 { off } else { off + 2 });
        }
        let v = VmVal::begin_closure(&mut heap, 11, 22, 33, 1, 2).ok().unwrap();
        heap.extend([44, 55]);
        let (unit, chunk, levels, applied, env) = v.closure(&heap);
        assert_eq!((unit, chunk, levels, applied), (11, 22, 33, 1));
        assert_eq!(&heap[env], &[44, 55]);
    }

    #[test]
    fn wide_word_ops_match_bitwise_across_limb_boundaries() {
        let mut rt = VmRuntime::default();
        let wt = WordType { nil: 0, cons: 1, bit: 2, of_nat: None };
        let finish = |mut v: Vec<u64>| {
            while v.last() == Some(&0) {
                v.pop();
            }
            v
        };
        let get_bit = |xs: &[u64], i: u32| -> bool {
            let w = (i / 64) as usize;
            w < xs.len() && ((xs[w] >> (i % 64)) & 1) == 1
        };
        for width in [0u32, 1, 48, 49, 63, 64, 65, 127, 128, 129, 193] {
            let want = width.div_ceil(64) as usize;
            for (x, y) in [
                (&[0][..], &[0][..]),
                (&[u64::MAX, 0, 5], &[1, u64::MAX, 3]),
                (&[1 << 63], &[1 << 63, 1]),
                (&[0, 1], &[u64::MAX]),
            ] {
                let a = rt.make_word_limbs(3, wt, width, x).ok().unwrap();
                let b = rt.make_word_limbs(3, wt, width, y).ok().unwrap();
                let a_limbs = rt.word_limbs(a);
                let b_limbs = rt.word_limbs(b);

                for table in 0..4u8 {
                    let z = rt.map_word(3, wt, width, a, table).ok().unwrap();
                    let mut exp = vec![0u64; want];
                    for i in 0..width {
                        let bi = get_bit(&a_limbs, i);
                        let out = match table {
                            0 => false,
                            1 => !bi,
                            2 => bi,
                            _ => true,
                        };
                        if out {
                            exp[(i / 64) as usize] |= 1u64 << (i % 64);
                        }
                    }
                    assert_eq!(rt.word_meta(z), Some((3, width)));
                    assert_eq!(rt.word_limbs(z), finish(exp), "map w={width} table={table}");
                }

                for fill in [false, true] {
                    let z = rt.up_word(3, wt, width, a, fill).ok().unwrap();
                    let mut exp = vec![0u64; want];
                    for i in 0..width {
                        let out = if i == 0 { fill } else { get_bit(&a_limbs, i - 1) };
                        if out {
                            exp[(i / 64) as usize] |= 1u64 << (i % 64);
                        }
                    }
                    assert_eq!(rt.word_meta(z), Some((3, width)));
                    assert_eq!(rt.word_limbs(z), finish(exp), "up w={width} fill={fill}");
                }

                for top in 0..4u8 {
                    let z = rt.down_word(3, wt, width, a, top).ok().unwrap();
                    let mut exp = vec![0u64; want];
                    if width > 0 {
                        let msb = get_bit(&a_limbs, width - 1);
                        let new_top = ((top >> usize::from(msb)) & 1) == 1;
                        for i in 0..width {
                            let out = if i + 1 == width { new_top } else { get_bit(&a_limbs, i + 1) };
                            if out {
                                exp[(i / 64) as usize] |= 1u64 << (i % 64);
                            }
                        }
                    }
                    assert_eq!(rt.word_meta(z), Some((3, width)));
                    assert_eq!(rt.word_limbs(z), finish(exp), "down w={width} top={top}");
                }

                for (out_tbl, next_tbl) in [(0x96u8, 0xe8u8), (0x96, 0xd4), (0xa5, 0x3c)] {
                    for carry_in in [false, true] {
                        let z = rt.scan_word(3, wt, width, a, b, carry_in, out_tbl, next_tbl).ok().unwrap();
                        let mut exp = vec![0u64; want];
                        let mut c = carry_in;
                        for i in 0..width {
                            let ai = get_bit(&a_limbs, i);
                            let bi = get_bit(&b_limbs, i);
                            let case = usize::from(ai) | (usize::from(bi) << 1) | (usize::from(c) << 2);
                            c = ((next_tbl >> case) & 1) == 1;
                            if ((out_tbl >> case) & 1) == 1 {
                                exp[(i / 64) as usize] |= 1u64 << (i % 64);
                            }
                        }
                        assert_eq!(rt.word_meta(z), Some((3, width)));
                        assert_eq!(
                            rt.word_limbs(z),
                            finish(exp),
                            "scan w={width} out={out_tbl:#x} next={next_tbl:#x} c={carry_in}",
                        );
                    }
                }
            }
        }
    }
}
