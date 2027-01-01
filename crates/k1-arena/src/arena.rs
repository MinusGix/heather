use k1::hash::{HashMap, HashSet};
use k1::{Error, Fuel, Result};
use std::{
    sync::Arc,
    hash::{Hash, Hasher},
};
#[path = "check.rs"]
pub mod check;
#[path = "convert.rs"]
mod convert;
#[path = "replay.rs"]
mod replay;
#[path = "wire.rs"]
mod wire;
#[path = "wire_v2.rs"]
mod wire_v2;
pub use check::{BatchDecl, CheckedBlock, CheckedEntry};
pub use replay::{Doubting, check_decls_doubting, replay, replay_doubting, replay_with_interning};
pub use wire_v2::{WireDecl, WireV2Encoder, parse_axiom_wire_arity, remap_wire_v2_slots};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct ExprId(u32);
impl ExprId {
    #[inline]
    pub fn index(self) -> usize { self.0 as usize }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct LevelId(u32);

macro_rules! tags {
    ($($name:ident),*) => {
        #[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
        #[repr(u32)]
        pub enum Tag { $($name),* }
        impl Tag {
            pub const ALL: &[Tag] = &[$($name),*];
        }
    };
}
#[rustfmt::skip]
tags!(Var, Const, Sort, Pi, Lam, App, Sigma, Pair, Fst, Snd, Unit, Triv, Empty,
      ElimEmpty, Id, Refl, J, SEq, SRefl, SEmpty, ElimSEmpty, Squash, MkSquash,
      ElimSquash, UnsquashEmpty, Nat, Zero, Succ, NatLit, ElimNat, NatBig);
use Tag::*;

impl Tag {
    /// How many terms a node with this tag has as its parts.
    pub fn arity(self) -> usize {
        match self {
            Var | Const | Sort | Unit | Triv | Empty | SEmpty | Nat | Zero | NatLit | NatBig => 0,
            Fst | Snd | Squash | UnsquashEmpty | Succ => 1,
            Pi | Lam | App | Sigma | Refl | SRefl | MkSquash | ElimEmpty | ElimSEmpty => 2,
            Pair | Id | SEq | J | ElimSquash => 3,
            ElimNat => 4,
        }
    }
    /// Whether a slice of `args` belongs to the node: universe arguments, or
    /// the 32-bit words of a number.
    fn listed(self) -> bool {
        matches!(self, Const | NatBig)
    }
    fn binds(self, i: usize) -> u32 {
        u32::from(i == 1 && matches!(self, Pi | Lam | Sigma))
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node {
    pub tag: Tag,
    pub loose_bvars: u32,
    /// The variables from outside that the term mentions, as bits. The top bit
    /// stands for all from 63 on, so below a binder one of those can set a bit
    /// farther in too. No bit is missing.
    free: u64,
    pub operands: [u32; 4],
}
impl Node {
    /// The innermost variable that an open term mentions, or one farther in if
    /// it mentions any from 63 on.
    fn innermost(&self) -> u32 { self.free.trailing_zeros() }
    /// Bitmask of free de Bruijn variables `0..62`, with bit 63 set if any variable `>= 63` occurs.
    #[inline]
    pub fn free_mask(&self) -> u64 { self.free }
    pub fn children(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.operands[..self.tag.arity()]
            .iter()
            .copied()
            .map(ExprId)
    }
}
type Row = [u32; 4];
const _: () = {
    assert!(size_of::<Node>() == 32);
    assert!(size_of::<ExprId>() == 4);
    assert!(size_of::<LevelId>() == 4);
    assert!(size_of::<Row>() == 16);
};

// Most substitutions touch only a few open nodes. Keep their memo local,
// retaining a hash table for large DAGs so lookup stays bounded on spines.
type RewriteKey = (ExprId, u32, Option<u32>);
struct RewriteMemo {
    small: [(RewriteKey, ExprId); 8],
    len: usize,
    spill: HashMap<RewriteKey, ExprId>,
}
impl RewriteMemo {
    fn get(&self, key: RewriteKey) -> Option<ExprId> {
        self.small[..self.len]
            .iter()
            .find(|(k, _)| *k == key)
            .map(|&(_, v)| v)
            .or_else(|| self.spill.get(&key).copied())
    }
    fn insert(&mut self, key: RewriteKey, value: ExprId) {
        if self.len < self.small.len() {
            self.small[self.len] = (key, value);
            self.len += 1;
        } else {
            self.spill.insert(key, value);
        }
    }
}

const INTERN_EMPTY: u64 = u64::MAX;
const INTERN_UNSET: u32 = u32::MAX;
const CONST0_CACHE_LIMIT: usize = 262_144;

#[inline]
fn mix64(acc: u64, val: u64) -> u64 {
    let product = u128::from(acc ^ val ^ 0x2d35_8dcc_aa6c_78a5) * 0x9e37_79b9_7f4a_7c15;
    (product as u64) ^ ((product >> 64) as u64)
}

#[inline]
fn intern_hash(tag: Tag, a: Row, args: &[u32]) -> u64 {
    if tag.listed() {
        let mut h = mix64(tag as u64, ((a[0] as u64) << 32) | (args.len() as u64));
        let mut i = 0;
        while i + 1 < args.len() {
            h = mix64(h, (args[i] as u64) | ((args[i + 1] as u64) << 32));
            i += 2;
        }
        if i < args.len() {
            h = mix64(h, args[i] as u64);
        }
        h
    } else {
        let h = mix64(tag as u64, (a[0] as u64) | ((a[1] as u64) << 32));
        if tag.arity() > 2 {
            mix64(h, (a[2] as u64) | ((a[3] as u64) << 32))
        } else {
            h
        }
    }
}

#[inline]
fn node_intern_hash(nodes: &[Node], all_args: &[u32], id: u32) -> u64 {
    let n = nodes[id as usize];
    let args = if n.tag.listed() {
        let [_, start, len, _] = n.operands;
        &all_args[start as usize..][..len as usize]
    } else {
        &[]
    };
    intern_hash(n.tag, n.operands, args)
}

/// Compact open-addressed hash-consing table with direct leaf caches.
///
/// Each occupied bucket packs `(hash & !0xFFFF_FFFF) | (id as u64)` so probes
/// filter collisions without touching `Arena::nodes`. Frequent leaves
/// (`Var(0..64)`, `Const(cid, [])`, `Nat`, `Zero`, `Sort(0..8)`) bypass
/// hashing and table probing entirely.
#[derive(Clone, Debug, PartialEq, Eq)]
struct InternTable {
    slots: Vec<u64>,
    len: usize,
    nat: u32,
    zero: u32,
    vars: [u32; 64],
    sorts: [u32; 8],
    consts0: Vec<u32>,
}

impl InternTable {
    fn new() -> Self {
        Self {
            slots: vec![INTERN_EMPTY; 64],
            len: 0,
            nat: INTERN_UNSET,
            zero: INTERN_UNSET,
            vars: [INTERN_UNSET; 64],
            sorts: [INTERN_UNSET; 8],
            consts0: Vec::new(),
        }
    }

    /// Look up a cached leaf node. Returns `Some(Some(id))` on hit,
    /// `Some(None)` on leaf-cache miss (must be stored via `put_leaf`, never in
    /// `slots`), and `None` if this node belongs in `slots`.
    #[inline]
    fn probe_leaf(&self, tag: Tag, a: Row, args: &[u32]) -> Option<Option<ExprId>> {
        match tag {
            Var if a[0] < 64 => {
                let id = self.vars[a[0] as usize];
                Some((id != INTERN_UNSET).then_some(ExprId(id)))
            }
            Const if args.is_empty() && (a[0] as usize) < CONST0_CACHE_LIMIT => {
                let id = self.consts0.get(a[0] as usize).copied().unwrap_or(INTERN_UNSET);
                Some((id != INTERN_UNSET).then_some(ExprId(id)))
            }
            Nat => Some((self.nat != INTERN_UNSET).then_some(ExprId(self.nat))),
            Zero => Some((self.zero != INTERN_UNSET).then_some(ExprId(self.zero))),
            Sort if a[0] < 8 => {
                let id = self.sorts[a[0] as usize];
                Some((id != INTERN_UNSET).then_some(ExprId(id)))
            }
            _ => None,
        }
    }

    #[inline]
    fn put_leaf(&mut self, tag: Tag, a: Row, id: ExprId) {
        match tag {
            Var if a[0] < 64 => self.vars[a[0] as usize] = id.0,
            Const if (a[0] as usize) < CONST0_CACHE_LIMIT => {
                let idx = a[0] as usize;
                if idx >= self.consts0.len() {
                    self.consts0.resize(idx + 1, INTERN_UNSET);
                }
                self.consts0[idx] = id.0;
            }
            Nat => self.nat = id.0,
            Zero => self.zero = id.0,
            Sort if a[0] < 8 => self.sorts[a[0] as usize] = id.0,
            _ => {}
        }
    }

    /// Clear `id` from a direct leaf cache if applicable. Returns `true` if
    /// this node shape belongs to the leaf caches (so it is not in `slots`).
    #[inline]
    fn remove_leaf(&mut self, tag: Tag, a: Row, id: u32) -> bool {
        match tag {
            Var if a[0] < 64 => {
                if self.vars[a[0] as usize] == id {
                    self.vars[a[0] as usize] = INTERN_UNSET;
                }
                true
            }
            Const if a[2] == 0 && (a[0] as usize) < CONST0_CACHE_LIMIT => {
                if let Some(slot) = self.consts0.get_mut(a[0] as usize) && *slot == id {
                    *slot = INTERN_UNSET;
                }
                true
            }
            Nat => {
                if self.nat == id { self.nat = INTERN_UNSET; }
                true
            }
            Zero => {
                if self.zero == id { self.zero = INTERN_UNSET; }
                true
            }
            Sort if a[0] < 8 => {
                if self.sorts[a[0] as usize] == id {
                    self.sorts[a[0] as usize] = INTERN_UNSET;
                }
                true
            }
            _ => false,
        }
    }

    #[inline]
    fn insert_at(&mut self, idx: usize, hash: u64, id: ExprId, nodes: &[Node], all_args: &[u32]) {
        let entry = (hash & !0xFFFF_FFFF) | (id.0 as u64);
        if (self.len + 1) * 10 > self.slots.len() * 6 {
            self.rehash(self.slots.len() * 2, nodes, all_args);
            let mask = self.slots.len() - 1;
            let mut pos = (hash as usize) & mask;
            while self.slots[pos] != INTERN_EMPTY {
                pos = (pos + 1) & mask;
            }
            self.slots[pos] = entry;
        } else {
            self.slots[idx] = entry;
        }
        self.len += 1;
    }

    fn rehash(&mut self, new_cap: usize, nodes: &[Node], all_args: &[u32]) {
        let mut next = vec![INTERN_EMPTY; new_cap];
        let mask = new_cap - 1;
        for &e in &self.slots {
            if e == INTERN_EMPTY {
                continue;
            }
            let h = node_intern_hash(nodes, all_args, e as u32);
            let mut pos = (h as usize) & mask;
            while next[pos] != INTERN_EMPTY {
                pos = (pos + 1) & mask;
            }
            next[pos] = e;
        }
        self.slots = next;
    }

    fn remove_slot(&mut self, hash: u64, target_id: u32, nodes: &[Node], all_args: &[u32]) {
        if self.slots.is_empty() {
            return;
        }
        let mask = self.slots.len() - 1;
        let want = (hash & !0xFFFF_FFFF) | (target_id as u64);
        let mut i = (hash as usize) & mask;
        loop {
            let e = self.slots[i];
            if e == INTERN_EMPTY {
                return;
            }
            if e == want {
                break;
            }
            i = (i + 1) & mask;
        }
        self.len -= 1;
        let mut hole = i;
        let mut j = (hole + 1) & mask;
        loop {
            let e = self.slots[j];
            if e == INTERN_EMPTY {
                self.slots[hole] = INTERN_EMPTY;
                return;
            }
            let home = (node_intern_hash(nodes, all_args, e as u32) as usize) & mask;
            let dist_hole = hole.wrapping_sub(home) & mask;
            let dist_j = j.wrapping_sub(home) & mask;
            if dist_hole < dist_j {
                self.slots[hole] = e;
                hole = j;
            }
            j = (j + 1) & mask;
        }
    }

    fn maybe_shrink(&mut self, nodes: &[Node], all_args: &[u32]) {
        if self.slots.len() > self.len.saturating_mul(8).max(4096) {
            let target = self.len.saturating_mul(2).max(64).next_power_of_two();
            if target < self.slots.len() {
                self.rehash(target, nodes, all_args);
            }
        }
    }
}

enum Probe {
    Level(u64),
}

#[path = "slots.rs"]
mod slots;
#[path = "rewind.rs"]
mod rewind;
pub use rewind::Checkpoint;

/// What was worked out again: types, and calls, some of which nobody had computed.
/// An unfinished call took more steps than its limit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Doubts { pub types: u64, pub calls: u64, pub computed: u64, pub unfinished: u64, pub vm_checks: u64 }

#[derive(Default)]
pub struct Arena {
    nodes: Vec<Node>,
    prefix: slots::Prefix,
    // Empty between transactions. Keep small allocations across declarations.
    context: Vec<ExprId>,
    rows: check::Rows,
    kinds: HashMap<u32, check::Kind>,
    /// Steps taken since the arena was made. They don't depend on the machine.
    pub steps: u64,
    /// Fallback unary `ElimNat` steps peeling a `NatLit(>= 64)` or `NatBig` one-by-one.
    pub unary_nat_steps: u64,
    /// Largest `NatLit` (or `u64::MAX` for `NatBig`) peeled in unary since last reset.
    pub unary_nat_max_lit: u64,
    /// For tests: work out again what is remembered, and count it. See `recheck.rs`.
    pub doubts: Option<Doubts>,
    // Definitions whose equations were checked. See `fast.rs`.
    fast: HashMap<u32, check::Op>,
    // Data types that are chains of bits. See `words.rs`.
    words: HashMap<u32, check::WordType>,
    // Bytecode compiled lazily for closed definitions. See `vm.rs`.
    vm_code: HashMap<u32, Arc<check::VmDef>>,
    // Bytecode compiled lazily for open/deferred subexpressions `(expr, kind)`. See `vm.rs`.
    vm_open_code: HashMap<(ExprId, u8), Arc<check::VmDef>>,
    // `max(expr.0 + 1)` across entries in `vm_open_code` for O(1) scratch/rewind eviction checks.
    vm_open_max: u32,
    // A fresh allocation identifies the sole outstanding checkpoint even
    // across arena moves, replacement and regrowth to identical lengths.
    checkpoint: Option<Arc<()>>,
    // Exact level probe keys for the active input or checker transaction.
    undo: Option<Vec<Probe>>,
    // Independent wire replays bypass the process-wide fact transfer table.
    no_fact_cache: bool,
    fact_scratch: check::FactScratch,
    levels: Vec<k1::LevelExpr>,
    // Aggregate offset count in the K1A1 wire format.
    offsets: u32,
    args: Vec<u32>,
    level_ids: HashMap<u64, LevelId>,
    small_levels: [Option<LevelId>; 8],
    intern: Option<Box<InternTable>>,
}
fn word(n: usize) -> Result<u32> {
    n.try_into().map_err(|_| Error::Overflow)
}
fn growth(len: usize, extra: usize) -> Result<u32> {
    let start = word(len)?;
    start.checked_add(word(extra)?).ok_or(Error::Overflow)?;
    Ok(start)
}
fn wide(lo: u32, hi: u32) -> u64 {
    lo as u64 | ((hi as u64) << 32)
}

impl Arena {
    /// Another arena with the same terms and declarations. It has no
    /// checkpoint, and none of this one's is good for it.
    pub fn copy(&self) -> Self {
        Self {
            nodes: self.nodes.clone(),
            prefix: self.prefix.clone(),
            context: vec![],
            rows: Default::default(),
            kinds: self.kinds.clone(),
            steps: self.steps,
            unary_nat_steps: self.unary_nat_steps,
            unary_nat_max_lit: self.unary_nat_max_lit,
            doubts: self.doubts,
            fast: self.fast.clone(),
            words: self.words.clone(),
            vm_code: self.vm_code.clone(),
            vm_open_code: self.vm_open_code.clone(),
            vm_open_max: self.vm_open_max,
            checkpoint: None,
            undo: None,
            no_fact_cache: self.no_fact_cache,
            fact_scratch: Default::default(),
            levels: self.levels.clone(),
            offsets: self.offsets,
            args: self.args.clone(),
            level_ids: self.level_ids.clone(),
            small_levels: self.small_levels,
            intern: self.intern.clone(),
        }
    }
    pub fn new(intern: bool) -> Self {
        Self {
            intern: intern.then(|| Box::new(InternTable::new())),
            ..Self::default()
        }
    }
    /// Whether structural hash-consing is active in this arena.
    #[inline]
    pub fn is_interned(&self) -> bool {
        self.intern.is_some()
    }
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    /// Number of slots in the visible checked prefix (including vacant slots).
    #[inline]
    pub fn len(&self) -> usize {
        self.prefix.len()
    }
    /// Whether the visible checked prefix has no slots.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.prefix.is_empty()
    }
    fn validate_ids(&self, ids: &[ExprId]) -> Result<()> {
        if ids.iter().any(|id| id.0 as usize >= self.nodes.len()) {
            return Err(Error::InvalidBlock);
        }
        Ok(())
    }
    /// IDs are local indices. A foreign in-range index aliases a local node.
    pub fn view(&self, id: ExprId) -> Option<Node> {
        self.nodes.get(id.0 as usize).copied()
    }
    // Only for validated roots and their arena-owned descendants.
    fn node(&self, id: ExprId) -> Node {
        self.nodes[id.0 as usize]
    }
    pub fn structural_hash(&self, id: ExprId) -> Option<u64> {
        if id.0 as usize >= self.nodes.len() {
            return None;
        }
        Some(self.compute_structural_hash(id))
    }
    fn compute_structural_hash(&self, root: ExprId) -> u64 {
        let leaf_hash = |n: Node| {
            let mut h = k1::hash::Fixed::default();
            n.tag.hash(&mut h);
            if n.tag.listed() {
                n.operands[0].hash(&mut h);
                self.arguments(n).hash(&mut h);
            } else {
                n.operands.hash(&mut h);
            }
            h.finish()
        };
        let root_node = self.node(root);
        if root_node.tag.arity() == 0 {
            return leaf_hash(root_node);
        }
        let mut memo: HashMap<ExprId, u64> = HashMap::default();
        let mut stack = vec![(root, false)];
        while let Some((e, ready)) = stack.pop() {
            if memo.contains_key(&e) {
                continue;
            }
            let n = self.node(e);
            let arity = n.tag.arity();
            if !ready && arity > 0 {
                stack.push((e, true));
                for &c in &n.operands[..arity] {
                    let cid = ExprId(c);
                    if !memo.contains_key(&cid) {
                        stack.push((cid, false));
                    }
                }
                continue;
            }
            let hash = if arity == 0 {
                leaf_hash(n)
            } else {
                let mut h = k1::hash::Fixed::default();
                n.tag.hash(&mut h);
                for &c in &n.operands[..arity] {
                    memo[&ExprId(c)].hash(&mut h);
                }
                h.finish()
            };
            memo.insert(e, hash);
        }
        memo[&root]
    }
    pub fn literal(&mut self, n: u64) -> Result<ExprId> {
        self.push(NatLit, [n as u32, (n >> 32) as u32, 0, 0], &[])
    }
    /// A literal of any size.
    pub fn number(&mut self, n: &[u64]) -> Result<ExprId> {
        match n {
            [] => self.literal(0),
            &[n] => self.literal(n),
            _ if n.last() == Some(&0) => Err(Error::Wire),
            _ => {
                let mut words: Vec<_> = n.iter().flat_map(|&w| [w as u32, (w >> 32) as u32]).collect();
                if words.last() == Some(&0) { words.pop(); }
                self.push(NatBig, [0; 4], &words)
            }
        }
    }
    /// `a + b` as the library's addition unfolds.
    fn sum(&mut self, a: ExprId, b: ExprId) -> Result<ExprId> {
        let nat = self.make(Nat, &[])?;
        let motive = self.make(Lam, &[nat, nat])?;
        let ih = self.var(0)?;
        let next = self.make(Succ, &[ih])?;
        let step = self.make(Lam, &[nat, next])?;
        let step = self.make(Lam, &[nat, step])?;
        self.make(ElimNat, &[motive, b, step, a])
    }
    /// The value of a literal.
    pub fn number_at(&self, id: ExprId) -> Option<Vec<u64>> {
        let n = self.view(id)?;
        match n.tag {
            Zero => Some(vec![]),
            NatLit => Some(match wide(n.operands[0], n.operands[1]) { 0 => vec![], n => vec![n] }),
            NatBig => Some(self.words(n)),
            _ => None,
        }
    }
    fn words(&self, n: Node) -> Vec<u64> {
        self.arguments(n).chunks(2).map(|w| wide(w[0], w.get(1).copied().unwrap_or(0))).collect()
    }
    /// Construct a universe-indexed leaf using an arena-local level.
    pub fn at_level(&mut self, tag: Tag, l: LevelId) -> Result<ExprId> {
        assert!(matches!(tag, Sort | Unit | Triv | Empty | SEmpty));
        if l.0 as usize >= self.levels.len() {
            return Err(Error::Level);
        }
        self.push(tag, [l.0, 0, 0, 0], &[])
    }
    pub fn constant(&mut self, id: u32, levels: &[LevelId]) -> Result<ExprId> {
        word(levels.len())?;
        if levels.iter().any(|l| l.0 as usize >= self.levels.len()) {
            return Err(Error::Level);
        }
        if levels.len() <= 8 {
            let mut args = [0u32; 8];
            for (dst, l) in args.iter_mut().zip(levels) {
                *dst = l.0;
            }
            self.push(Const, [id, 0, 0, 0], &args[..levels.len()])
        } else {
            let args: Vec<_> = levels.iter().map(|l| l.0).collect();
            self.push(Const, [id, 0, 0, 0], &args)
        }
    }
    pub fn var(&mut self, i: u32) -> Result<ExprId> {
        i.checked_add(1).ok_or(Error::Overflow)?;
        self.push(Var, [i, 0, 0, 0], &[])
    }
    /// Construct a former with only expression operands. Panics for
    /// incorrect arity or payload tags.
    pub fn make(&mut self, tag: Tag, kids: &[ExprId]) -> Result<ExprId> {
        assert!(matches!(tag, Nat | Zero) || tag.arity() > 0);
        assert_eq!(tag.arity(), kids.len());
        let mut a = [0; 4];
        for (slot, id) in a.iter_mut().zip(kids) {
            *slot = id.0;
        }
        self.push(tag, a, &[])
    }
    fn arguments(&self, n: Node) -> &[u32] {
        let [_, start, len, _] = n.operands;
        &self.args[start as usize..][..len as usize]
    }
    fn push(&mut self, tag: Tag, a: Row, args: &[u32]) -> Result<ExprId> {
        const FAR: u64 = 1 << 63;
        if let Some(t) = &self.intern
            && let Some(Some(id)) = t.probe_leaf(tag, a, args)
        {
            return Ok(id);
        }
        let (mut loose, mut free) = if tag == Var { (a[0] + 1, 1 << a[0].min(63)) } else { (0, 0) };
        let children = &a[..tag.arity()];
        for (i, &x) in children.iter().enumerate() {
            let child = self.nodes.get(x as usize).ok_or(Error::InvalidBlock)?;
            loose = loose.max(child.loose_bvars.saturating_sub(tag.binds(i)));
            free |= child.free >> tag.binds(i) | child.free & FAR;
        }
        self.push_with_meta(tag, a, args, loose, free)
    }

    pub(super) fn push_with_meta(
        &mut self,
        tag: Tag,
        mut a: Row,
        args: &[u32],
        loose: u32,
        free: u64,
    ) -> Result<ExprId> {
        let mut slot_insert: Option<(usize, u64)> = None;
        let mut is_leaf_cache = false;
        if let Some(t) = &self.intern {
            if let Some(hit) = t.probe_leaf(tag, a, args) {
                if let Some(id) = hit {
                    return Ok(id);
                }
                is_leaf_cache = true;
            } else {
                let hash = intern_hash(tag, a, args);
                let fp = hash & !0xFFFF_FFFF;
                let mask = t.slots.len() - 1;
                let mut idx = (hash as usize) & mask;
                loop {
                    let e = t.slots[idx];
                    if e == INTERN_EMPTY {
                        slot_insert = Some((idx, hash));
                        break;
                    }
                    if (e & !0xFFFF_FFFF) == fp {
                        let id = ExprId(e as u32);
                        let n = self.node(id);
                        if n.tag == tag
                            && if tag.listed() {
                                n.operands[0] == a[0] && self.arguments(n) == args
                            } else {
                                n.operands == a
                            }
                        {
                            return Ok(id);
                        }
                    }
                    idx = (idx + 1) & mask;
                }
            }
        }
        let id = ExprId(growth(self.nodes.len(), 1)?);
        if tag.listed() {
            a[1] = growth(self.args.len(), args.len())?;
            a[2] = word(args.len())?;
            self.args.extend_from_slice(args);
        }
        self.nodes.push(Node {
            tag,
            loose_bvars: loose,
            free,
            operands: a,
        });
        if is_leaf_cache {
            self.intern.as_deref_mut().unwrap().put_leaf(tag, a, id);
        } else if let Some((idx, hash)) = slot_insert {
            self.intern
                .as_deref_mut()
                .unwrap()
                .insert_at(idx, hash, id, &self.nodes, &self.args);
        }
        Ok(id)
    }

    pub(super) fn remove_intern_since(&mut self, start: usize) {
        let Some(intern) = self.intern.as_deref_mut() else {
            return;
        };
        for idx in (start..self.nodes.len()).rev() {
            let id = idx as u32;
            let n = self.nodes[idx];
            if !intern.remove_leaf(n.tag, n.operands, id) {
                let hash = node_intern_hash(&self.nodes, &self.args, id);
                intern.remove_slot(hash, id, &self.nodes, &self.args);
            }
        }
        while intern.consts0.last() == Some(&INTERN_UNSET) {
            intern.consts0.pop();
        }
    }

    pub(super) fn maybe_shrink_intern(&mut self) {
        let Some(intern) = self.intern.as_deref_mut() else {
            return;
        };
        intern.maybe_shrink(&self.nodes, &self.args);
    }

    pub fn equal(&self, a: ExprId, b: ExprId) -> bool {
        if self.validate_ids(&[a, b]).is_err() {
            return false;
        }
        if a == b || self.intern.is_some() {
            return a == b;
        }
        let mut seen = HashSet::default();
        let mut todo = vec![(a, b)];
        while let Some((x, y)) = todo.pop() {
            if x == y || !seen.insert((x, y)) {
                continue;
            }
            let (l, r) = (self.node(x), self.node(y));
            if l.tag != r.tag || l.loose_bvars != r.loose_bvars || l.free != r.free {
                return false;
            }
            if l.tag.listed() {
                if l.operands[0] != r.operands[0] || self.arguments(l) != self.arguments(r) {
                    return false;
                }
            } else if l.tag.arity() == 0 && l != r {
                return false;
            }
            todo.extend(l.children().zip(r.children()));
        }
        true
    }
    pub fn shift(&mut self, id: ExprId, by: u32, cut: u32) -> Result<ExprId> {
        self.shift_metered(id, by, cut, &mut Fuel::new(u64::MAX))
    }
    pub fn shift_metered(
        &mut self,
        id: ExprId,
        by: u32,
        cut: u32,
        fuel: &mut Fuel,
    ) -> Result<ExprId> {
        self.validate_ids(&[id])?;
        if by == 0 || self.node(id).loose_bvars <= cut {
            return Ok(id);
        }
        let n = self.node(id);
        if n.tag == Var {
            fuel.tick()?;
            return self.var(n.operands[0].checked_add(by).ok_or(Error::Overflow)?);
        }
        self.rewrite(id, cut, Some(by), &[], fuel)
    }
    pub fn subst(&mut self, id: ExprId, arg: ExprId) -> Result<ExprId> {
        self.subst_metered(id, arg, &mut Fuel::new(u64::MAX))
    }
    pub fn subst_metered(&mut self, id: ExprId, arg: ExprId, fuel: &mut Fuel) -> Result<ExprId> {
        self.validate_ids(&[id, arg])?;
        let n = self.node(id);
        if n.loose_bvars == 0 {
            return Ok(id);
        }
        if n.tag == Var && n.operands[0] == 0 {
            fuel.tick()?;
            return Ok(arg);
        }
        self.rewrite(id, 0, None, &[arg], fuel)
    }
    // None substitutes at cut. Lifting an open argument schedules a
    // shift on the same worklist, sharing results at equal depths.
    fn rewrite(
        &mut self,
        id: ExprId,
        cut: u32,
        shift: Option<u32>,
        args: &[ExprId],
        fuel: &mut Fuel,
    ) -> Result<ExprId> {
        let root = (id, cut, shift);
        let mut done = RewriteMemo {
            small: [(root, id); 8],
            len: 0,
            spill: HashMap::default(),
        };
        let count = word(args.len())?;
        let mut todo = vec![(root, false)];
        while let Some(&(key @ (x, d, op), visited)) = todo.last() {
            if !visited && done.get(key).is_some() {
                todo.pop();
                continue;
            }
            let mut n = self.node(x);
            if !visited && n.loose_bvars > d && op != Some(0) {
                fuel.tick()?;
                todo.last_mut().unwrap().1 = true;
            }
            let out = if n.loose_bvars <= d || op == Some(0) {
                x
            } else if n.tag == Var {
                let i = n.operands[0];
                match op {
                    Some(k) => self.var(i.checked_add(k).ok_or(Error::Overflow)?)?,
                    None if i - d >= count => self.var(i - count)?,
                    None => {
                        let lift = (args[args.len() - 1 - (i - d) as usize], 0, Some(d));
                        let Some(v) = done.get(lift) else {
                            todo.push((lift, false));
                            continue;
                        };
                        v
                    }
                }
            } else {
                let mut ready = true;
                for (i, v) in n.operands[..n.tag.arity()].iter_mut().enumerate() {
                    let child = (ExprId(*v), d + n.tag.binds(i), op);
                    // Closed children cost no fuel and need no memo entry.
                    if self.node(child.0).loose_bvars <= child.1 {
                        continue;
                    }
                    if let Some(ExprId(y)) = done.get(child) {
                        *v = y;
                    } else {
                        ready = false;
                        todo.push((child, false));
                    }
                }
                if !ready {
                    continue;
                }
                self.push(n.tag, n.operands, &[])?
            };
            if key == root {
                return Ok(out);
            }
            done.insert(key, out);
            todo.pop();
        }
        unreachable!("root is the last rewrite frame")
    }
}

#[test]
fn hash_collisions() {
    let mut db = Arena::new(true);
    let x = db.var(100).unwrap();
    let hash_y = intern_hash(Var, [101, 0, 0, 0], &[]);
    let t = db.intern.as_mut().unwrap();
    let mask = t.slots.len() - 1;
    let home = (hash_y as usize) & mask;
    assert_eq!(t.slots[home], INTERN_EMPTY);
    t.slots[home] = (hash_y & !0xFFFF_FFFF) | (x.0 as u64);
    t.len += 1;
    let y = db.var(101).unwrap();
    assert_ne!(x, y);
    assert_eq!(db.var(101), Ok(y));
    db.intern = None;
    assert!(!db.equal(x, y));
}

#[test]
fn checked_growth_rejects_unrepresentable_counts() {
    let max = u32::MAX as usize;
    assert_eq!(growth(max - 1, 1), Ok(u32::MAX - 1));
    assert_eq!(growth(max, 1), Err(Error::Overflow));
    assert_eq!(growth(max - 1, 2), Err(Error::Overflow));
    let mut db = Arena {
        offsets: u32::MAX,
        ..Arena::default()
    };
    assert_eq!(
        db.intern_level(&k1::LevelExpr::param(0)),
        Err(Error::Overflow)
    );
    assert!(db.levels.is_empty() && db.level_ids.is_empty());
}

#[test]
fn metered_open_rewrites() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let v = db.var(0).unwrap();
        let mut dag = v;
        for _ in 0..10_000 {
            dag = db.make(App, &[dag, dag]).unwrap();
        }
        let outer = db.var(1).unwrap();
        let body = db.make(Lam, &[v, outer]).unwrap();
        for result in [
            db.shift_metered(dag, 1, 0, &mut Fuel::new(100)),
            db.subst_metered(dag, v, &mut Fuel::new(100)),
            db.subst_metered(body, dag, &mut Fuel::new(100)),
        ] {
            assert_eq!(result, Err(Error::Fuel));
        }

        // On an unshared spine the reference and arena budgets agree exactly.
        let mut e = k1::Node::Var(0).expr();
        for _ in 0..64 {
            e = k1::Node::Succ(e).expr();
        }
        let x = db.import(&e).unwrap();
        for gas in [64, 65] {
            let expected = Fuel::new(gas).shift(&e, 1, 0);
            assert_eq!(
                db.shift_metered(x, 1, 0, &mut Fuel::new(gas))
                    .and_then(|id| db.export(id)),
                expected
            );
            let expected = Fuel::new(gas).sub(&e, &db.export(v).unwrap());
            assert_eq!(
                db.subst_metered(x, v, &mut Fuel::new(gas))
                    .and_then(|id| db.export(id)),
                expected
            );
        }
    }
}

#[test]
fn structural_hash_and_equal_agree_across_interning() {
    let build = |intern: bool| {
        let mut db = Arena::new(intern);
        let l0 = db.intern_level(&k1::LevelExpr::constant(0)).unwrap();
        let l1 = db.intern_level(&k1::LevelExpr::param(0)).unwrap();
        let sort0 = db.at_level(Sort, l0).unwrap();
        let unit0 = db.at_level(Unit, l0).unwrap();
        let v0 = db.var(0).unwrap();
        let v1 = db.var(1).unwrap();
        let nat = db.make(Nat, &[]).unwrap();
        let zero = db.make(Zero, &[]).unwrap();
        let lit = db.literal(42).unwrap();
        let big = db.number(&[1, 2, 3]).unwrap();
        let c0 = db.constant(7, &[]).unwrap();
        let c1 = db.constant(7, &[l0, l1]).unwrap();
        let pi = db.make(Pi, &[nat, v0]).unwrap();
        let lam = db.make(Lam, &[sort0, v1]).unwrap();
        let app = db.make(App, &[lam, big]).unwrap();
        let pair = db.make(Pair, &[app, app, pi]).unwrap();
        let eq = db.make(Id, &[nat, lit, zero]).unwrap();
        let elim = db.make(ElimNat, &[lam, zero, pi, big]).unwrap();
        let all = vec![sort0, unit0, v0, v1, nat, zero, lit, big, c0, c1, pi, lam, app, pair, eq, elim];
        let dup_pair = db.make(Pair, &[app, app, pi]).unwrap();
        (db, all, dup_pair)
    };
    let (interned, interned_ids, interned_dup) = build(true);
    let (flat, flat_ids, flat_dup) = build(false);
    assert_eq!(interned_ids[13], interned_dup);
    assert_ne!(flat_ids[13], flat_dup);
    assert_eq!(flat.structural_hash(ExprId(999)), None);
    for (&a, &b) in interned_ids.iter().zip(&flat_ids) {
        assert_eq!(interned.structural_hash(a), flat.structural_hash(b));
    }
    assert!(interned.equal(interned_ids[13], interned_dup));
    assert!(flat.equal(flat_ids[13], flat_dup));
    assert!(!flat.equal(flat_ids[13], flat_ids[14]));
    assert!(!flat.equal(flat_ids[8], flat_ids[9]));
}
