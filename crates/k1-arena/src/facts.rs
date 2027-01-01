//! Exact-structural process-wide table of declarations checked by any `Arena`.
//!
//! When a module imports a declaration or nominal block that another `Arena`
//! in this process already checked, the kernel can accept and publish it
//! without repeating type checking, provided:
//! - The canonical syntax DAG of the declaration (including universe parameter
//!   arity, declaration kind, and level expressions) matches byte-for-byte.
//! - Every referenced `Const` slot is strictly before the destination slot,
//!   is non-vacant, and carries the exact same [`FactRef`] as when checked.
//! - Distinct `Const` slots stay distinct and shared `Const` slots stay shared
//!   (a strict bijection between referenced slots, enforced by numbering each
//!   distinct slot in order of first appearance).
//! - The caller's remaining `Fuel` is at least the step count taken by the
//!   original check, and the same steps are charged to `fuel` and `Arena::steps`.
//! - Neither `Arena::doubts` nor `tally` is active.
//!
//! Hashes select the shard and bucket only; lookup compares full canonical
//! bytes and dependency `FactRef` arrays for exact equality.
use super::*;
use k1::LevelExpr;
use std::sync::{
    OnceLock, RwLock,
    atomic::{AtomicU64, AtomicUsize, Ordering},
};

const SHARDS: usize = 64;
const END: u8 = u8::MAX;
const KIND_AXIOM: u8 = 0;
const KIND_DEF: u8 = 1;
const KIND_THEOREM: u8 = 2;
const KIND_IND: u8 = 3;
const KIND_COIND: u8 = 4;

/// Skip caching giant theorem proof bodies (imports almost always take the
/// theorem's `Axiom` signature, which is still cached separately).
const MAX_THEOREM_BYTES: usize = 16 << 10;
const MAX_ENTRY_BYTES: usize = 2 << 20;
const MAX_TABLE_BYTES: usize = 256 << 20;

/// Fast arithmetic or word shortcut justified for a `Def`, relative to its
/// canonical constant numbering (`scratch.constants`).
#[derive(Clone, Copy)]
enum CanonOp {
    None,
    Mul,
    Pow,
    DivMod,
    Digit,
    Word { family_place: u32, op: check::words::WordOp },
}

/// Exact structural identity of a published declaration entry (or member of a
/// nominal block) within this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::arena) struct FactRef {
    pub id: u64,
    pub offset: u16,
}

#[derive(Default)]
pub(in crate::arena) struct FactScratch {
    bytes: Vec<u8>,
    places: Vec<u32>,
    base: u32,
    next: u32,
    constants: Vec<u32>,
    deps: Vec<FactRef>,
    listed: HashMap<u32, u32>,
    pending: Vec<E>,
    lvl_map: Vec<LevelId>,
    node_map: Vec<E>,
    ls_buf: Vec<u32>,
}

struct StoredFact {
    bytes: Box<[u8]>,
    deps: Box<[FactRef]>,
    id: u64,
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
}

struct FactTable {
    next_id: AtomicU64,
    stored_bytes: AtomicUsize,
    shards: [RwLock<HashMap<u64, Vec<StoredFact>>>; SHARDS],
}

static TABLE: OnceLock<FactTable> = OnceLock::new();

fn table() -> &'static FactTable {
    TABLE.get_or_init(|| FactTable {
        next_id: AtomicU64::new(1),
        stored_bytes: AtomicUsize::new(0),
        shards: std::array::from_fn(|_| RwLock::new(HashMap::default())),
    })
}

fn fresh_id() -> u64 {
    table().next_id.fetch_add(1, Ordering::Relaxed)
}

fn bucket_hash(bytes: &[u8], deps: &[FactRef]) -> u64 {
    let mut h = k1::hash::Fixed::default();
    bytes.hash(&mut h);
    deps.hash(&mut h);
    h.finish()
}

struct LookupHit {
    id: u64,
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
}

fn lookup(bytes: &[u8], deps: &[FactRef]) -> Option<LookupHit> {
    let t = table();
    let h = bucket_hash(bytes, deps);
    let shard = &t.shards[(h as usize) & (SHARDS - 1)];
    let guard = shard.read().ok()?;
    let list = guard.get(&h)?;
    list.iter()
        .find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps)
        .map(|f| LookupHit { id: f.id, steps: f.steps, op: f.op, block: f.block.clone() })
}

fn insert(
    bytes: &[u8],
    deps: &[FactRef],
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
) -> u64 {
    let t = table();
    let size = bytes.len() + std::mem::size_of_val(deps) + block.as_ref().map_or(0, |b| b.approx_bytes());
    if size > MAX_ENTRY_BYTES {
        return fresh_id();
    }
    let h = bucket_hash(bytes, deps);
    let shard = &t.shards[(h as usize) & (SHARDS - 1)];
    // Fast read check before taking the write lock.
    if let Ok(guard) = shard.read()
        && let Some(list) = guard.get(&h)
        && let Some(found) = list.iter().find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps)
    {
        return found.id;
    }
    if t.stored_bytes.load(Ordering::Relaxed) + size > MAX_TABLE_BYTES {
        return fresh_id();
    }
    let Ok(mut guard) = shard.write() else {
        return fresh_id();
    };
    let list = guard.entry(h).or_default();
    if let Some(found) = list.iter().find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps) {
        return found.id;
    }
    let id = fresh_id();
    t.stored_bytes.fetch_add(size, Ordering::Relaxed);
    list.push(StoredFact {
        bytes: bytes.into(),
        deps: deps.into(),
        id,
        steps,
        op,
        block,
    });
    id
}

#[derive(Clone, Copy)]
struct CanonNode {
    tag: Tag,
    loose_bvars: u32,
    free: u64,
    operands: [u32; 4],
    arg_start: u32,
    arg_len: u32,
    is_inside: bool,
}

#[derive(Clone)]
enum CanonField {
    Plain(u32),
    Rec {
        member: u16,
        tele: Vec<u32>,
        indices: Vec<u32>,
    },
}

#[derive(Clone)]
enum CanonKind {
    Ind,
    Struct { params: usize, fields: usize },
    StructProj { ctor_off: u32, params: usize, field: usize },
    CoInd,
    Ctor { rec_off: u32, minor: usize, fields: Vec<CanonField> },
    Rec { first_off: u32, params: usize, prefix: usize, indices: usize },
    Corec { params: usize, fields: usize },
    Proj { corec_off: u32, target: usize, field: usize, shape: CanonField },
}

#[derive(Clone)]
struct CanonEntry {
    params: u16,
    ty: u32,
    kind: CanonKind,
}

struct BlockTemplate {
    levels: Vec<LevelExpr>,
    total_offsets: u32,
    nodes: Vec<CanonNode>,
    args: Vec<u32>,
    entries: Vec<CanonEntry>,
}

fn sum_level_offsets(levels: &[LevelExpr]) -> Option<u32> {
    let mut total = 0u32;
    for l in levels {
        let n = u32::try_from(l.offsets().len()).ok()?;
        total = total.checked_add(n)?;
    }
    Some(total)
}

impl BlockTemplate {
    fn approx_bytes(&self) -> usize {
        self.levels.len() * 32
            + self.nodes.len() * size_of::<CanonNode>()
            + self.args.len() * 4
            + self.entries.len() * 64
    }
}

/// Captures the canonical form of a declaration or nominal block relative to an
/// arena's committed prefix before `limit`.
struct Encoder<'a> {
    db: &'a Arena,
    limit: u32,
    max_bytes: usize,
    scratch: &'a mut FactScratch,
}

impl<'a> Encoder<'a> {
    fn start(db: &'a Arena, scratch: &'a mut FactScratch, limit: u32, max_bytes: usize) -> Self {
        scratch.bytes.clear();
        scratch.constants.clear();
        scratch.deps.clear();
        scratch.listed.clear();
        scratch.pending.clear();
        if scratch.places.len() < db.nodes.len() {
            scratch.places.resize(db.nodes.len(), 0);
        }
        scratch.base = scratch.base.wrapping_add(std::mem::take(&mut scratch.next));
        if scratch.base.checked_add(db.nodes.len() as u32 + 1).is_none() {
            scratch.places.fill(0);
            scratch.base = 0;
        }
        Self { db, limit, max_bytes, scratch }
    }

    fn number(&mut self, n: impl Into<u64>) {
        let mut n = n.into();
        while n > 127 {
            self.scratch.bytes.push(n as u8 | 128);
            n >>= 7;
        }
        self.scratch.bytes.push(n as u8);
    }

    fn level_expr(&mut self, l: &LevelExpr) {
        self.number(l.floor());
        self.number(l.offsets().len() as u64);
        for &(p, k) in l.offsets() {
            self.number(p);
            self.number(k);
        }
    }

    fn level(&mut self, l: u32) -> bool {
        let Some(l) = self.db.levels.get(l as usize) else { return false };
        self.level_expr(l);
        true
    }

    fn place(&self, e: E) -> Option<u32> {
        self.scratch.places[e.0 as usize]
            .checked_sub(self.scratch.base)
            .filter(|&n| n > 0)
    }

    fn term(&mut self, root: E) -> bool {
        self.scratch.pending.push(root);
        while let Some(&e) = self.scratch.pending.last() {
            if self.scratch.bytes.len() > self.max_bytes {
                self.scratch.pending.clear();
                return false;
            }
            if self.place(e).is_some() {
                self.scratch.pending.pop();
                continue;
            }
            let node = self.db.node(e);
            let waiting = self.scratch.pending.len();
            for x in node.children() {
                if self.place(x).is_none() {
                    self.scratch.pending.push(x);
                }
            }
            if self.scratch.pending.len() != waiting {
                continue;
            }
            self.scratch.pending.pop();
            self.scratch.next += 1;
            self.scratch.bytes.push(node.tag as u8);
            let [a, b, ..] = node.operands;
            match node.tag {
                Var => self.number(a),
                NatLit => self.number(wide(a, b)),
                Const => {
                    if a >= self.limit {
                        self.scratch.pending.clear();
                        return false;
                    }
                    let place = match self.scratch.listed.get(&a) {
                        Some(&p) => p,
                        None => {
                            let Some(entry) = self.db.prefix.get(a as usize) else {
                                self.scratch.pending.clear();
                                return false;
                            };
                            let Some(fact) = entry.fact else {
                                self.scratch.pending.clear();
                                return false;
                            };
                            let p = self.scratch.constants.len() as u32;
                            self.scratch.listed.insert(a, p);
                            self.scratch.constants.push(a);
                            self.scratch.deps.push(fact);
                            p
                        }
                    };
                    let levels = self.db.arguments(node);
                    self.number(place);
                    self.number(levels.len() as u64);
                    for &l in levels {
                        if !self.level(l) {
                            self.scratch.pending.clear();
                            return false;
                        }
                    }
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.number(words.len() as u64);
                    for &w in words {
                        self.number(w);
                    }
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    if !self.level(a) {
                        self.scratch.pending.clear();
                        return false;
                    }
                }
                _ => {
                    for x in node.children() {
                        let back = self.scratch.next - self.place(x).unwrap();
                        self.number(back);
                    }
                }
            }
            self.scratch.places[e.0 as usize] = self.scratch.base + self.scratch.next;
        }
        self.scratch.bytes.push(END);
        let back = self.scratch.next - self.place(root).unwrap();
        self.number(back);
        self.scratch.bytes.len() <= self.max_bytes
    }

    fn terms(&mut self, xs: &[E]) -> bool {
        self.number(xs.len() as u64);
        xs.iter().all(|&x| self.term(x))
    }

    fn fields(&mut self, fields: &[check::FieldDecl]) -> bool {
        self.number(fields.len() as u64);
        for f in fields {
            match f {
                check::FieldDecl::Plain(ty) => {
                    self.scratch.bytes.push(0);
                    if !self.term(*ty) { return false; }
                }
                check::FieldDecl::Rec { member, tele, indices } => {
                    self.scratch.bytes.push(1);
                    self.number(*member);
                    if !self.terms(tele) || !self.terms(indices) { return false; }
                }
            }
        }
        true
    }

    fn simple(&mut self, params: u16, decl: check::Decl) -> bool {
        let kind = match decl {
            check::Decl::Axiom(_) => KIND_AXIOM,
            check::Decl::Def(..) => KIND_DEF,
            check::Decl::Theorem(..) => KIND_THEOREM,
        };
        self.scratch.bytes.push(kind);
        self.number(params);
        match decl {
            check::Decl::Axiom(ty) => self.term(ty),
            check::Decl::Def(ty, body) | check::Decl::Theorem(ty, body) => {
                self.term(ty) && self.term(body)
            }
        }
    }

    fn ind(&mut self, b: &check::IndBlock) -> bool {
        self.scratch.bytes.push(KIND_IND);
        self.scratch.bytes.push(u8::from(b.eta));
        self.number(b.univ_params);
        if !self.terms(&b.params) { return false; }
        self.number(b.members.len() as u64);
        for m in &b.members {
            if !self.terms(&m.indices) { return false; }
            self.level_expr(&m.sort);
            self.number(m.ctors.len() as u64);
            for c in &m.ctors {
                if !self.fields(&c.fields) || !self.terms(&c.result_indices) { return false; }
            }
        }
        self.scratch.bytes.len() <= self.max_bytes
    }

    fn coind(&mut self, b: &check::CoIndDecl) -> bool {
        self.scratch.bytes.push(KIND_COIND);
        self.number(b.univ_params);
        if !self.terms(&b.params) || !self.terms(&b.indices) { return false; }
        self.level_expr(&b.sort);
        self.fields(&b.fields) && self.scratch.bytes.len() <= self.max_bytes
    }
}

struct BlockCapture<'a> {
    db: &'a Arena,
    start: u32,
    end: u32,
    const_places: &'a HashMap<u32, u32>,
    level_map: HashMap<u32, u32>,
    node_map: HashMap<E, u32>,
    levels: Vec<LevelExpr>,
    nodes: Vec<CanonNode>,
    args: Vec<u32>,
}

impl<'a> BlockCapture<'a> {
    fn level(&mut self, l: u32) -> Option<u32> {
        if let Some(&i) = self.level_map.get(&l) {
            return Some(i);
        }
        let expr = self.db.levels.get(l as usize)?.clone();
        let i = self.levels.len() as u32;
        self.levels.push(expr);
        self.level_map.insert(l, i);
        Some(i)
    }

    fn expr(&mut self, root: E) -> Option<u32> {
        if let Some(&i) = self.node_map.get(&root) {
            return Some(i);
        }
        let mut stack = vec![root];
        while let Some(&e) = stack.last() {
            if self.node_map.contains_key(&e) {
                stack.pop();
                continue;
            }
            let node = self.db.node(e);
            let before = stack.len();
            for child in node.children() {
                if !self.node_map.contains_key(&child) {
                    stack.push(child);
                }
            }
            if stack.len() != before {
                continue;
            }
            stack.pop();
            let mut operands = [0; 4];
            let mut is_inside = false;
            let arg_start = self.args.len() as u32;
            let mut arg_len = 0u32;
            match node.tag {
                Var => operands[0] = node.operands[0],
                NatLit => {
                    operands[0] = node.operands[0];
                    operands[1] = node.operands[1];
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.args.extend_from_slice(words);
                    arg_len = words.len() as u32;
                }
                Const => {
                    let id = node.operands[0];
                    if id >= self.start && id < self.end {
                        is_inside = true;
                        operands[0] = id - self.start;
                    } else {
                        operands[0] = *self.const_places.get(&id)?;
                    }
                    let ls = self.db.arguments(node);
                    for &l in ls {
                        let mapped = self.level(l)?;
                        self.args.push(mapped);
                    }
                    arg_len = ls.len() as u32;
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    operands[0] = self.level(node.operands[0])?;
                }
                _ => {
                    for (slot, child) in operands.iter_mut().zip(node.children()) {
                        *slot = self.node_map[&child];
                    }
                }
            }
            let idx = self.nodes.len() as u32;
            self.nodes.push(CanonNode {
                tag: node.tag,
                loose_bvars: node.loose_bvars,
                free: node.free,
                operands,
                arg_start,
                arg_len,
                is_inside,
            });
            self.node_map.insert(e, idx);
        }
        self.node_map.get(&root).copied()
    }

    fn field(&mut self, f: &check::FieldDecl) -> Option<CanonField> {
        Some(match f {
            check::FieldDecl::Plain(ty) => CanonField::Plain(self.expr(*ty)?),
            check::FieldDecl::Rec { member, tele, indices } => CanonField::Rec {
                member: *member,
                tele: tele.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
                indices: indices.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
            },
        })
    }

    fn capture(db: &'a Arena, range: std::ops::Range<u32>, const_places: &'a HashMap<u32, u32>) -> Option<Arc<BlockTemplate>> {
        let mut cap = Self {
            db,
            start: range.start,
            end: range.end,
            const_places,
            level_map: HashMap::default(),
            node_map: HashMap::default(),
            levels: Vec::new(),
            nodes: Vec::new(),
            args: Vec::new(),
        };
        let mut entries = Vec::with_capacity((range.end - range.start) as usize);
        for id in range.clone() {
            let entry = db.prefix.get(id as usize)?;
            if entry.body.is_some() { return None; }
            let ty = cap.expr(entry.ty)?;
            let kind = match db.kinds.get(&id)? {
                check::Kind::Ind => CanonKind::Ind,
                &check::Kind::Struct { params, fields } => CanonKind::Struct { params, fields },
                &check::Kind::StructProj { ctor, params, field } => CanonKind::StructProj {
                    ctor_off: ctor.checked_sub(range.start)?,
                    params,
                    field,
                },
                check::Kind::CoInd => CanonKind::CoInd,
                check::Kind::Ctor { rec, minor, fields } => CanonKind::Ctor {
                    rec_off: rec.checked_sub(range.start)?,
                    minor: *minor,
                    fields: fields.iter().map(|f| cap.field(f)).collect::<Option<_>>()?,
                },
                &check::Kind::Rec { first, params, prefix, indices } => CanonKind::Rec {
                    first_off: first.checked_sub(range.start)?,
                    params,
                    prefix,
                    indices,
                },
                &check::Kind::Corec { params, fields } => CanonKind::Corec { params, fields },
                check::Kind::Proj { corec, target, field, shape } => CanonKind::Proj {
                    corec_off: corec.checked_sub(range.start)?,
                    target: *target,
                    field: *field,
                    shape: cap.field(shape)?,
                },
            };
            entries.push(CanonEntry { params: entry.params, ty, kind });
        }
        let total_offsets = sum_level_offsets(&cap.levels)?;
        Some(Arc::new(BlockTemplate {
            levels: cap.levels,
            total_offsets,
            nodes: cap.nodes,
            args: cap.args,
            entries,
        }))
    }
}

impl Arena {
    fn facts_allowed(&self) -> bool {
        !self.no_fact_cache && self.doubts.is_none() && !crate::tally::active()
    }

    /// Try to accept `decl` from the exact-structural process table without
    /// re-checking it. Returns `Ok(Some(id))` on a verified hit, `Ok(None)` on
    /// a miss (meaning the caller must run the full checker), or `Err(...)` if
    /// publishing at the next slot is impossible (e.g. gap full).
    pub(super) fn try_take_over_simple(
        &mut self,
        params: u16,
        decl: check::Decl,
        fuel: &mut Fuel,
    ) -> Result<Option<u32>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let id = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        id.checked_add(1).ok_or(Error::Overflow)?;
        let max_bytes = if matches!(decl, check::Decl::Theorem(..)) {
            MAX_THEOREM_BYTES
        } else {
            MAX_ENTRY_BYTES
        };
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, id, max_bytes).simple(params, decl);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let resolved_op = found.as_ref().and_then(|hit| hit.op).map(|op| match op {
            CanonOp::None => None,
            CanonOp::Mul => Some(check::fast::Op::Mul),
            CanonOp::Pow => Some(check::fast::Op::Pow),
            CanonOp::DivMod => Some(check::fast::Op::DivMod),
            CanonOp::Digit => Some(check::fast::Op::Digit),
            CanonOp::Word { family_place, op } => {
                Some(check::fast::Op::Word(scratch.constants[family_place as usize], op))
            }
        });
        self.fact_scratch = scratch;
        let Some(hit) = found else {
            return Ok(None);
        };
        if fuel.remaining() < hit.steps {
            return Ok(None);
        }
        if !self.prefix.fits(1) {
            return Err(Error::InvalidBlock);
        }
        let charge = usize::try_from(hit.steps).map_err(|_| Error::Fuel)?;
        fuel.charge(charge)?;
        let (ty, body, entry_fact) = match decl {
            check::Decl::Axiom(ty) => (ty, None, FactRef { id: hit.id, offset: 0 }),
            check::Decl::Def(ty, b) => (ty, Some(b), FactRef { id: hit.id, offset: 0 }),
            check::Decl::Theorem(ty, _) => {
                // Published theorems have identical semantics to `Axiom(ty)` (`body: None`).
                // Assign the `Axiom(ty)` entry fact so importers of `Axiom(ty)` share it.
                let ax_id = self.record_axiom_fact(id, params, ty, hit.steps);
                (ty, None, FactRef { id: ax_id, offset: 0 })
            }
        };
        let opaque = matches!(decl, check::Decl::Theorem(..));
        self.prefix.push(check::Entry { params, opaque, ty, body, fact: Some(entry_fact), steps: hit.steps })?;
        self.steps += hit.steps;
        self.checkpoint = None;
        self.undo = None;
        if body.is_some() {
            match resolved_op {
                None => self.recognize(id),
                Some(None) => {}
                Some(Some(op)) => {
                    if let check::fast::Op::Word(family, wop) = op {
                        self.register_word_op(id, family, wop);
                    } else {
                        self.fast.insert(id, op);
                    }
                }
            }
        }
        Ok(Some(id))
    }

    /// Record an accepted `Axiom(ty)` fact and return its `FactId`.
    fn record_axiom_fact(&mut self, limit: u32, params: u16, ty: E, sort_steps: u64) -> u64 {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, limit, MAX_ENTRY_BYTES)
            .simple(params, check::Decl::Axiom(ty));
        let id = if ok {
            insert(&scratch.bytes, &scratch.deps, sort_steps, None, None)
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        id
    }

    /// Record a freshly checked simple declaration in the process table and
    /// attach its [`FactRef`] to `prefix[id]`.
    pub(super) fn record_simple(
        &mut self,
        id: u32,
        params: u16,
        decl: check::Decl,
        sort_steps: u64,
        total_steps: u64,
    ) {
        let (fact_id, entry_steps) = match decl {
            check::Decl::Axiom(ty) => (self.record_axiom_fact(id, params, ty, total_steps), total_steps),
            check::Decl::Def(..) => {
                let mut scratch = std::mem::take(&mut self.fact_scratch);
                let ok = Encoder::start(self, &mut scratch, id, MAX_ENTRY_BYTES)
                    .simple(params, decl);
                let canon_op = match self.fast.get(&id).copied() {
                    None => Some(CanonOp::None),
                    Some(check::fast::Op::Mul) => Some(CanonOp::Mul),
                    Some(check::fast::Op::Pow) => Some(CanonOp::Pow),
                    Some(check::fast::Op::DivMod) => Some(CanonOp::DivMod),
                    Some(check::fast::Op::Digit) => Some(CanonOp::Digit),
                    Some(check::fast::Op::Word(family, op)) => scratch
                        .listed
                        .get(&family)
                        .map(|&family_place| CanonOp::Word { family_place, op }),
                };
                let fid = if ok {
                    insert(&scratch.bytes, &scratch.deps, total_steps, canon_op, None)
                } else {
                    fresh_id()
                };
                self.fact_scratch = scratch;
                (fid, total_steps)
            }
            check::Decl::Theorem(ty, _) => {
                // Optionally cache small theorem proofs for live-tactic importers.
                let mut scratch = std::mem::take(&mut self.fact_scratch);
                let ok = Encoder::start(self, &mut scratch, id, MAX_THEOREM_BYTES)
                    .simple(params, decl);
                if ok {
                    let _ = insert(&scratch.bytes, &scratch.deps, total_steps, None, None);
                }
                self.fact_scratch = scratch;
                // The published entry is opaque (`body: None`), identical to `Axiom(ty)`.
                (self.record_axiom_fact(id, params, ty, sort_steps), sort_steps)
            }
        };
        if let Some(entry) = self.prefix.get_mut(id as usize) {
            entry.fact = Some(FactRef { id: fact_id, offset: 0 });
            entry.steps = entry_steps;
        }
    }

    /// Try to accept an `IndBlock` or `CoIndDecl` from the process table.
    pub(super) fn try_take_over_ind(
        &mut self,
        b: &check::IndBlock,
        fuel: &mut Fuel,
    ) -> Result<Option<std::ops::Range<u32>>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let start = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, start, MAX_ENTRY_BYTES).ind(b);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let res = match found {
            Some(LookupHit { id: fact_id, steps, block: Some(template), .. })
                if fuel.remaining() >= steps =>
            {
                self.instantiate_block(start, fact_id, steps, &template, &mut scratch, fuel)
                    .map(Some)
            }
            _ => Ok(None),
        };
        self.fact_scratch = scratch;
        res
    }

    pub(super) fn try_take_over_coind(
        &mut self,
        b: &check::CoIndDecl,
        fuel: &mut Fuel,
    ) -> Result<Option<std::ops::Range<u32>>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let start = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, start, MAX_ENTRY_BYTES).coind(b);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let res = match found {
            Some(LookupHit { id: fact_id, steps, block: Some(template), .. })
                if fuel.remaining() >= steps =>
            {
                self.instantiate_block(start, fact_id, steps, &template, &mut scratch, fuel)
                    .map(Some)
            }
            _ => Ok(None),
        };
        self.fact_scratch = scratch;
        res
    }

    fn check_canon_growth(
        &self,
        levels: usize,
        total_offsets: u32,
        nodes: usize,
        args: usize,
    ) -> Result<()> {
        growth(self.levels.len(), levels)?;
        self.offsets.checked_add(total_offsets).ok_or(Error::Overflow)?;
        growth(self.nodes.len(), nodes)?;
        growth(self.args.len(), args)?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn instantiate_canon_nodes_into(
        &mut self,
        start: u32,
        levels: &[LevelExpr],
        nodes: &[CanonNode],
        args: &[u32],
        constants: &[u32],
        lvl_map: &mut Vec<LevelId>,
        node_map: &mut Vec<E>,
        ls_buf: &mut Vec<u32>,
    ) -> Result<Option<u32>> {
        lvl_map.clear();
        lvl_map.reserve(levels.len());
        for l in levels {
            lvl_map.push(self.intern_level(l)?);
        }
        if self.intern.is_none() {
            debug_assert!(self.undo.is_none());
            self.nodes.reserve(nodes.len());
            self.args.reserve(args.len());
            let base = self.nodes.len() as u32;
            for cn in nodes {
                let operands = match cn.tag {
                    Var => [cn.operands[0], 0, 0, 0],
                    NatLit => [cn.operands[0], cn.operands[1], 0, 0],
                    NatBig => {
                        let s = cn.arg_start as usize;
                        let len = cn.arg_len;
                        let dst_start = self.args.len() as u32;
                        self.args.extend_from_slice(&args[s..s + len as usize]);
                        [0, dst_start, len, 0]
                    }
                    Const => {
                        let cid = if cn.is_inside {
                            start + cn.operands[0]
                        } else {
                            constants[cn.operands[0] as usize]
                        };
                        let len = cn.arg_len;
                        if len == 0 {
                            [cid, 0, 0, 0]
                        } else {
                            let s = cn.arg_start as usize;
                            let dst_start = self.args.len() as u32;
                            self.args.extend(
                                args[s..s + len as usize].iter().map(|&li| lvl_map[li as usize].0),
                            );
                            [cid, dst_start, len, 0]
                        }
                    }
                    Sort | Unit | Triv | Empty | SEmpty => {
                        [lvl_map[cn.operands[0] as usize].0, 0, 0, 0]
                    }
                    Nat | Zero => [0; 4],
                    Fst | Snd | Squash | UnsquashEmpty | Succ => {
                        [base + cn.operands[0], 0, 0, 0]
                    }
                    Pi | Lam | App | Sigma | Refl | SRefl | MkSquash | ElimEmpty | ElimSEmpty => {
                        [base + cn.operands[0], base + cn.operands[1], 0, 0]
                    }
                    Pair | Id | SEq | J | ElimSquash => {
                        [base + cn.operands[0], base + cn.operands[1], base + cn.operands[2], 0]
                    }
                    ElimNat => [
                        base + cn.operands[0],
                        base + cn.operands[1],
                        base + cn.operands[2],
                        base + cn.operands[3],
                    ],
                };
                self.nodes.push(Node {
                    tag: cn.tag,
                    loose_bvars: cn.loose_bvars,
                    free: cn.free,
                    operands,
                });
            }
            return Ok(Some(base));
        }
        node_map.clear();
        node_map.reserve(nodes.len());
        for cn in nodes {
            let id = match cn.tag {
                Var => self.push_with_meta(Var, [cn.operands[0], 0, 0, 0], &[], cn.loose_bvars, cn.free)?,
                NatLit => self.push_with_meta(NatLit, [cn.operands[0], cn.operands[1], 0, 0], &[], cn.loose_bvars, cn.free)?,
                NatBig => {
                    let s = cn.arg_start as usize;
                    let e = s + cn.arg_len as usize;
                    self.push_with_meta(NatBig, [0; 4], &args[s..e], cn.loose_bvars, cn.free)?
                }
                Const => {
                    let cid = if cn.is_inside {
                        start + cn.operands[0]
                    } else {
                        constants[cn.operands[0] as usize]
                    };
                    if cn.arg_len == 0 {
                        self.push_with_meta(Const, [cid, 0, 0, 0], &[], cn.loose_bvars, cn.free)?
                    } else {
                        let s = cn.arg_start as usize;
                        let e = s + cn.arg_len as usize;
                        ls_buf.clear();
                        ls_buf.extend(args[s..e].iter().map(|&li| lvl_map[li as usize].0));
                        self.push_with_meta(Const, [cid, 0, 0, 0], ls_buf, cn.loose_bvars, cn.free)?
                    }
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    self.push_with_meta(cn.tag, [lvl_map[cn.operands[0] as usize].0, 0, 0, 0], &[], cn.loose_bvars, cn.free)?
                }
                Nat | Zero => self.push_with_meta(cn.tag, [0; 4], &[], cn.loose_bvars, cn.free)?,
                Fst | Snd | Squash | UnsquashEmpty | Succ => self.push_with_meta(
                    cn.tag,
                    [node_map[cn.operands[0] as usize].0, 0, 0, 0],
                    &[],
                    cn.loose_bvars,
                    cn.free,
                )?,
                Pi | Lam | App | Sigma | Refl | SRefl | MkSquash | ElimEmpty | ElimSEmpty => {
                    self.push_with_meta(
                        cn.tag,
                        [node_map[cn.operands[0] as usize].0, node_map[cn.operands[1] as usize].0, 0, 0],
                        &[],
                        cn.loose_bvars,
                        cn.free,
                    )?
                }
                Pair | Id | SEq | J | ElimSquash => self.push_with_meta(
                    cn.tag,
                    [
                        node_map[cn.operands[0] as usize].0,
                        node_map[cn.operands[1] as usize].0,
                        node_map[cn.operands[2] as usize].0,
                        0,
                    ],
                    &[],
                    cn.loose_bvars,
                    cn.free,
                )?,
                ElimNat => self.push_with_meta(
                    cn.tag,
                    [
                        node_map[cn.operands[0] as usize].0,
                        node_map[cn.operands[1] as usize].0,
                        node_map[cn.operands[2] as usize].0,
                        node_map[cn.operands[3] as usize].0,
                    ],
                    &[],
                    cn.loose_bvars,
                    cn.free,
                )?,
            };
            node_map.push(id);
        }
        Ok(None)
    }

    fn instantiate_block(
        &mut self,
        start: u32,
        fact_id: u64,
        steps: u64,
        template: &BlockTemplate,
        scratch: &mut FactScratch,
        fuel: &mut Fuel,
    ) -> Result<std::ops::Range<u32>> {
        let width = template.entries.len();
        let width_u32 = u32::try_from(width).map_err(|_| Error::Overflow)?;
        let end = start.checked_add(width_u32).ok_or(Error::Overflow)?;
        end.checked_add(1).ok_or(Error::Overflow)?;
        if !self.prefix.fits(width) {
            return Err(Error::InvalidBlock);
        }
        let charge = usize::try_from(steps).map_err(|_| Error::Fuel)?;
        self.check_canon_growth(
            template.levels.len(),
            template.total_offsets,
            template.nodes.len(),
            template.args.len(),
        )?;
        fuel.charge(charge)?;
        self.checkpoint = None;
        self.undo = None;
        let flat_base = self.instantiate_canon_nodes_into(
            start,
            &template.levels,
            &template.nodes,
            &template.args,
            &scratch.constants,
            &mut scratch.lvl_map,
            &mut scratch.node_map,
            &mut scratch.ls_buf,
        )?;
        let nmap = NodeMap::new(flat_base, &scratch.node_map);
        self.steps += steps;
        for (off, ce) in template.entries.iter().enumerate() {
            let slot = start + off as u32;
            let fact = u16::try_from(off).ok().map(|offset| FactRef { id: fact_id, offset });
            let ty = nmap.get(ce.ty);
            let kind = instantiate_kind(start, &ce.kind, nmap);
            self.prefix.push(check::Entry {
                params: ce.params,
                opaque: false,
                ty,
                body: None,
                fact,
                steps: if off == 0 { steps } else { 0 },
            })?;
            self.kinds.insert(slot, kind);
        }
        Ok(start..end)
    }

    pub(super) fn record_ind(
        &mut self,
        b: &check::IndBlock,
        range: std::ops::Range<u32>,
        steps: u64,
    ) {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, range.start, MAX_ENTRY_BYTES).ind(b);
        let fact_id = if ok
            && let Some(template) = BlockCapture::capture(self, range.clone(), &scratch.listed)
        {
            insert(&scratch.bytes, &scratch.deps, steps, None, Some(template))
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        self.stamp_block_facts(range, fact_id, steps);
    }

    pub(super) fn record_coind(
        &mut self,
        b: &check::CoIndDecl,
        range: std::ops::Range<u32>,
        steps: u64,
    ) {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, range.start, MAX_ENTRY_BYTES).coind(b);
        let fact_id = if ok
            && let Some(template) = BlockCapture::capture(self, range.clone(), &scratch.listed)
        {
            insert(&scratch.bytes, &scratch.deps, steps, None, Some(template))
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        self.stamp_block_facts(range, fact_id, steps);
    }

    fn stamp_block_facts(&mut self, range: std::ops::Range<u32>, fact_id: u64, steps: u64) {
        for (off, slot) in range.enumerate() {
            if let Some(entry) = self.prefix.get_mut(slot as usize) {
                entry.fact = u16::try_from(off).ok().map(|offset| FactRef { id: fact_id, offset });
                entry.steps = if off == 0 { steps } else { 0 };
            }
        }
    }
}

#[derive(Clone, Copy)]
enum NodeMap<'a> {
    Flat(u32),
    Mapped(&'a [E]),
}

impl<'a> NodeMap<'a> {
    #[inline]
    fn new(flat_base: Option<u32>, node_map: &'a [E]) -> Self {
        match flat_base {
            Some(base) => Self::Flat(base),
            None => Self::Mapped(node_map),
        }
    }
    #[inline]
    fn get(self, idx: u32) -> E {
        match self {
            Self::Flat(base) => E(base + idx),
            Self::Mapped(map) => map[idx as usize],
        }
    }
}

fn instantiate_field(cf: &CanonField, nmap: NodeMap<'_>) -> check::FieldDecl {
    match cf {
        CanonField::Plain(t) => check::FieldDecl::Plain(nmap.get(*t)),
        CanonField::Rec { member, tele, indices } => check::FieldDecl::Rec {
            member: *member,
            tele: tele.iter().map(|&t| nmap.get(t)).collect(),
            indices: indices.iter().map(|&t| nmap.get(t)).collect(),
        },
    }
}

fn instantiate_kind(start: u32, ck: &CanonKind, nmap: NodeMap<'_>) -> check::Kind {
    match ck {
        CanonKind::Ind => check::Kind::Ind,
        &CanonKind::Struct { params, fields } => check::Kind::Struct { params, fields },
        &CanonKind::StructProj { ctor_off, params, field } => {
            check::Kind::StructProj { ctor: start + ctor_off, params, field }
        }
        CanonKind::CoInd => check::Kind::CoInd,
        CanonKind::Ctor { rec_off, minor, fields } => check::Kind::Ctor {
            rec: start + *rec_off,
            minor: *minor,
            fields: fields.iter().map(|f| instantiate_field(f, nmap)).collect(),
        },
        &CanonKind::Rec { first_off, params, prefix, indices } => {
            check::Kind::Rec { first: start + first_off, params, prefix, indices }
        }
        &CanonKind::Corec { params, fields } => check::Kind::Corec { params, fields },
        CanonKind::Proj { corec_off, target, field: f, shape } => check::Kind::Proj {
            corec: start + *corec_off,
            target: *target,
            field: *f,
            shape: instantiate_field(shape, nmap),
        },
    }
}

/// Cap per-entry direct capture size so giant generated tables fall back to the
/// regular wire/table path instead of holding large templates in memory.
const MAX_CAPTURE_NODES: usize = 8192;

/// Source-level nominal block reconstructed alongside [`Arena::import_verified_block`]
/// so callers can register block metadata without walking `k1::Decl`.
#[derive(Debug, Clone)]
pub enum CheckedBlock {
    Ind(check::IndBlock),
    CoInd(Box<check::CoIndDecl>),
}

#[derive(Clone)]
struct CanonCtorDecl {
    fields: Box<[CanonField]>,
    result_indices: Box<[u32]>,
}

#[derive(Clone)]
struct CanonIndDecl {
    indices: Box<[u32]>,
    sort: LevelExpr,
    ctors: Box<[CanonCtorDecl]>,
}

#[derive(Clone)]
enum CanonBlockSource {
    Ind {
        eta: bool,
        univ_params: u16,
        params: Box<[u32]>,
        members: Box<[CanonIndDecl]>,
    },
    CoInd {
        univ_params: u16,
        params: Box<[u32]>,
        indices: Box<[u32]>,
        sort: LevelExpr,
        fields: Box<[CanonField]>,
    },
}

enum CheckedPayload {
    Term {
        params: u16,
        opaque: bool,
        ty: u32,
        body: Option<u32>,
        fact: FactRef,
        op: Option<CanonOp>,
    },
    Block {
        source: CanonBlockSource,
        entries: Box<[(CanonEntry, FactRef)]>,
    },
}

/// Opaque, kernel-minted snapshot of a committed declaration or nominal block
/// checked by an [`Arena`] in this process.
///
/// Only [`Arena::capture_checked_term`] and [`Arena::capture_checked_block`]
/// can construct a `CheckedEntry`. Another [`Arena`] can import it directly via
/// [`Arena::import_verified_term`] or [`Arena::import_verified_block`] without
/// wire decoding or `FactTable` lookups, provided every dependency maps
/// bijectively to a strictly preceding non-vacant slot carrying the exact same
/// `FactRef`.
pub struct CheckedEntry {
    deps: Box<[FactRef]>,
    levels: Box<[LevelExpr]>,
    total_offsets: u32,
    nodes: Box<[CanonNode]>,
    args: Box<[u32]>,
    payload: CheckedPayload,
    steps: u64,
}

impl std::fmt::Debug for CheckedEntry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedEntry")
            .field("deps", &self.deps.len())
            .field("nodes", &self.nodes.len())
            .field("is_block", &self.is_block())
            .field("steps", &self.steps)
            .finish()
    }
}

impl CheckedEntry {
    pub fn is_block(&self) -> bool {
        matches!(self.payload, CheckedPayload::Block { .. })
    }

    pub fn dep_count(&self) -> usize {
        self.deps.len()
    }
}

struct EntryCapture<'a> {
    db: &'a Arena,
    start: u32,
    end: u32,
    allow_inside: bool,
    dep_map: HashMap<u32, u32>,
    dep_slots: Vec<u32>,
    dep_facts: Vec<FactRef>,
    level_map: HashMap<u32, u32>,
    node_map: HashMap<E, u32>,
    levels: Vec<LevelExpr>,
    nodes: Vec<CanonNode>,
    args: Vec<u32>,
}

impl<'a> EntryCapture<'a> {
    fn new(db: &'a Arena, start: u32, end: u32, allow_inside: bool) -> Self {
        Self {
            db,
            start,
            end,
            allow_inside,
            dep_map: HashMap::default(),
            dep_slots: Vec::new(),
            dep_facts: Vec::new(),
            level_map: HashMap::default(),
            node_map: HashMap::default(),
            levels: Vec::new(),
            nodes: Vec::new(),
            args: Vec::new(),
        }
    }

    fn level(&mut self, l: u32) -> Option<u32> {
        if let Some(&i) = self.level_map.get(&l) {
            return Some(i);
        }
        let expr = self.db.levels.get(l as usize)?.clone();
        let i = self.levels.len() as u32;
        self.levels.push(expr);
        self.level_map.insert(l, i);
        Some(i)
    }

    fn dep_place(&mut self, cid: u32) -> Option<u32> {
        if let Some(&p) = self.dep_map.get(&cid) {
            return Some(p);
        }
        if cid >= self.start {
            return None;
        }
        let fact = self.db.prefix.get(cid as usize)?.fact?;
        let p = self.dep_slots.len() as u32;
        self.dep_map.insert(cid, p);
        self.dep_slots.push(cid);
        self.dep_facts.push(fact);
        Some(p)
    }

    fn expr(&mut self, root: E) -> Option<u32> {
        if let Some(&i) = self.node_map.get(&root) {
            return Some(i);
        }
        let mut stack = vec![root];
        while let Some(&e) = stack.last() {
            if self.node_map.contains_key(&e) {
                stack.pop();
                continue;
            }
            if self.nodes.len() >= MAX_CAPTURE_NODES {
                return None;
            }
            let node = self.db.node(e);
            let before = stack.len();
            for child in node.children() {
                if !self.node_map.contains_key(&child) {
                    stack.push(child);
                }
            }
            if stack.len() != before {
                continue;
            }
            stack.pop();
            let mut operands = [0; 4];
            let mut is_inside = false;
            let arg_start = self.args.len() as u32;
            let mut arg_len = 0u32;
            match node.tag {
                Var => operands[0] = node.operands[0],
                NatLit => {
                    operands[0] = node.operands[0];
                    operands[1] = node.operands[1];
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.args.extend_from_slice(words);
                    arg_len = words.len() as u32;
                }
                Const => {
                    let cid = node.operands[0];
                    if self.allow_inside && cid >= self.start && cid < self.end {
                        is_inside = true;
                        operands[0] = cid - self.start;
                    } else {
                        operands[0] = self.dep_place(cid)?;
                    }
                    let ls = self.db.arguments(node);
                    for &l in ls {
                        let mapped = self.level(l)?;
                        self.args.push(mapped);
                    }
                    arg_len = ls.len() as u32;
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    operands[0] = self.level(node.operands[0])?;
                }
                _ => {
                    for (slot, child) in operands.iter_mut().zip(node.children()) {
                        *slot = self.node_map[&child];
                    }
                }
            }
            let idx = self.nodes.len() as u32;
            self.nodes.push(CanonNode {
                tag: node.tag,
                loose_bvars: node.loose_bvars,
                free: node.free,
                operands,
                arg_start,
                arg_len,
                is_inside,
            });
            self.node_map.insert(e, idx);
        }
        self.node_map.get(&root).copied()
    }

    fn exprs(&mut self, xs: &[E]) -> Option<Box<[u32]>> {
        xs.iter().map(|&x| self.expr(x)).collect()
    }

    fn field(&mut self, f: &check::FieldDecl) -> Option<CanonField> {
        Some(match f {
            check::FieldDecl::Plain(ty) => CanonField::Plain(self.expr(*ty)?),
            check::FieldDecl::Rec { member, tele, indices } => CanonField::Rec {
                member: *member,
                tele: tele.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
                indices: indices.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
            },
        })
    }

    fn fields(&mut self, fs: &[check::FieldDecl]) -> Option<Box<[CanonField]>> {
        fs.iter().map(|f| self.field(f)).collect()
    }
}

impl Arena {
    fn verify_dep_slots(&self, limit: u32, expected: &[FactRef], dep_slots: &[u32]) -> bool {
        if expected.len() != dep_slots.len() {
            return false;
        }
        if dep_slots.len() <= 24 {
            for (idx, (&fact, &dst)) in expected.iter().zip(dep_slots).enumerate() {
                if dst >= limit {
                    return false;
                }
                let Some(existing) = self.prefix.get(dst as usize) else {
                    return false;
                };
                if existing.fact != Some(fact) {
                    return false;
                }
                if dep_slots[..idx].contains(&dst) {
                    return false;
                }
            }
            true
        } else {
            let mut seen = HashSet::with_capacity_and_hasher(dep_slots.len(), Default::default());
            for (&fact, &dst) in expected.iter().zip(dep_slots) {
                if dst >= limit || !seen.insert(dst) {
                    return false;
                }
                let Some(existing) = self.prefix.get(dst as usize) else {
                    return false;
                };
                if existing.fact != Some(fact) {
                    return false;
                }
            }
            true
        }
    }

    /// Mint an opaque [`CheckedEntry`] for a committed non-nominal declaration
    /// at `id`, returning the entry together with the source arena's external
    /// constant slot IDs in canonical dependency order.
    pub fn capture_checked_term(&self, id: u32) -> Option<(CheckedEntry, Vec<u32>)> {
        self.capture_checked_term_for_import(id, false)
    }

    /// Like [`Self::capture_checked_term`], with `as_axiom = true` capturing a
    /// committed `Theorem` (`body: None`, `fact: Some(axiom_fact)`) with
    /// `opaque: false` so downstream importers receive the exact `Decl::Axiom`
    /// entry shape.
    pub fn capture_checked_term_for_import(
        &self,
        id: u32,
        as_axiom: bool,
    ) -> Option<(CheckedEntry, Vec<u32>)> {
        if !self.facts_allowed() || self.kinds.contains_key(&id) {
            return None;
        }
        let entry = self.prefix.get(id as usize)?;
        if as_axiom && entry.body.is_some() {
            return None;
        }
        let fact = entry.fact?;
        let mut cap = EntryCapture::new(self, id, id + 1, false);
        let ty = cap.expr(entry.ty)?;
        let body = match entry.body {
            Some(b) => Some(cap.expr(b)?),
            None => None,
        };
        let op = if entry.body.is_some() {
            match self.fast.get(&id).copied() {
                None => Some(CanonOp::None),
                Some(check::fast::Op::Mul) => Some(CanonOp::Mul),
                Some(check::fast::Op::Pow) => Some(CanonOp::Pow),
                Some(check::fast::Op::DivMod) => Some(CanonOp::DivMod),
                Some(check::fast::Op::Digit) => Some(CanonOp::Digit),
                Some(check::fast::Op::Word(family, wop)) => cap
                    .dep_map
                    .get(&family)
                    .map(|&family_place| CanonOp::Word { family_place, op: wop }),
            }
        } else {
            None
        };
        let total_offsets = sum_level_offsets(&cap.levels)?;
        let checked = CheckedEntry {
            deps: cap.dep_facts.into_boxed_slice(),
            levels: cap.levels.into_boxed_slice(),
            total_offsets,
            nodes: cap.nodes.into_boxed_slice(),
            args: cap.args.into_boxed_slice(),
            payload: CheckedPayload::Term {
                params: entry.params,
                opaque: if as_axiom { false } else { entry.opaque },
                ty,
                body,
                fact,
                op,
            },
            steps: entry.steps,
        };
        Some((checked, cap.dep_slots))
    }

    /// Mint an opaque [`CheckedEntry`] for a committed nominal block spanning
    /// `range`, capturing both the block AST `source` and all generated entries.
    pub fn capture_checked_block(
        &self,
        range: std::ops::Range<u32>,
        source: &CheckedBlock,
    ) -> Option<(CheckedEntry, Vec<u32>)> {
        if !self.facts_allowed() || range.is_empty() {
            return None;
        }
        let steps = self.prefix.get(range.start as usize)?.steps;
        let mut cap = EntryCapture::new(self, range.start, range.end, true);
        let canon_source = match source {
            CheckedBlock::Ind(b) => {
                let params = cap.exprs(&b.params)?;
                let mut members = Vec::with_capacity(b.members.len());
                for m in &b.members {
                    let indices = cap.exprs(&m.indices)?;
                    let mut ctors = Vec::with_capacity(m.ctors.len());
                    for c in &m.ctors {
                        ctors.push(CanonCtorDecl {
                            fields: cap.fields(&c.fields)?,
                            result_indices: cap.exprs(&c.result_indices)?,
                        });
                    }
                    members.push(CanonIndDecl {
                        indices,
                        sort: m.sort.clone(),
                        ctors: ctors.into_boxed_slice(),
                    });
                }
                CanonBlockSource::Ind {
                    eta: b.eta,
                    univ_params: b.univ_params,
                    params,
                    members: members.into_boxed_slice(),
                }
            }
            CheckedBlock::CoInd(b) => CanonBlockSource::CoInd {
                univ_params: b.univ_params,
                params: cap.exprs(&b.params)?,
                indices: cap.exprs(&b.indices)?,
                sort: b.sort.clone(),
                fields: cap.fields(&b.fields)?,
            },
        };
        let mut entries = Vec::with_capacity((range.end - range.start) as usize);
        for id in range.clone() {
            let entry = self.prefix.get(id as usize)?;
            if entry.body.is_some() {
                return None;
            }
            let fact = entry.fact?;
            let ty = cap.expr(entry.ty)?;
            let kind = match self.kinds.get(&id)? {
                check::Kind::Ind => CanonKind::Ind,
                &check::Kind::Struct { params, fields } => CanonKind::Struct { params, fields },
                &check::Kind::StructProj { ctor, params, field } => CanonKind::StructProj {
                    ctor_off: ctor.checked_sub(range.start)?,
                    params,
                    field,
                },
                check::Kind::CoInd => CanonKind::CoInd,
                check::Kind::Ctor { rec, minor, fields } => CanonKind::Ctor {
                    rec_off: rec.checked_sub(range.start)?,
                    minor: *minor,
                    fields: fields.iter().map(|f| cap.field(f)).collect::<Option<_>>()?,
                },
                &check::Kind::Rec { first, params, prefix, indices } => CanonKind::Rec {
                    first_off: first.checked_sub(range.start)?,
                    params,
                    prefix,
                    indices,
                },
                &check::Kind::Corec { params, fields } => CanonKind::Corec { params, fields },
                check::Kind::Proj { corec, target, field, shape } => CanonKind::Proj {
                    corec_off: corec.checked_sub(range.start)?,
                    target: *target,
                    field: *field,
                    shape: cap.field(shape)?,
                },
            };
            entries.push((CanonEntry { params: entry.params, ty, kind }, fact));
        }
        let total_offsets = sum_level_offsets(&cap.levels)?;
        let checked = CheckedEntry {
            deps: cap.dep_facts.into_boxed_slice(),
            levels: cap.levels.into_boxed_slice(),
            total_offsets,
            nodes: cap.nodes.into_boxed_slice(),
            args: cap.args.into_boxed_slice(),
            payload: CheckedPayload::Block {
                source: canon_source,
                entries: entries.into_boxed_slice(),
            },
            steps,
        };
        Some((checked, cap.dep_slots))
    }

    /// Directly accept a previously checked non-nominal declaration into the
    /// next slot without wire decoding or `FactTable` lookup.
    ///
    /// Returns `Ok(None)` if verification preconditions do not hold (caller
    /// should fall back to regular decode + `add_checked`), or `Err` on slot
    /// gap overflow or payload kind mismatch.
    pub fn import_verified_term(
        &mut self,
        entry: &CheckedEntry,
        dep_slots: &[u32],
        fuel: u64,
    ) -> Result<Option<(u32, u16, check::Decl)>> {
        let CheckedPayload::Term { params, opaque, ty, body, fact, op } = &entry.payload else {
            return Err(Error::InvalidBlock);
        };
        if !self.facts_allowed() {
            return Ok(None);
        }
        let id = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        id.checked_add(1).ok_or(Error::Overflow)?;
        if fuel < entry.steps || !self.verify_dep_slots(id, &entry.deps, dep_slots) {
            return Ok(None);
        }
        if !self.prefix.fits(1) {
            return Err(Error::InvalidBlock);
        }
        self.check_canon_growth(
            entry.levels.len(),
            entry.total_offsets,
            entry.nodes.len(),
            entry.args.len(),
        )?;
        self.checkpoint = None;
        self.undo = None;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let res = self.instantiate_canon_nodes_into(
            id,
            &entry.levels,
            &entry.nodes,
            &entry.args,
            dep_slots,
            &mut scratch.lvl_map,
            &mut scratch.node_map,
            &mut scratch.ls_buf,
        );
        let (ty_id, body_id) = match res {
            Ok(flat_base) => {
                let nmap = NodeMap::new(flat_base, &scratch.node_map);
                (nmap.get(*ty), body.map(|b| nmap.get(b)))
            }
            Err(e) => {
                self.fact_scratch = scratch;
                return Err(e);
            }
        };
        self.fact_scratch = scratch;
        self.prefix.push(check::Entry {
            params: *params,
            opaque: *opaque,
            ty: ty_id,
            body: body_id,
            fact: Some(*fact),
            steps: entry.steps,
        })?;
        self.steps += entry.steps;
        if body_id.is_some() {
            match *op {
                None => self.recognize(id),
                Some(CanonOp::None) => {}
                Some(CanonOp::Mul) => { self.fast.insert(id, check::fast::Op::Mul); }
                Some(CanonOp::Pow) => { self.fast.insert(id, check::fast::Op::Pow); }
                Some(CanonOp::DivMod) => { self.fast.insert(id, check::fast::Op::DivMod); }
                Some(CanonOp::Digit) => { self.fast.insert(id, check::fast::Op::Digit); }
                Some(CanonOp::Word { family_place, op: wop }) => {
                    self.register_word_op(id, dep_slots[family_place as usize], wop);
                }
            }
        }
        let decl = match body_id {
            Some(b) => check::Decl::Def(ty_id, b),
            None => check::Decl::Axiom(ty_id),
        };
        Ok(Some((id, *params, decl)))
    }

    /// Directly accept a previously checked nominal block into the next slots
    /// without walking `k1::Decl` or looking up `FactTable`.
    pub fn import_verified_block(
        &mut self,
        entry: &CheckedEntry,
        dep_slots: &[u32],
        fuel: u64,
    ) -> Result<Option<(std::ops::Range<u32>, CheckedBlock)>> {
        let CheckedPayload::Block { source, entries } = &entry.payload else {
            return Err(Error::InvalidBlock);
        };
        if !self.facts_allowed() {
            return Ok(None);
        }
        let start = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        let width = entries.len();
        let width_u32 = u32::try_from(width).map_err(|_| Error::Overflow)?;
        let end = start.checked_add(width_u32).ok_or(Error::Overflow)?;
        end.checked_add(1).ok_or(Error::Overflow)?;
        if fuel < entry.steps || !self.verify_dep_slots(start, &entry.deps, dep_slots) {
            return Ok(None);
        }
        if !self.prefix.fits(width) {
            return Err(Error::InvalidBlock);
        }
        self.check_canon_growth(
            entry.levels.len(),
            entry.total_offsets,
            entry.nodes.len(),
            entry.args.len(),
        )?;
        self.checkpoint = None;
        self.undo = None;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let flat_base = match self.instantiate_canon_nodes_into(
            start,
            &entry.levels,
            &entry.nodes,
            &entry.args,
            dep_slots,
            &mut scratch.lvl_map,
            &mut scratch.node_map,
            &mut scratch.ls_buf,
        ) {
            Ok(base) => base,
            Err(e) => {
                self.fact_scratch = scratch;
                return Err(e);
            }
        };
        let nmap = NodeMap::new(flat_base, &scratch.node_map);
        let block = match source {
            CanonBlockSource::Ind { eta, univ_params, params, members } => {
                CheckedBlock::Ind(check::IndBlock {
                    eta: *eta,
                    univ_params: *univ_params,
                    params: params.iter().map(|&p| nmap.get(p)).collect(),
                    members: members
                        .iter()
                        .map(|m| check::IndDecl {
                            indices: m.indices.iter().map(|&x| nmap.get(x)).collect(),
                            sort: m.sort.clone(),
                            ctors: m
                                .ctors
                                .iter()
                                .map(|c| check::CtorDecl {
                                    fields: c
                                        .fields
                                        .iter()
                                        .map(|f| instantiate_field(f, nmap))
                                        .collect(),
                                    result_indices: c
                                        .result_indices
                                        .iter()
                                        .map(|&x| nmap.get(x))
                                        .collect(),
                                })
                                .collect(),
                        })
                        .collect(),
                })
            }
            CanonBlockSource::CoInd { univ_params, params, indices, sort, fields } => {
                CheckedBlock::CoInd(Box::new(check::CoIndDecl {
                    univ_params: *univ_params,
                    params: params.iter().map(|&p| nmap.get(p)).collect(),
                    indices: indices.iter().map(|&x| nmap.get(x)).collect(),
                    sort: sort.clone(),
                    fields: fields.iter().map(|f| instantiate_field(f, nmap)).collect(),
                }))
            }
        };
        self.steps += entry.steps;
        let mut push_err = None;
        for (off, (ce, fact)) in entries.iter().enumerate() {
            let slot = start + off as u32;
            let ty = nmap.get(ce.ty);
            let kind = instantiate_kind(start, &ce.kind, nmap);
            if let Err(e) = self.prefix.push(check::Entry {
                params: ce.params,
                opaque: false,
                ty,
                body: None,
                fact: Some(*fact),
                steps: if off == 0 { entry.steps } else { 0 },
            }) {
                push_err = Some(e);
                break;
            }
            self.kinds.insert(slot, kind);
        }
        self.fact_scratch = scratch;
        if let Some(e) = push_err {
            return Err(e);
        }
        Ok(Some((start..end, block)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use check::{CtorDecl, Decl, FieldDecl, IndBlock, IndDecl};

    const FUEL: u64 = 100_000;

    fn unit_ind() -> IndBlock {
        IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![CtorDecl { fields: vec![], result_indices: vec![] }],
            }],
        }
    }

    #[test]
    fn distinct_identical_inductives_are_never_aliased_by_transfer() {
        // Arena 1 defines one inductive T and an identity function T -> T.
        let mut a1 = Arena::new(true);
        let b1 = unit_ind();
        let r1 = a1.add_ind(&b1, FUEL).unwrap();
        let t0 = a1.constant(r1.start, &[]).unwrap();
        let ty_same = a1.make(Pi, &[t0, t0]).unwrap();
        let v0 = a1.var(0).unwrap();
        let id_fn = a1.make(Lam, &[t0, v0]).unwrap();
        a1.add(0, Decl::Def(ty_same, id_fn), FUEL).unwrap();

        // Arena 2 defines TWO separate copies of the identical inductive T0 and T1.
        // `λ (x: T0) => x` MUST NOT be accepted at type `T0 -> T1`!
        let mut a2 = Arena::new(true);
        let b2 = unit_ind();
        let r_a = a2.add_ind(&b2, FUEL).unwrap();
        let r_b = a2.add_ind(&b2, FUEL).unwrap();
        let ta = a2.constant(r_a.start, &[]).unwrap();
        let tb = a2.constant(r_b.start, &[]).unwrap();
        let ty_diff = a2.make(Pi, &[ta, tb]).unwrap();
        let v0 = a2.var(0).unwrap();
        let bad_fn = a2.make(Lam, &[ta, v0]).unwrap();
        assert_eq!(a2.add(0, Decl::Def(ty_diff, bad_fn), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn axiom_never_authorizes_unproved_theorem_or_def() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let one = a1.make(Succ, &[zero]).unwrap();
        let eq_01 = a1.make(Id, &[nat, zero, one]).unwrap();
        // Accept `0 == 1` as an Axiom in arena 1.
        a1.add(0, Decl::Axiom(eq_01), FUEL).unwrap();

        // Arena 2 tries to prove `0 == 1` with `Refl(Nat, 0)` as a Theorem or Def — MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        let one = a2.make(Succ, &[zero]).unwrap();
        let eq_01 = a2.make(Id, &[nat, zero, one]).unwrap();
        let bad = a2.make(Refl, &[nat, zero]).unwrap();
        assert_eq!(a2.add(0, Decl::Theorem(eq_01, bad), FUEL), Err(Error::Mismatch));
        assert_eq!(a2.add(0, Decl::Def(eq_01, bad), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn axiom_vs_def_dependency_is_never_confused() {
        // Arena 1 defines `c = 0` (Def) and proves `c == 0` by `Refl(Nat, 0)`.
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let c = a1.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        let c_expr = a1.constant(c, &[]).unwrap();
        let eq = a1.make(Id, &[nat, c_expr, zero]).unwrap();
        let pf = a1.make(Refl, &[nat, zero]).unwrap();
        a1.add(0, Decl::Theorem(eq, pf), FUEL).unwrap();

        // Arena 2 declares `c : Nat` as an opaque Axiom (does not unfold to 0!).
        // Proving `c == 0` by `Refl(Nat, 0)` MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        let c = a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        let c_expr = a2.constant(c, &[]).unwrap();
        let eq = a2.make(Id, &[nat, c_expr, zero]).unwrap();
        let pf = a2.make(Refl, &[nat, zero]).unwrap();
        assert_eq!(a2.add(0, Decl::Theorem(eq, pf), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn forward_and_vacant_slots_are_still_rejected() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let c = a1.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        let c_expr = a1.constant(c, &[]).unwrap();
        a1.add(0, Decl::Def(nat, c_expr), FUEL).unwrap();

        // Arena 2 leaves slot 0 vacant, publishes `c = 0` at slot 1, then opens slot 0
        // and tries to reference slot 1 (forward reference!) — MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        a2.leave(1);
        assert_eq!(a2.add(0, Decl::Def(nat, zero), FUEL), Ok(1));
        let fwd = a2.constant(1, &[]).unwrap();
        a2.open(0).unwrap();
        assert_eq!(a2.add(0, Decl::Def(nat, fwd), FUEL), Err(Error::Unknown(1)));
        a2.close().unwrap();
    }

    #[test]
    fn tight_fuel_limit_still_fails_after_another_arena_checked_it() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let ty = a1.make(Pi, &[nat, nat]).unwrap();
        let v0 = a1.var(0).unwrap();
        let body = a1.make(Lam, &[nat, v0]).unwrap();
        a1.add(0, Decl::Def(ty, body), FUEL).unwrap();
        let steps_used = a1.steps;
        assert!(steps_used > 1);

        // Arena 2 gives less fuel than `steps_used` — MUST fail with Error::Fuel!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let ty = a2.make(Pi, &[nat, nat]).unwrap();
        let v0 = a2.var(0).unwrap();
        let body = a2.make(Lam, &[nat, v0]).unwrap();
        assert_eq!(a2.add(0, Decl::Def(ty, body), 1), Err(Error::Fuel));
        // With sufficient fuel, it succeeds and reports the same step count for this call.
        let _ = zero;
        let before = a2.steps;
        assert_eq!(a2.add(0, Decl::Def(ty, body), FUEL), Ok(0));
        assert_eq!(a2.steps - before, steps_used);
    }

    #[test]
    fn nominal_block_transfer_preserves_recursor_and_gap_bounds() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let b1 = IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl { fields: vec![FieldDecl::Plain(nat)], result_indices: vec![] },
                ],
            }],
        };
        let r1 = a1.add_ind(&b1, FUEL).unwrap();
        assert_eq!(r1.len(), 4);

        // Arena 2 has a vacant gap of only 2 slots — width-4 block MUST be refused!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        a2.leave(2);
        a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        a2.open(0).unwrap();
        let b2 = IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl { fields: vec![FieldDecl::Plain(nat)], result_indices: vec![] },
                ],
            }],
        };
        assert_eq!(a2.add_ind(&b2, FUEL), Err(Error::InvalidBlock));
        a2.close().unwrap();

        // Now add it at the end of Arena 2 (shifted by 3 slots!) and verify types match.
        let r2 = a2.add_ind(&b2, FUEL).unwrap();
        assert_eq!(r2, 3..7);
        for off in 0..4u32 {
            assert!(a2.decl_type(r2.start + off).is_ok());
        }
    }

    #[test]
    fn transferred_def_preserves_shortcut_and_rejects_non_shortcut() {
        let make_mul = |db: &mut Arena| {
            let nat = db.make(Nat, &[]).unwrap();
            let zero = db.make(Zero, &[]).unwrap();
            let v0 = db.var(0).unwrap();
            let v1 = db.var(1).unwrap();
            let v2 = db.var(2).unwrap();
            let s0 = db.make(Succ, &[v0]).unwrap();
            let motive = db.make(Lam, &[nat, nat]).unwrap();
            let add_step = db.make(Lam, &[nat, s0]).unwrap();
            let add_step = db.make(Lam, &[nat, add_step]).unwrap();
            let add = db.make(ElimNat, &[motive, v0, add_step, v2]).unwrap();
            let mul_step = db.make(Lam, &[nat, add]).unwrap();
            let mul_step = db.make(Lam, &[nat, mul_step]).unwrap();
            let mul = db.make(ElimNat, &[motive, zero, mul_step, v1]).unwrap();
            let body = db.make(Lam, &[nat, mul]).unwrap();
            let body = db.make(Lam, &[nat, body]).unwrap();
            let ty = db.make(Pi, &[nat, nat]).unwrap();
            let ty = db.make(Pi, &[nat, ty]).unwrap();
            Decl::Def(ty, body)
        };
        let mut a1 = Arena::new(true);
        let d1 = make_mul(&mut a1);
        let m1 = a1.add(0, d1, FUEL).unwrap();
        assert!(a1.shortcut(m1));

        // Shift slot by 1 in Arena 2; transferred mul keeps its shortcut, and a constant fn does not.
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let seven = a2.literal(7).unwrap();
        let ty = a2.make(Pi, &[nat, nat]).unwrap();
        let ty = a2.make(Pi, &[nat, ty]).unwrap();
        let c7 = a2.make(Lam, &[nat, seven]).unwrap();
        let c7 = a2.make(Lam, &[nat, c7]).unwrap();
        let k = a2.add(0, Decl::Def(ty, c7), FUEL).unwrap();
        assert!(!a2.shortcut(k));
        let d2 = make_mul(&mut a2);
        let m2 = a2.add(0, d2, FUEL).unwrap();
        assert_eq!(m2, 1);
        assert!(a2.shortcut(m2));
        let f = a2.constant(m2, &[]).unwrap();
        let n6 = a2.literal(6).unwrap();
        let n7 = a2.literal(7).unwrap();
        let n42 = a2.literal(42).unwrap();
        let app = a2.make(App, &[f, n6]).unwrap();
        let app = a2.make(App, &[app, n7]).unwrap();
        assert_eq!(a2.def_eq(0, app, n42, FUEL), Ok(true));
    }

    #[test]
    fn verified_import_rejects_aliased_axioms_and_inductives() {
        // Arena 1 has two distinct `Axiom(Nat)`s `a` and `b` and `p : Id(Nat, a, b)`.
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let s0 = a1.add(0, Decl::Axiom(nat), FUEL).unwrap();
        let s1 = a1.add(0, Decl::Axiom(nat), FUEL).unwrap();
        let ca = a1.constant(s0, &[]).unwrap();
        let cb = a1.constant(s1, &[]).unwrap();
        let eq_ab = a1.make(Id, &[nat, ca, cb]).unwrap();
        let p = a1.add(0, Decl::Axiom(eq_ab), FUEL).unwrap();
        let (entry, deps) = a1.capture_checked_term(p).unwrap();
        assert_eq!(deps, vec![s1, s0]);

        // Arena 2 has one `Axiom(Nat)` `x` and attempts to alias both `a` and `b` to `x`.
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let x = a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        assert!(a2.import_verified_term(&entry, &[x, x], FUEL).unwrap().is_none());
        // Wrong arity of dep_slots is also refused.
        assert!(a2.import_verified_term(&entry, &[x], FUEL).unwrap().is_none());

        // With two distinct `Axiom(Nat)`s `x` and `y`, verified import succeeds.
        let y = a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        let (p2, arity, decl) = a2.import_verified_term(&entry, &[y, x], FUEL).unwrap().unwrap();
        assert_eq!((p2, arity), (2, 0));
        let Decl::Axiom(p2_ty) = decl else { panic!("expected axiom") };
        let cx = a2.constant(x, &[]).unwrap();
        let cy = a2.constant(y, &[]).unwrap();
        let expected_ty = a2.make(Id, &[nat, cx, cy]).unwrap();
        assert!(a2.equal(p2_ty, expected_ty));
    }

    #[test]
    fn verified_import_rejects_forward_vacant_and_mismatched_fact_deps() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let c = a1.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        let c_expr = a1.constant(c, &[]).unwrap();
        let eq = a1.make(Id, &[nat, c_expr, zero]).unwrap();
        let pf = a1.make(Refl, &[nat, zero]).unwrap();
        let thm = a1.add(0, Decl::Theorem(eq, pf), FUEL).unwrap();
        let (entry, deps) = a1.capture_checked_term(thm).unwrap();
        assert_eq!(deps, vec![c]);

        // 1. Mismatched FactRef: Arena 2 puts an opaque Axiom(Nat) where Def(Nat, 0) is expected.
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let ax = a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        assert!(a2.import_verified_term(&entry, &[ax], FUEL).unwrap().is_none());

        // 2. Vacant slot dependency is rejected.
        let mut a3 = Arena::new(true);
        a3.leave(1);
        assert!(a3.import_verified_term(&entry, &[0], FUEL).unwrap().is_none());

        // 3. Forward reference (slot 1 from open slot 0) is rejected.
        let mut a4 = Arena::new(true);
        let nat = a4.make(Nat, &[]).unwrap();
        let zero = a4.make(Zero, &[]).unwrap();
        a4.leave(1);
        let c4 = a4.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        assert_eq!(c4, 1);
        a4.open(0).unwrap();
        assert!(a4.import_verified_term(&entry, &[c4], FUEL).unwrap().is_none());
        a4.close().unwrap();
    }

    #[test]
    fn verified_import_enforces_fuel_gap_kind_and_doubts() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let b1 = unit_ind();
        let r1 = a1.add_ind(&b1, FUEL).unwrap();
        assert_eq!(r1.len(), 3);
        let (blk_entry, blk_deps) = a1.capture_checked_block(r1.clone(), &CheckedBlock::Ind(b1)).unwrap();
        assert!(blk_deps.is_empty());

        let ty = a1.make(Pi, &[nat, nat]).unwrap();
        let v0 = a1.var(0).unwrap();
        let body = a1.make(Lam, &[nat, v0]).unwrap();
        let id1 = a1.add(0, Decl::Def(ty, body), FUEL).unwrap();
        let (term_entry, term_deps) = a1.capture_checked_term(id1).unwrap();
        assert!(term_deps.is_empty());

        // Kind mismatch between term and block APIs returns Err(InvalidBlock).
        let mut a2 = Arena::new(true);
        assert_eq!(a2.import_verified_term(&blk_entry, &[], FUEL).err(), Some(Error::InvalidBlock));
        assert_eq!(a2.import_verified_block(&term_entry, &[], FUEL).err(), Some(Error::InvalidBlock));

        // Insufficient fuel returns Ok(None) without modifying the arena.
        assert!(a2.import_verified_term(&term_entry, &[], 1).unwrap().is_none());
        assert_eq!(a2.prefix.len(), 0);
        assert!(a2.import_verified_block(&blk_entry, &[], 1).unwrap().is_none());
        assert_eq!(a2.prefix.len(), 0);

        // Disabled fact cache returns Ok(None).
        let mut no_cache = Arena::new(true);
        no_cache.no_fact_cache = true;
        assert!(no_cache.import_verified_term(&term_entry, &[], FUEL).unwrap().is_none());
        assert!(no_cache.import_verified_block(&blk_entry, &[], FUEL).unwrap().is_none());

        // Gap smaller than block width returns Err(InvalidBlock).
        let nat = a2.make(Nat, &[]).unwrap();
        a2.leave(2);
        a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        a2.open(0).unwrap();
        assert_eq!(a2.import_verified_block(&blk_entry, &[], FUEL).err(), Some(Error::InvalidBlock));
        a2.close().unwrap();
    }

    #[test]
    fn verified_import_roundtrips_def_block_coind_and_shortcuts() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        // 1. Inductive block
        let ind = unit_ind();
        let r_ind = a1.add_ind(&ind, FUEL).unwrap();
        let (ind_entry, ind_deps) = a1.capture_checked_block(r_ind.clone(), &CheckedBlock::Ind(ind)).unwrap();
        // 2. Coinductive block referencing the inductive family
        let fam = a1.constant(r_ind.start, &[]).unwrap();
        let coind = check::CoIndDecl {
            univ_params: 0,
            params: vec![],
            indices: vec![],
            sort: L::zero(),
            fields: vec![FieldDecl::Plain(fam)],
        };
        let r_coind = a1.add_coind(&coind, FUEL).unwrap();
        let (coind_entry, coind_deps) = a1
            .capture_checked_block(r_coind.clone(), &CheckedBlock::CoInd(Box::new(coind)))
            .unwrap();
        assert_eq!(coind_deps, vec![r_ind.start]);
        // 3. Reducible Def with Mul shortcut
        let v0 = a1.var(0).unwrap();
        let v1 = a1.var(1).unwrap();
        let v2 = a1.var(2).unwrap();
        let s0 = a1.make(Succ, &[v0]).unwrap();
        let motive = a1.make(Lam, &[nat, nat]).unwrap();
        let add_step = a1.make(Lam, &[nat, s0]).unwrap();
        let add_step = a1.make(Lam, &[nat, add_step]).unwrap();
        let add = a1.make(ElimNat, &[motive, v0, add_step, v2]).unwrap();
        let mul_step = a1.make(Lam, &[nat, add]).unwrap();
        let mul_step = a1.make(Lam, &[nat, mul_step]).unwrap();
        let mul = a1.make(ElimNat, &[motive, zero, mul_step, v1]).unwrap();
        let body = a1.make(Lam, &[nat, mul]).unwrap();
        let body = a1.make(Lam, &[nat, body]).unwrap();
        let ty = a1.make(Pi, &[nat, nat]).unwrap();
        let ty = a1.make(Pi, &[nat, ty]).unwrap();
        let m1 = a1.add(0, Decl::Def(ty, body), FUEL).unwrap();
        assert!(a1.shortcut(m1));
        let (mul_entry, mul_deps) = a1.capture_checked_term(m1).unwrap();
        assert!(mul_deps.is_empty());

        // Import all three into Arena 2 at shifted slot positions in both interned and flat modes!
        for intern in [true, false] {
            let mut a2 = Arena::new(intern);
            a2.leave(5);
            let (r2_ind, blk_ind) = a2.import_verified_block(&ind_entry, &ind_deps, FUEL).unwrap().unwrap();
            assert_eq!(r2_ind, 5..8);
            assert!(matches!(blk_ind, CheckedBlock::Ind(_)));
            a2.leave(10);
            let (r2_coind, blk_coind) = a2
                .import_verified_block(&coind_entry, &[r2_ind.start], FUEL)
                .unwrap()
                .unwrap();
            assert_eq!(r2_coind, 10..13);
            assert!(matches!(blk_coind, CheckedBlock::CoInd(_)));
            let (m2, arity, decl) = a2.import_verified_term(&mul_entry, &[], FUEL).unwrap().unwrap();
            assert_eq!((m2, arity), (13, 0));
            assert!(matches!(decl, Decl::Def(..)));
            assert!(a2.shortcut(m2));
            assert_eq!(a2.structural_hash(a2.decl_type(m2).unwrap()), a1.structural_hash(a1.decl_type(m1).unwrap()));
            let f = a2.constant(m2, &[]).unwrap();
            let n6 = a2.literal(6).unwrap();
            let n7 = a2.literal(7).unwrap();
            let n42 = a2.literal(42).unwrap();
            let app = a2.make(App, &[f, n6]).unwrap();
            let app = a2.make(App, &[app, n7]).unwrap();
            assert_eq!(a2.def_eq(0, app, n42, FUEL), Ok(true));
        }
    }
}
