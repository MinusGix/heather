//! Bounded, versioned wire format for semantic module images.
//!
//! This module deliberately owns a manual codec rather than deriving a
//! general-purpose deserializer for kernel or elaborator state. Every length
//! is checked before allocation, every recursive node consumes both a node
//! and depth budget, and decoded values remain inert until `ModuleDelta`'s
//! ordinary replay boundary validates and publishes them.

use std::fmt;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;
use heather_kernel::rc::Rc;

use heather_kernel::layer::Layer;
use heather_kernel::level::{Level, UnivVar};
use heather_kernel::term::{Numeral, 
    Branches, CtxBase, CtxEntry, GlobalBinding, GlobalCtx, GlobalVar, IWfSig, MSig, LocalCtx, LocalSubst, LocalVar,
    Motives, ProofSource, SealedProof, SubstTail, Term, Type,
};
use heather_syntax::{
    Arm, Block, ClassRef, Decl, DeclKind, Expr, ExprKind, FieldDecl, LamBinder, MatchForm,
    NamedArg, OnStmt, OnTarget, OpFixity, Param, ParamMode, ParamOrigin, Pat, RecordLitField,
    RecordPatField, SlotPath, Solver, Span, Stmt, Ty, TyKind, TyParam,
};

use crate::application::{ParamDefault, ParamMeta, Skel, SkelBinder};
use crate::datarepr::{CtorView, DatareprInfo, FieldView, ImplEntry, Obligation, Provenance};
use crate::gendefs::{GenDef, SpineCodes, TyCodeFn, WfSlots};
use crate::import_usage::UsageEvent;
use crate::inductive::{Ctor, FieldKind, IdxPat, IdxTy, Inductive, Member};
use crate::metaprograms::MetaDef;
use crate::module_delta::{DeltaEvent, ModuleDelta, ModuleDependencyIdentity};
use crate::names::{GlobalRegistration, ImportSpec, NameKind, Scope};
use crate::resolve::DerivedInst;
use crate::slots::Slot;
use crate::traits::{ClassInfo, CsimpRule, DesignationInfo, EvidenceRule, InstanceInfo};

// Older images can omit opened proofs after a forward demand.
const MAGIC: &[u8; 8] = b"HTHMOD\0\x35";
const INTERFACE_MAGIC: &[u8; 8] = b"HTHIFC\0\x2b";
const DECL_RECORDS_V6: &[u8; 8] = b"HTHDCL\0\x06";
const DECL_RECORDS_MAGIC: &[u8; 8] = b"HTHDCL\0\x07";
const SCOPES_MAGIC: &[u8; 8] = b"HTHSCP\0\x03";

/// The two encodings' versions, image then interface: what a module cache
/// key covers, so a bump of either is a clean miss for every reader rather
/// than a stored image whose header still answers for its key while its
/// body no longer decodes (`issues/library-gate-native-tests-fresh-box-rail.md`).
pub fn image_format() -> [u8; 16] {
    let mut out = [0; 16];
    out[..8].copy_from_slice(MAGIC);
    out[8..].copy_from_slice(INTERFACE_MAGIC);
    out
}

/// Hard limits applied before any decoded collection or string allocation.
/// The loader may choose a smaller policy; these defaults are deliberately
/// generous enough for Heather's present standard library without making a
/// corrupt count an allocation request.
///
/// `max_nodes` bounds decoding *work*, not allocation (the sequence and
/// string limits do that), so it is sized loosely: the showcase's parser
/// module was 29 M nodes on 2026-09-17 against the earlier 16 M, and an image
/// past the budget is the worst of both worlds — decoded up to the budget,
/// refused, and rebuilt on every warm run. The writer now refuses to publish
/// past it (`heather_cache::module_image::ModuleCacheError::OverBudget`).
#[derive(Clone, Copy, Debug)]
pub struct ModuleImageLimits {
    pub max_bytes: usize,
    pub max_nodes: u64,
    pub max_sequence: usize,
    pub max_string_bytes: usize,
    pub max_depth: u32,
}

impl Default for ModuleImageLimits {
    fn default() -> Self {
        Self {
            max_bytes: 512 * 1024 * 1024,
            max_nodes: 256_000_000,
            max_sequence: 2_000_000,
            max_string_bytes: 16 * 1024 * 1024,
            max_depth: 2_048,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleImageDecodeError {
    TooLarge,
    Truncated,
    UnsupportedFormat,
    InvalidTag { sort: &'static str, tag: u8 },
    InvalidBool(u8),
    InvalidUtf8,
    SequenceTooLong,
    StringTooLong,
    NodeBudget,
    DepthBudget,
    TrailingBytes,
    DependencyPrefixLength { expected: usize, actual: usize },
    InvalidStructure(&'static str),
    /// The OS would not give the decoder the stack its depth budget needs
    /// ([`decode_on_own_stack`]). Refused rather than decoded on the
    /// caller's stack, which the budget was not sized for.
    NoStack,
}

impl fmt::Display for ModuleImageDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLarge => write!(f, "module image exceeds the byte budget"),
            Self::Truncated => write!(f, "module image is truncated"),
            Self::UnsupportedFormat => write!(f, "unsupported module-image format"),
            Self::InvalidTag { sort, tag } => write!(f, "invalid {sort} tag {tag:#04x}"),
            Self::InvalidBool(value) => write!(f, "invalid boolean byte {value}"),
            Self::InvalidUtf8 => write!(f, "module image contains invalid UTF-8"),
            Self::SequenceTooLong => write!(f, "module-image sequence exceeds its budget"),
            Self::StringTooLong => write!(f, "module-image string exceeds its budget"),
            Self::NodeBudget => write!(f, "module image exceeds its syntax-node budget"),
            Self::DepthBudget => write!(f, "module image exceeds its nesting-depth budget"),
            Self::TrailingBytes => write!(f, "module image has trailing bytes"),
            Self::DependencyPrefixLength { expected, actual } => write!(
                f, "module image expects {expected} dependency bindings, but the accepted prefix has {actual}"
            ),
            Self::InvalidStructure(message) => write!(f, "invalid module-image structure: {message}"),
            Self::NoStack => write!(f, "cannot start a thread with the module-image decoder's stack"),
        }
    }
}

impl std::error::Error for ModuleImageDecodeError {}

struct Writer {
    bytes: Vec<u8>,
    interface: bool,
    /// Only the native incremental index omits plain private function
    /// bodies. Keep the ordinary interface and snapshot encodings intact.
    private_headers: bool,
    /// Syntax nodes written, counted at exactly the sites the reader charges
    /// its node budget, so a writer knows before publication whether the
    /// reader would refuse the image (`ModuleImageLimits::max_nodes`).
    nodes: u64,
    share: Share,
    /// Reusable sharing table for `put_sealed` so encoding thousands of
    /// sealed theorem proofs allocates no per-proof maps or arenas.
    sealed_share: Share,
}

impl Default for Writer {
    fn default() -> Self {
        Self {
            bytes: Vec::new(),
            interface: false,
            private_headers: false,
            nodes: 0,
            share: Share::default(),
            sealed_share: Share::default(),
        }
    }
}

/// Open-addressed flat byte-arena interner mapping canonical shallow node keys
/// to their post-order reader indices (`0..entries.len()`). Eliminates per-node
/// `Box<[u8]>` allocations and drops during image encoding.
#[derive(Default)]
struct KeyTable {
    arena: Vec<u8>,
    /// `(hash, offset_in_arena, len_in_arena)` indexed by reader id.
    entries: Vec<(u64, u32, u32)>,
    /// Power-of-two linear-probing table holding reader id or `u32::MAX`.
    slots: Vec<u32>,
}

const KEY_EMPTY: u32 = u32::MAX;

#[inline]
fn hash_key_bytes(bytes: &[u8]) -> u64 {
    let mut h = (bytes.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        let v = u64::from_le_bytes(chunk.try_into().unwrap());
        h = (h.rotate_left(5) ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    let rem = chunks.remainder();
    if !rem.is_empty() {
        let mut last = [0u8; 8];
        last[..rem.len()].copy_from_slice(rem);
        let v = u64::from_le_bytes(last);
        h = (h.rotate_left(5) ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    h ^ (h >> 32)
}

impl KeyTable {
    fn clear(&mut self) {
        self.entries.clear();
        if self.arena.capacity() > (1 << 20) {
            self.arena = Vec::new();
        } else {
            self.arena.clear();
        }
        if self.slots.len() > 2048 {
            self.slots.clear();
        } else {
            self.slots.fill(KEY_EMPTY);
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(64);
        let mask = new_cap - 1;
        let mut slots = vec![KEY_EMPTY; new_cap];
        for (id, &(eh, _, _)) in self.entries.iter().enumerate() {
            let mut idx = (eh as usize) & mask;
            while slots[idx] != KEY_EMPTY {
                idx = (idx + 1) & mask;
            }
            slots[idx] = id as u32;
        }
        self.slots = slots;
    }

    #[inline]
    fn get_or_insert(&mut self, key: &[u8]) -> (u32, bool) {
        let h = hash_key_bytes(key);
        let mut empty_idx = 0usize;
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut idx = (h as usize) & mask;
            loop {
                let id = self.slots[idx];
                if id == KEY_EMPTY {
                    empty_idx = idx;
                    break;
                }
                let (eh, off, len) = self.entries[id as usize];
                if eh == h
                    && (len as usize) == key.len()
                    && &self.arena[off as usize..(off + len) as usize] == key
                {
                    return (id, true);
                }
                idx = (idx + 1) & mask;
            }
        }
        let off = self.arena.len() as u32;
        self.arena.extend_from_slice(key);
        let id = self.entries.len() as u32;
        self.entries.push((h, off, key.len() as u32));
        if self.entries.len() * 4 >= self.slots.len() * 3 {
            self.grow();
        } else {
            self.slots[empty_idx] = id;
        }
        (id, false)
    }

    /// Insert a key that is guaranteed to be new (at least one child was newly
    /// emitted) and whose canonical bytes were already appended at `key_start..`.
    #[inline]
    fn insert_at_tail(&mut self, key_start: usize) -> u32 {
        let len = self.arena.len() - key_start;
        let h = hash_key_bytes(&self.arena[key_start..]);
        let id = self.entries.len() as u32;
        self.entries.push((h, key_start as u32, len as u32));
        if self.entries.len() * 4 >= self.slots.len() * 3 {
            self.grow();
        } else {
            let mask = self.slots.len() - 1;
            let mut idx = (h as usize) & mask;
            while self.slots[idx] != KEY_EMPTY {
                idx = (idx + 1) & mask;
            }
            self.slots[idx] = id;
        }
        id
    }
}

/// The writer's side of the image's node sharing. A term or type is written
/// once; every later occurrence of an equal one is [`tag::SHARED`] and the
/// index the reader gave the first ([`Reader::terms`]). Without it an image
/// was a tree: the elaborator's terms share subterms freely (one `Arc` under
/// many parents), and a module whose definitions are such DAGs wrote, and
/// every replay decoded, each shared subterm once per path to it — the
/// tactic modules' images were a hundred megabytes and took seconds and
/// gigabytes to decode in every process that replayed them.
///
/// Equal means structurally equal, not the same allocation: encoding runs in
/// one pass, keying each node by its shallow encoding with every child
/// replaced by `[tag::SHARED, child_reader_id]`, so the bytes are a function
/// of the terms alone. An interface hash or `same_proof` compares encodings
/// made by different processes, whose terms share differently in memory, and
/// must still see equal terms as equal bytes. Pointer memos (`term_at`,
/// `type_at`) cache only shared `Rc` allocations (`strong_count > 1`) whose
/// owners stay borrowed for the entire encoding, keeping the walk linear in
/// the DAG with zero `Rc` refcount churn.
#[derive(Default)]
struct Share {
    /// Nesting depth of open `put_term` / `put_type` frames.
    depth: u32,
    term_at: KeyMap<usize, u32>,
    type_at: KeyMap<usize, u32>,
    term_keys: KeyTable,
    type_keys: KeyTable,
    /// Byte spans `(start, end, child_reader_id)` inside `Writer::bytes` of
    /// direct children that were newly emitted (misses) under open parent nodes.
    child_spans: Vec<(usize, usize, u32)>,
}

impl Share {
    fn clear(&mut self) {
        self.depth = 0;
        self.child_spans.clear();
        self.term_keys.clear();
        self.type_keys.clear();
        if self.term_at.capacity() > 4096 {
            self.term_at = KeyMap::default();
        } else {
            self.term_at.clear();
        }
        if self.type_at.capacity() > 4096 {
            self.type_at = KeyMap::default();
        } else {
            self.type_at.clear();
        }
    }
}

/// The writer's own allocations and its own shallow encodings are the keys,
/// not input anyone chooses, so a multiply-mix replaces SipHash, which cost
/// more than the encoding it keys (as `heather_kernel::value::PtrHasher`).
#[derive(Default, Clone, Copy)]
struct KeyHasher(u64);

impl std::hash::Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            self.write_u64(u64::from_le_bytes(chunk.try_into().unwrap()));
        }
        let mut last = [0_u8; 8];
        last[..chunks.remainder().len()].copy_from_slice(chunks.remainder());
        self.write_u64(u64::from_le_bytes(last));
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

type KeyMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<KeyHasher>>;

/// A position that holds a term (`T = Term`) or type: inline, or behind an
/// `Arc` the writer may memoise by allocation. The reader treats both alike.
trait Site<T> {
    fn node(&self) -> &T;
    fn shared(&self) -> Option<&Rc<T>>;
}

impl<T> Site<T> for T {
    fn node(&self) -> &T { self }
    fn shared(&self) -> Option<&Rc<T>> { None }
}

impl<T> Site<T> for Rc<T> {
    fn node(&self) -> &T { self }
    fn shared(&self) -> Option<&Rc<T>> { Some(self) }
}

impl Writer {
    fn byte(&mut self, value: u8) {
        self.bytes.push(value);
    }

    fn bool(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn usize(&mut self, value: usize) {
        self.u64(value as u64);
    }

    /// A numeral of any size: its limb count, then its little-endian limbs.
    fn numeral(&mut self, value: &Numeral) {
        self.len(value.limbs().len());
        for &limb in value.limbs() {
            self.u64(limb);
        }
    }

    fn len(&mut self, value: usize) {
        self.u64(value as u64);
    }

    fn string(&mut self, value: &str) {
        self.len(value.len());
        self.bytes.extend_from_slice(value.as_bytes());
    }

    fn option<T>(&mut self, value: Option<&T>, put: impl FnOnce(&mut Self, &T)) {
        match value {
            None => self.bool(false),
            Some(value) => {
                self.bool(true);
                put(self, value);
            }
        }
    }

    fn vec<T>(&mut self, values: &[T], mut put: impl FnMut(&mut Self, &T)) {
        self.len(values.len());
        for value in values {
            put(self, value);
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    limits: ModuleImageLimits,
    nodes_left: u64,
    depth: u32,
    // Scratch for get_sealed. Only the structural validator records
    // offsets, so the index can never come from untrusted wire data.
    proof_start: usize,
    proof_constants: Option<Vec<u32>>,
    /// Added to every span read: a replayed declaration slice is decoded
    /// at the position its text now has in the edited source
    /// (`docs/infrastructure/declaration-slice-replay-design.md` §4). Zero for an image.
    span_offset: i64,
    /// Every term and type decoded so far, in the order their nodes ended:
    /// what a [`tag::SHARED`] reference indexes ([`Share`]).
    terms: Vec<Rc<Term>>,
    types: Vec<Rc<Type>>,
    /// The lowest stack address a node was decoded at, for the frame-cost
    /// checks when enabled (`low_water != 0`). Compiled out in release builds.
    #[cfg(debug_assertions)]
    low_water: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], limits: ModuleImageLimits) -> Result<Self, ModuleImageDecodeError> {
        if bytes.len() > limits.max_bytes {
            return Err(ModuleImageDecodeError::TooLarge);
        }
        Ok(Self {
            bytes,
            at: 0,
            limits,
            nodes_left: limits.max_nodes,
            depth: 0,
            span_offset: 0,
            proof_start: 0,
            proof_constants: None,
            terms: Vec::new(),
            types: Vec::new(),
            #[cfg(debug_assertions)]
            low_water: 0,
        })
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], ModuleImageDecodeError> {
        let end = self.at.checked_add(count).ok_or(ModuleImageDecodeError::Truncated)?;
        let bytes = self
            .bytes
            .get(self.at..end)
            .ok_or(ModuleImageDecodeError::Truncated)?;
        self.at = end;
        Ok(bytes)
    }

    fn byte(&mut self) -> Result<u8, ModuleImageDecodeError> {
        Ok(self.take(1)?[0])
    }

    fn bool(&mut self) -> Result<bool, ModuleImageDecodeError> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            value => Err(ModuleImageDecodeError::InvalidBool(value)),
        }
    }

    fn u32(&mut self) -> Result<u32, ModuleImageDecodeError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, ModuleImageDecodeError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn usize(&mut self) -> Result<usize, ModuleImageDecodeError> {
        usize::try_from(self.u64()?).map_err(|_| ModuleImageDecodeError::SequenceTooLong)
    }

    fn numeral(&mut self) -> Result<Numeral, ModuleImageDecodeError> {
        let len = self.len()?;
        let mut limbs = Vec::with_capacity(len);
        for _ in 0..len {
            limbs.push(self.u64()?);
        }
        Ok(Numeral::from_limbs(limbs))
    }

    fn skip_numeral(&mut self) -> Result<(), ModuleImageDecodeError> {
        let len = self.len()?;
        let bytes = len.checked_mul(8).ok_or(ModuleImageDecodeError::Truncated)?;
        self.take(bytes)?;
        Ok(())
    }

    fn skip_string(&mut self) -> Result<(), ModuleImageDecodeError> {
        let len = self.usize()?;
        if len > self.limits.max_string_bytes {
            return Err(ModuleImageDecodeError::StringTooLong);
        }
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes).map_err(|_| ModuleImageDecodeError::InvalidUtf8)?;
        Ok(())
    }

    fn skip_vec(
        &mut self,
        mut skip: impl FnMut(&mut Self) -> Result<(), ModuleImageDecodeError>,
    ) -> Result<(), ModuleImageDecodeError> {
        let len = self.len()?;
        if len > self.bytes.len().saturating_sub(self.at) {
            return Err(ModuleImageDecodeError::Truncated);
        }
        for _ in 0..len {
            skip(self)?;
        }
        Ok(())
    }

    fn len(&mut self) -> Result<usize, ModuleImageDecodeError> {
        let len = self.usize()?;
        if len > self.limits.max_sequence {
            return Err(ModuleImageDecodeError::SequenceTooLong);
        }
        Ok(len)
    }

    fn string(&mut self) -> Result<String, ModuleImageDecodeError> {
        let len = self.usize()?;
        if len > self.limits.max_string_bytes {
            return Err(ModuleImageDecodeError::StringTooLong);
        }
        let bytes = self.take(len)?;
        let value = std::str::from_utf8(bytes).map_err(|_| ModuleImageDecodeError::InvalidUtf8)?;
        Ok(value.to_string())
    }

    fn option<T>(
        &mut self,
        get: impl FnOnce(&mut Self) -> Result<T, ModuleImageDecodeError>,
    ) -> Result<Option<T>, ModuleImageDecodeError> {
        self.bool()?.then(|| get(self)).transpose()
    }

    fn vec<T>(
        &mut self,
        mut get: impl FnMut(&mut Self) -> Result<T, ModuleImageDecodeError>,
    ) -> Result<Vec<T>, ModuleImageDecodeError> {
        let len = self.len()?;
        // Every sequence element in this format has at least a one-byte tag
        // or scalar. Reject an impossible count before `with_capacity`, even
        // when a caller deliberately supplies maximally permissive limits.
        if len > self.bytes.len().saturating_sub(self.at) {
            return Err(ModuleImageDecodeError::Truncated);
        }
        let mut values = Vec::with_capacity(len);
        for _ in 0..len {
            values.push(get(self)?);
        }
        Ok(values)
    }

    // Whole-group replay never uses the source index or the evidence
    // needed to reuse a single item after an edit. Consume that metadata
    // with exactly the same grammar, budgets and UTF-8 checks.
    fn metadata_vec<T>(
        &mut self, keep: bool, mut get: impl FnMut(&mut Self) -> Result<T, ModuleImageDecodeError>,
    ) -> Result<Vec<T>, ModuleImageDecodeError> {
        if keep { return self.vec(get); }
        self.skip_vec(|r| get(r).map(drop))?;
        Ok(Vec::new())
    }

    fn metadata_string(&mut self, keep: bool) -> Result<String, ModuleImageDecodeError> {
        if keep { return self.string(); }
        self.skip_string()?;
        Ok(String::new())
    }

    fn metadata_bytes(&mut self, keep: bool) -> Result<Vec<u8>, ModuleImageDecodeError> {
        let len = self.len()?;
        let bytes = self.take(len)?;
        Ok(if keep { bytes.to_vec() } else { Vec::new() })
    }

    fn node<T>(
        &mut self,
        get: impl FnOnce(&mut Self) -> Result<T, ModuleImageDecodeError>,
    ) -> Result<T, ModuleImageDecodeError> {
        self.nodes_left = self
            .nodes_left
            .checked_sub(1)
            .ok_or(ModuleImageDecodeError::NodeBudget)?;
        if self.depth >= self.limits.max_depth {
            return Err(ModuleImageDecodeError::DepthBudget);
        }
        self.depth += 1;
        #[cfg(debug_assertions)]
        if self.low_water != 0 {
            let here = 0_u8;
            self.low_water = self.low_water.min(std::hint::black_box(&here) as *const u8 as usize);
        }
        let result = get(self);
        self.depth -= 1;
        result
    }

    fn finish(self) -> Result<(), ModuleImageDecodeError> {
        if self.at == self.bytes.len() {
            Ok(())
        } else {
            Err(ModuleImageDecodeError::TrailingBytes)
        }
    }

    /// The index after a [`tag::SHARED`] byte, if that is what comes next,
    /// charged as one node like the reference the writer counted.
    fn shared(&mut self) -> Result<Option<usize>, ModuleImageDecodeError> {
        if self.bytes.get(self.at) != Some(&tag::SHARED) {
            return Ok(None);
        }
        self.node(|r| {
            r.at += 1;
            Ok(Some(r.u32()? as usize))
        })
    }
}

mod tag {
    // 0–3 were the tree spelling before levels were canonical.
    pub const LEVEL_OMEGA: u8 = 4;
    pub const LEVEL_NF: u8 = 5;

    pub const LAYER_VAR: u8 = 0;
    pub const LAYER_CODE: u8 = 1;
    pub const LAYER_PROG: u8 = 2;
    pub const LAYER_META: u8 = 3;

    pub const BASE_NIL: u8 = 0;
    pub const BASE_VAR: u8 = 1;
    pub const TAIL_EMPTY: u8 = 0;
    pub const TAIL_WK: u8 = 1;

    pub const BINDING_CTX: u8 = 0;
    pub const BINDING_TY: u8 = 1;
    pub const BINDING_TM: u8 = 2;

    /// In a term's or type's place: a node written earlier ([`super::Share`]).
    pub const SHARED: u8 = 0xff;
}

/// A level as its canonical parts: `ω`, or the optional constant and the
/// `(ℓ, n)` terms. Decoding rebuilds through [`Level::of_parts`], so no image
/// can produce a non-canonical level.
fn put_level(w: &mut Writer, level: &Level) {
    w.nodes += 1;
    let Some((konst, vars)) = level.parts() else { return w.byte(tag::LEVEL_OMEGA) };
    w.byte(tag::LEVEL_NF);
    match konst {
        Some(k) => {
            w.byte(1);
            w.u64(k);
        }
        None => w.byte(0),
    }
    w.len(vars.len());
    for (var, n) in vars {
        w.u32(var.0);
        w.u64(n);
    }
}

fn get_level(r: &mut Reader<'_>) -> Result<Level, ModuleImageDecodeError> {
    r.node(|r| match r.byte()? {
        tag::LEVEL_NF => {
            let konst = match r.byte()? {
                0 => None,
                1 => Some(r.u64()?),
                tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "level constant", tag }),
            };
            let len = r.len()?;
            let mut vars = Vec::with_capacity(len);
            for _ in 0..len {
                vars.push((UnivVar(r.u32()?), r.u64()?));
            }
            Ok(Level::of_parts(konst, vars))
        }
        tag::LEVEL_OMEGA => Ok(Level::Omega),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "level", tag }),
    })
}

fn put_layer(w: &mut Writer, layer: Layer) {
    w.byte(match layer {
        Layer::Var => tag::LAYER_VAR,
        Layer::Code => tag::LAYER_CODE,
        Layer::Prog => tag::LAYER_PROG,
        Layer::Meta => tag::LAYER_META,
    });
}

fn get_layer(r: &mut Reader<'_>) -> Result<Layer, ModuleImageDecodeError> {
    match r.byte()? {
        tag::LAYER_VAR => Ok(Layer::Var),
        tag::LAYER_CODE => Ok(Layer::Code),
        tag::LAYER_PROG => Ok(Layer::Prog),
        tag::LAYER_META => Ok(Layer::Meta),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "layer", tag }),
    }
}

fn put_base(w: &mut Writer, base: CtxBase) {
    match base {
        CtxBase::Nil => w.byte(tag::BASE_NIL),
        CtxBase::Var(var) => {
            w.byte(tag::BASE_VAR);
            w.u32(var.key());
        }
    }
}

fn get_base(r: &mut Reader<'_>) -> Result<CtxBase, ModuleImageDecodeError> {
    match r.byte()? {
        tag::BASE_NIL => Ok(CtxBase::Nil),
        tag::BASE_VAR => Ok(CtxBase::Var(GlobalVar::from_key(r.u32()?))),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "context base", tag }),
    }
}

fn put_ctx(w: &mut Writer, ctx: &LocalCtx) {
    put_base(w, ctx.base);
    w.len(ctx.entries.len());
    for entry in ctx.entries.iter() {
        put_type(w, &entry.ty);
        put_level(w, &entry.level);
    }
}

fn get_ctx(r: &mut Reader<'_>) -> Result<LocalCtx, ModuleImageDecodeError> {
    let base = get_base(r)?;
    let entries = r.vec(|r| {
        Ok(CtxEntry {
            ty: type_rc(r)?,
            level: get_level(r)?,
        })
    })?;
    Ok(LocalCtx::from_vec(base, entries))
}

fn put_subst(w: &mut Writer, subst: &LocalSubst) {
    match subst.tail {
        SubstTail::Empty => w.byte(tag::TAIL_EMPTY),
        SubstTail::Wk { len, ctx_var } => {
            w.byte(tag::TAIL_WK);
            w.u32(len);
            w.u32(ctx_var.key());
        }
    }
    w.vec(&subst.terms, |w, term| put_term(w, term));
}

fn get_subst(r: &mut Reader<'_>) -> Result<LocalSubst, ModuleImageDecodeError> {
    let tail = match r.byte()? {
        tag::TAIL_EMPTY => SubstTail::Empty,
        tag::TAIL_WK => SubstTail::Wk {
            len: r.u32()?,
            ctx_var: GlobalVar::from_key(r.u32()?),
        },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "substitution tail", tag }),
    };
    let terms = r.vec(|r| Ok(term_rc(r)?))?;
    Ok(LocalSubst { tail, terms })
}

// Kernel node codecs follow below. They use a tag namespace per sort: the
// caller always knows which sort it is decoding, so tags stay compact while
// every exhaustive match remains a compile-time schema tripwire.

fn put_type(w: &mut Writer, site: &(impl Site<Type> + ?Sized)) {
    let shared_ptr = site.shared().and_then(|rc| {
        (Rc::strong_count(rc) > 1).then_some(Rc::as_ptr(rc) as usize)
    });
    if let Some(ptr) = shared_ptr {
        if let Some(&at) = w.share.type_at.get(&ptr) {
            w.nodes += 1;
            w.byte(tag::SHARED);
            w.u32(at);
            return;
        }
    }
    let b_start = w.bytes.len();
    let saved_nodes = w.nodes;
    let span_base = w.share.child_spans.len();
    w.share.depth += 1;
    put_type_node(w, site.node());
    w.share.depth -= 1;
    let (at, hit) = if w.share.child_spans.len() == span_base {
        w.share.type_keys.get_or_insert(&w.bytes[b_start..])
    } else {
        let key_start = w.share.type_keys.arena.len();
        let mut cursor = b_start;
        for &(cs, ce, child_at) in &w.share.child_spans[span_base..] {
            w.share.type_keys.arena.extend_from_slice(&w.bytes[cursor..cs]);
            w.share.type_keys.arena.push(tag::SHARED);
            w.share.type_keys.arena.extend_from_slice(&child_at.to_le_bytes());
            cursor = ce;
        }
        w.share.type_keys.arena.extend_from_slice(&w.bytes[cursor..]);
        w.share.child_spans.truncate(span_base);
        (w.share.type_keys.insert_at_tail(key_start), false)
    };
    if let Some(ptr) = shared_ptr {
        w.share.type_at.insert(ptr, at);
    }
    if hit {
        w.bytes.truncate(b_start);
        w.nodes = saved_nodes + 1;
        w.byte(tag::SHARED);
        w.u32(at);
    } else if w.share.depth > 0 {
        w.share.child_spans.push((b_start, w.bytes.len(), at));
    }
}

fn put_type_node(w: &mut Writer, ty: &Type) {
    w.nodes += 1;
    match ty {
        Type::Nat => w.byte(0),
        Type::Pi { dom_level, cod_level, dom, cod } => {
            w.byte(1); put_level(w, dom_level); put_level(w, cod_level); put_type(w, dom); put_type(w, cod);
        }
        Type::Ty(level) => { w.byte(2); put_level(w, level); }
        Type::UPi { num_vars, level, body } => {
            w.byte(3); w.u32(*num_vars); put_level(w, level); put_type(w, body);
        }
        Type::El { level, tm } => { w.byte(4); put_level(w, level); put_term(w, tm); }
        Type::Id { level, ty, lhs, rhs } => {
            w.byte(5); put_level(w, level); put_type(w, ty); put_term(w, lhs); put_term(w, rhs);
        }
        Type::SEq { level, ty, lhs, rhs } => {
            w.byte(6); put_level(w, level); put_type(w, ty); put_term(w, lhs); put_term(w, rhs);
        }
        Type::SEmpty { level } => { w.byte(7); put_level(w, level); }
        Type::Squash { level, ty } => { w.byte(8); put_level(w, level); put_type(w, ty); }
        Type::Sigma { fst_level, snd_level, fst, snd } => {
            w.byte(9); put_level(w, fst_level); put_level(w, snd_level); put_type(w, fst); put_type(w, snd);
        }
        Type::Unit { level } => { w.byte(10); put_level(w, level); }
        Type::Empty { level } => { w.byte(11); put_level(w, level); }
        Type::Sum { lhs_level, rhs_level, lhs, rhs } => {
            w.byte(12); put_level(w, lhs_level); put_level(w, rhs_level); put_type(w, lhs); put_type(w, rhs);
        }
        Type::W { shape_level, pos_level, shape, pos } => {
            w.byte(13); put_level(w, shape_level); put_level(w, pos_level); put_type(w, shape); put_type(w, pos);
        }
        Type::Vec { level, elem, len } => {
            w.byte(14); put_level(w, level); put_type(w, elem); put_term(w, len);
        }
        Type::Fin { len } => { w.byte(15); put_term(w, len); }
        Type::Wf { level, shape, arity } => {
            w.byte(16); put_level(w, level); put_type(w, shape); put_term(w, arity);
        }
        Type::GlobalTy { var, subst } => { w.byte(17); w.u32(var.key()); put_subst(w, subst); }
        Type::DVec { level, len, fam } => {
            w.byte(22); put_level(w, level); put_term(w, len); put_type(w, fam);
        }
        Type::IWf { sig, index } => {
            let IWfSig { level, idx_level, idx, shape, arity, out, child } = &**sig;
            w.byte(23); put_level(w, level); put_level(w, idx_level); put_type(w, idx); put_type(w, shape); put_term(w, arity); put_term(w, out); put_term(w, child); put_term(w, index);
        }
        Type::M { sig, index } => { w.byte(24); put_m_sig(w, sig); put_term(w, index); }
        Type::CtxPi { level, body } => { w.byte(18); put_level(w, level); put_type(w, body); }
        Type::TyPi { ctx, arg_level, body_level, body } => {
            w.byte(19); put_ctx(w, ctx); put_level(w, arg_level); put_level(w, body_level); put_type(w, body);
        }
        Type::CodeTy { ctx, level } => { w.byte(20); put_ctx(w, ctx); put_level(w, level); }
        Type::CodeTm { ctx, ty, level } => {
            w.byte(21); put_ctx(w, ctx); put_type(w, ty); put_level(w, level);
        }
    }
}

// A term's or type's children are decoded out of line. Inlined into
// `get_term`'s match, every arm's decoded fields got stack of their own, and
// a level of term nesting cost 16 KiB (`DECODE_FRAME_BYTES`).
#[inline(never)]
fn term_rc(r: &mut Reader<'_>) -> Result<Rc<Term>, ModuleImageDecodeError> {
    if let Some(at) = r.shared()? {
        return r.terms.get(at).cloned().ok_or(ModuleImageDecodeError::InvalidStructure("shared term index"));
    }
    let term = Rc::new(get_term_node(r)?);
    r.terms.push(term.clone());
    Ok(term)
}

/// A term in an inline position: a shared one is cloned out of its `Arc`,
/// which copies one node.
#[inline(never)]
fn get_term(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    Ok(Rc::unwrap_or_clone(term_rc(r)?))
}

/// An `IWf` signature, in the order tags 23 and 63 write it. Out of line
/// for the reason `term_rc` is.
#[inline(never)]
fn get_iwf_sig(r: &mut Reader<'_>) -> Result<Rc<IWfSig>, ModuleImageDecodeError> {
    let (level, idx_level) = (get_level(r)?, get_level(r)?);
    let (idx, shape) = (type_rc(r)?, type_rc(r)?);
    let (arity, out, child) = (term_rc(r)?, term_rc(r)?, term_rc(r)?);
    Ok(Rc::new(IWfSig { level, idx_level, idx, shape, arity, out, child }))
}

/// Tag 64's fields: the three levels first, `motive_level` among them, as
/// `put_term` writes them (the layout predates the shared signature). Out
/// of line for the reason `term_rc` is.
#[inline(never)]
fn get_elim_iwf(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    let (level, idx_level, motive_level) = (get_level(r)?, get_level(r)?, get_level(r)?);
    let (idx, shape) = (type_rc(r)?, type_rc(r)?);
    let (arity, out, child) = (term_rc(r)?, term_rc(r)?, term_rc(r)?);
    Ok(Term::ElimIWf {
        sig: Rc::new(IWfSig { level, idx_level, idx, shape, arity, out, child }),
        motive_level,
        motive: type_rc(r)?,
        step: term_rc(r)?,
        index: term_rc(r)?,
        scrut: term_rc(r)?,
    })
}

/// An `M` signature, as tags 24, 65 and 66 write it: the three levels,
/// then the components.
fn put_m_sig(w: &mut Writer, sig: &MSig) {
    let MSig { level, pos_level, idx_level, idx, shape, pos, next } = sig;
    put_level(w, level); put_level(w, pos_level); put_level(w, idx_level);
    put_type(w, idx); put_type(w, shape); put_type(w, pos); put_term(w, next);
}

/// [`put_m_sig`]'s reader. Out of line for the reason `term_rc` is.
#[inline(never)]
fn get_m_sig(r: &mut Reader<'_>) -> Result<Rc<MSig>, ModuleImageDecodeError> {
    let (level, pos_level, idx_level) = (get_level(r)?, get_level(r)?, get_level(r)?);
    let (idx, shape, pos) = (type_rc(r)?, type_rc(r)?, type_rc(r)?);
    Ok(Rc::new(MSig { level, pos_level, idx_level, idx, shape, pos, next: term_rc(r)? }))
}

/// Tag 67's fields. Out of line for the reason `term_rc` is.
#[inline(never)]
fn get_tm_m(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    let (level, pos_level, idx_level) = (get_level(r)?, get_level(r)?, get_level(r)?);
    Ok(Term::TmM {
        level,
        pos_level,
        idx_level,
        idx: term_rc(r)?,
        shape: term_rc(r)?,
        pos: term_rc(r)?,
        next: term_rc(r)?,
        index: term_rc(r)?,
    })
}

/// Tag 69's fields. Out of line for the reason `term_rc` is.
#[inline(never)]
fn get_tm_iwf(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    let (level, idx_level) = (get_level(r)?, get_level(r)?);
    Ok(Term::TmIWf {
        level,
        idx_level,
        idx: term_rc(r)?,
        shape: term_rc(r)?,
        arity: term_rc(r)?,
        out: term_rc(r)?,
        child: term_rc(r)?,
        index: term_rc(r)?,
    })
}

/// Tag 65's fields. Out of line for the reason `term_rc` is.
#[inline(never)]
fn get_corec(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    let sig = get_m_sig(r)?;
    let carrier_level = get_level(r)?;
    Ok(Term::Corec {
        sig,
        carrier_level,
        carrier: type_rc(r)?,
        step: term_rc(r)?,
        index: term_rc(r)?,
        seed: term_rc(r)?,
    })
}

#[inline(never)]
fn type_rc(r: &mut Reader<'_>) -> Result<Rc<Type>, ModuleImageDecodeError> {
    if let Some(at) = r.shared()? {
        return r.types.get(at).cloned().ok_or(ModuleImageDecodeError::InvalidStructure("shared type index"));
    }
    let ty = Rc::new(get_type_node(r)?);
    r.types.push(ty.clone());
    Ok(ty)
}

/// [`get_term`] for a type.
#[inline(never)]
fn get_type(r: &mut Reader<'_>) -> Result<Type, ModuleImageDecodeError> {
    Ok(Rc::unwrap_or_clone(type_rc(r)?))
}

fn get_type_node(r: &mut Reader<'_>) -> Result<Type, ModuleImageDecodeError> {
    r.node(|r| Ok(match r.byte()? {
        0 => Type::Nat,
        1 => Type::Pi { dom_level: get_level(r)?, cod_level: get_level(r)?, dom: type_rc(r)?, cod: type_rc(r)? },
        2 => Type::Ty(get_level(r)?),
        3 => Type::UPi { num_vars: r.u32()?, level: get_level(r)?, body: type_rc(r)? },
        4 => Type::El { level: get_level(r)?, tm: term_rc(r)? },
        5 => Type::Id { level: get_level(r)?, ty: type_rc(r)?, lhs: term_rc(r)?, rhs: term_rc(r)? },
        6 => Type::SEq { level: get_level(r)?, ty: type_rc(r)?, lhs: term_rc(r)?, rhs: term_rc(r)? },
        7 => Type::SEmpty { level: get_level(r)? },
        8 => Type::Squash { level: get_level(r)?, ty: type_rc(r)? },
        9 => Type::Sigma { fst_level: get_level(r)?, snd_level: get_level(r)?, fst: type_rc(r)?, snd: type_rc(r)? },
        10 => Type::Unit { level: get_level(r)? },
        11 => Type::Empty { level: get_level(r)? },
        12 => Type::Sum { lhs_level: get_level(r)?, rhs_level: get_level(r)?, lhs: type_rc(r)?, rhs: type_rc(r)? },
        13 => Type::W { shape_level: get_level(r)?, pos_level: get_level(r)?, shape: type_rc(r)?, pos: type_rc(r)? },
        14 => Type::Vec { level: get_level(r)?, elem: type_rc(r)?, len: term_rc(r)? },
        15 => Type::Fin { len: term_rc(r)? },
        16 => Type::Wf { level: get_level(r)?, shape: type_rc(r)?, arity: term_rc(r)? },
        17 => Type::GlobalTy { var: GlobalVar::from_key(r.u32()?), subst: Box::new(get_subst(r)?) },
        18 => Type::CtxPi { level: get_level(r)?, body: type_rc(r)? },
        19 => Type::TyPi { ctx: Box::new(get_ctx(r)?), arg_level: get_level(r)?, body_level: get_level(r)?, body: type_rc(r)? },
        20 => Type::CodeTy { ctx: get_ctx(r)?, level: get_level(r)? },
        21 => Type::CodeTm { ctx: get_ctx(r)?, ty: type_rc(r)?, level: get_level(r)? },
        22 => Type::DVec { level: get_level(r)?, len: term_rc(r)?, fam: type_rc(r)? },
        23 => Type::IWf { sig: get_iwf_sig(r)?, index: term_rc(r)? },
        24 => Type::M { sig: get_m_sig(r)?, index: term_rc(r)? },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "type", tag }),
    }))
}

fn put_term(w: &mut Writer, site: &(impl Site<Term> + ?Sized)) {
    let shared_ptr = site.shared().and_then(|rc| {
        (Rc::strong_count(rc) > 1).then_some(Rc::as_ptr(rc) as usize)
    });
    if let Some(ptr) = shared_ptr {
        if let Some(&at) = w.share.term_at.get(&ptr) {
            w.nodes += 1;
            w.byte(tag::SHARED);
            w.u32(at);
            return;
        }
    }
    let b_start = w.bytes.len();
    let saved_nodes = w.nodes;
    let span_base = w.share.child_spans.len();
    w.share.depth += 1;
    put_term_node(w, site.node());
    w.share.depth -= 1;
    let (at, hit) = if w.share.child_spans.len() == span_base {
        w.share.term_keys.get_or_insert(&w.bytes[b_start..])
    } else {
        let key_start = w.share.term_keys.arena.len();
        let mut cursor = b_start;
        for &(cs, ce, child_at) in &w.share.child_spans[span_base..] {
            w.share.term_keys.arena.extend_from_slice(&w.bytes[cursor..cs]);
            w.share.term_keys.arena.push(tag::SHARED);
            w.share.term_keys.arena.extend_from_slice(&child_at.to_le_bytes());
            cursor = ce;
        }
        w.share.term_keys.arena.extend_from_slice(&w.bytes[cursor..]);
        w.share.child_spans.truncate(span_base);
        (w.share.term_keys.insert_at_tail(key_start), false)
    };
    if let Some(ptr) = shared_ptr {
        w.share.term_at.insert(ptr, at);
    }
    if hit {
        w.bytes.truncate(b_start);
        w.nodes = saved_nodes + 1;
        w.byte(tag::SHARED);
        w.u32(at);
    } else if w.share.depth > 0 {
        w.share.child_spans.push((b_start, w.bytes.len(), at));
    }
}

fn put_term_node(w: &mut Writer, term: &Term) {
    w.nodes += 1;
    match term {
        Term::Var(var) => { w.byte(0); w.u32(var.0); }
        Term::TmNat => w.byte(1),
        Term::TmPi { dom_level, cod_level, dom, cod } => {
            w.byte(2); put_level(w, dom_level); put_level(w, cod_level); put_term(w, dom); put_term(w, cod);
        }
        Term::TmTy(level) => { w.byte(3); put_level(w, level); }
        Term::TmId { level, ty, lhs, rhs } => {
            w.byte(4); put_level(w, level); put_term(w, ty); put_term(w, lhs); put_term(w, rhs);
        }
        Term::TmSEq { level, ty, lhs, rhs } => {
            w.byte(5); put_level(w, level); put_term(w, ty); put_term(w, lhs); put_term(w, rhs);
        }
        Term::TmSEmpty { level } => { w.byte(6); put_level(w, level); }
        Term::TmSquash { level, ty } => { w.byte(7); put_level(w, level); put_term(w, ty); }
        Term::TmSigma { fst_level, snd_level, fst, snd } => {
            w.byte(8); put_level(w, fst_level); put_level(w, snd_level); put_term(w, fst); put_term(w, snd);
        }
        Term::TmUnit { level } => { w.byte(9); put_level(w, level); }
        Term::TmEmpty { level } => { w.byte(10); put_level(w, level); }
        Term::TmSum { lhs_level, rhs_level, lhs, rhs } => {
            w.byte(11); put_level(w, lhs_level); put_level(w, rhs_level); put_term(w, lhs); put_term(w, rhs);
        }
        Term::TmW { shape_level, pos_level, shape, pos } => {
            w.byte(12); put_level(w, shape_level); put_level(w, pos_level); put_term(w, shape); put_term(w, pos);
        }
        Term::TmVec { level, elem, len } => {
            w.byte(13); put_level(w, level); put_term(w, elem); put_term(w, len);
        }
        Term::TmFin { len } => { w.byte(14); put_term(w, len); }
        Term::TmWf { level, shape, arity } => {
            w.byte(15); put_level(w, level); put_term(w, shape); put_term(w, arity);
        }
        Term::TmDVec { level, len, fam } => {
            w.byte(68); put_level(w, level); put_term(w, len); put_term(w, fam);
        }
        Term::TmIWf { level, idx_level, idx, shape, arity, out, child, index } => {
            w.byte(69); put_level(w, level); put_level(w, idx_level); put_term(w, idx); put_term(w, shape); put_term(w, arity); put_term(w, out); put_term(w, child); put_term(w, index);
        }
        Term::TmM { level, pos_level, idx_level, idx, shape, pos, next, index } => {
            w.byte(67); put_level(w, level); put_level(w, pos_level); put_level(w, idx_level); put_term(w, idx); put_term(w, shape); put_term(w, pos); put_term(w, next); put_term(w, index);
        }
        Term::Zero => w.byte(16),
        Term::Succ(term) => { w.byte(17); put_term(w, term); }
        Term::ElimNat { level, motive, base, step, scrut } => {
            w.byte(18); put_level(w, level); put_type(w, motive); put_term(w, base); put_term(w, step); put_term(w, scrut);
        }
        Term::Refl { level, ty, tm } => {
            w.byte(19); put_level(w, level); put_type(w, ty); put_term(w, tm);
        }
        Term::J { ty_level, motive_level, ty, lhs, motive, case, rhs, proof } => {
            w.byte(20); put_level(w, ty_level); put_level(w, motive_level); put_type(w, ty); put_term(w, lhs); put_type(w, motive); put_term(w, case); put_term(w, rhs); put_term(w, proof);
        }
        Term::SRefl { level, ty, tm } => {
            w.byte(21); put_level(w, level); put_type(w, ty); put_term(w, tm);
        }
        Term::Squash { level, ty, tm } => {
            w.byte(22); put_level(w, level); put_type(w, ty); put_term(w, tm);
        }
        // 23 was `transp` (retired with it; docs/kernel/iwf-former-design.md §13).
        Term::ElimSEmpty { level, scrut_level, motive, scrut } => {
            w.byte(24); put_level(w, level); put_level(w, scrut_level); put_type(w, motive); put_term(w, scrut);
        }
        Term::ElimSquash { src_level, dst_level, src_ty, motive, case, scrut } => {
            w.byte(25); put_level(w, src_level); put_level(w, dst_level); put_type(w, src_ty); put_type(w, motive); put_term(w, case); put_term(w, scrut);
        }
        Term::UnsquashEmpty { level, scrut } => {
            w.byte(72); put_level(w, level); put_term(w, scrut);
        }
        Term::Pair { fst_level, snd_level, fst_ty, snd_ty, fst, snd } => {
            w.byte(26); put_level(w, fst_level); put_level(w, snd_level); put_type(w, fst_ty); put_type(w, snd_ty); put_term(w, fst); put_term(w, snd);
        }
        Term::Fst { fst_level, snd_level, fst_ty, snd_ty, pair } => {
            w.byte(27); put_level(w, fst_level); put_level(w, snd_level); put_type(w, fst_ty); put_type(w, snd_ty); put_term(w, pair);
        }
        Term::Snd { fst_level, snd_level, fst_ty, snd_ty, pair } => {
            w.byte(28); put_level(w, fst_level); put_level(w, snd_level); put_type(w, fst_ty); put_type(w, snd_ty); put_term(w, pair);
        }
        Term::Triv { level } => { w.byte(29); put_level(w, level); }
        Term::ElimEmpty { level, scrut_level, motive, scrut } => {
            w.byte(30); put_level(w, level); put_level(w, scrut_level); put_type(w, motive); put_term(w, scrut);
        }
        Term::Inl { lhs_level, rhs_level, lhs, rhs, val } => {
            w.byte(31); put_level(w, lhs_level); put_level(w, rhs_level); put_type(w, lhs); put_type(w, rhs); put_term(w, val);
        }
        Term::Inr { lhs_level, rhs_level, lhs, rhs, val } => {
            w.byte(32); put_level(w, lhs_level); put_level(w, rhs_level); put_type(w, lhs); put_type(w, rhs); put_term(w, val);
        }
        Term::Case { lhs_level, rhs_level, motive_level, lhs, rhs, motive, case_l, case_r, scrut } => {
            w.byte(33); put_level(w, lhs_level); put_level(w, rhs_level); put_level(w, motive_level); put_type(w, lhs); put_type(w, rhs); put_type(w, motive); put_term(w, case_l); put_term(w, case_r); put_term(w, scrut);
        }
        Term::Sup { shape_level, pos_level, shape_ty, pos_ty, label, children } => {
            w.byte(34); put_level(w, shape_level); put_level(w, pos_level); put_type(w, shape_ty); put_type(w, pos_ty); put_term(w, label); put_term(w, children);
        }
        Term::ElimW { shape_level, pos_level, motive_level, shape, pos, motive, step, scrut } => {
            w.byte(35); put_level(w, shape_level); put_level(w, pos_level); put_level(w, motive_level); put_type(w, shape); put_type(w, pos); put_type(w, motive); put_term(w, step); put_term(w, scrut);
        }
        Term::Supf { level, shape, arity, label, children } => {
            w.byte(36); put_level(w, level); put_type(w, shape); put_term(w, arity); put_term(w, label); put_term(w, children);
        }
        Term::ElimWf { level, motive_level, shape, arity, motive, step, scrut } => {
            w.byte(37); put_level(w, level); put_level(w, motive_level); put_type(w, shape); put_term(w, arity); put_type(w, motive); put_term(w, step); put_term(w, scrut);
        }
        Term::Supi { sig, label, children } => {
            let IWfSig { level, idx_level, idx, shape, arity, out, child } = &**sig;
            w.byte(63); put_level(w, level); put_level(w, idx_level); put_type(w, idx); put_type(w, shape); put_term(w, arity); put_term(w, out); put_term(w, child); put_term(w, label); put_term(w, children);
        }
        Term::ElimIWf { sig, motive_level, motive, step, index, scrut } => {
            let IWfSig { level, idx_level, idx, shape, arity, out, child } = &**sig;
            w.byte(64); put_level(w, level); put_level(w, idx_level); put_level(w, motive_level); put_type(w, idx); put_type(w, shape); put_term(w, arity); put_term(w, out); put_term(w, child); put_type(w, motive); put_term(w, step); put_term(w, index); put_term(w, scrut);
        }
        Term::Corec { sig, carrier_level, carrier, step, index, seed } => {
            w.byte(65); put_m_sig(w, sig); put_level(w, carrier_level); put_type(w, carrier); put_term(w, step); put_term(w, index); put_term(w, seed);
        }
        Term::Out { sig, index, scrut } => {
            w.byte(66); put_m_sig(w, sig); put_term(w, index); put_term(w, scrut);
        }
        Term::Lam { dom_level, cod_level, dom, body } => {
            w.byte(38); put_level(w, dom_level); put_level(w, cod_level); put_type(w, dom); put_term(w, body);
        }
        Term::App { fun, dom_level, cod_level, dom, cod, arg } => {
            w.byte(39); put_term(w, fun); put_level(w, dom_level); put_level(w, cod_level); put_type(w, dom); put_type(w, cod); put_term(w, arg);
        }
        Term::ULam { num_vars, level, body } => {
            w.byte(40); w.u32(*num_vars); put_level(w, level); put_term(w, body);
        }
        Term::UApp { fun, levels } => {
            w.byte(41); put_term(w, fun); w.vec(levels, put_level);
        }
        Term::GlobalTm { var, subst } => { w.byte(42); w.u32(var.key()); put_subst(w, subst); }
        Term::CtxLam { level, body } => { w.byte(43); put_level(w, level); put_term(w, body); }
        Term::CtxApp { fun, ctx } => { w.byte(44); put_term(w, fun); put_ctx(w, ctx); }
        Term::TyLam { ctx, arg_level, body_level, body } => {
            w.byte(45); put_ctx(w, ctx); put_level(w, arg_level); put_level(w, body_level); put_term(w, body);
        }
        Term::TyApp { fun, arg } => { w.byte(46); put_term(w, fun); put_type(w, arg); }
        Term::BoxTy(ty) => { w.byte(47); put_type(w, ty); }
        Term::BoxTm(term) => { w.byte(48); put_term(w, term); }
        Term::LetBoxTy { motive_level, code_level, ctx, motive, body, scrut } => {
            w.byte(49); put_level(w, motive_level); put_level(w, code_level); put_ctx(w, ctx); put_type(w, motive); put_term(w, body); put_term(w, scrut);
        }
        Term::LetBoxTm { motive_level, code_level, ctx, ty, motive, body, scrut } => {
            w.byte(50); put_level(w, motive_level); put_level(w, code_level); put_ctx(w, ctx); put_type(w, ty); put_type(w, motive); put_term(w, body); put_term(w, scrut);
        }
        Term::ElimCodeTy { ty_motive_level, tm_motive_level, motives, branches, code_level, ctx, scrut } => {
            w.byte(51); put_level(w, ty_motive_level); put_level(w, tm_motive_level); put_motives(w, motives); put_branches(w, branches); put_level(w, code_level); put_ctx(w, ctx); put_term(w, scrut);
        }
        Term::ElimCodeTm { ty_motive_level, tm_motive_level, motives, branches, code_level, ctx, ty, scrut } => {
            w.byte(52); put_level(w, ty_motive_level); put_level(w, tm_motive_level); put_motives(w, motives); put_branches(w, branches); put_level(w, code_level); put_ctx(w, ctx); put_type(w, ty); put_term(w, scrut);
        }
        Term::NatLit(n) => { w.byte(53); w.numeral(n); }
        // The checked spellings (docs/elaborator/intro-by-type-design.md). New tags, so
        // an older reader refuses the byte rather than mis-decoding it; the
        // image's `SemanticsIdentity` already changes with the kernel's
        // sources, so a stored image from before this change is a miss and
        // never reaches this reader at all.
        // The intros' annotation is optional (design §2.1) and gets its own
        // tag rather than a presence byte, so the unannotated spelling — the
        // one the emitters write almost everywhere — costs one byte and no
        // type at all.
        Term::PairAt { ty: Some(ty), fst, snd } => { w.byte(54); put_type(w, ty); put_term(w, fst); put_term(w, snd); }
        Term::InlAt { ty: Some(ty), val } => { w.byte(55); put_type(w, ty); put_term(w, val); }
        Term::InrAt { ty: Some(ty), val } => { w.byte(56); put_type(w, ty); put_term(w, val); }
        Term::FstAt { pair } => { w.byte(57); put_term(w, pair); }
        Term::SndAt { pair } => { w.byte(58); put_term(w, pair); }
        Term::PairAt { ty: None, fst, snd } => { w.byte(59); put_term(w, fst); put_term(w, snd); }
        Term::InlAt { ty: None, val } => { w.byte(60); put_term(w, val); }
        Term::InrAt { ty: None, val } => { w.byte(61); put_term(w, val); }
        Term::AppAt { fun, arg } => { w.byte(62); put_term(w, fun); put_term(w, arg); }
        // A packed vector literal (docs/kernel/bitvector-literal-entry-design.md
        // §3): its two elements and its word, never the chain it spells.
        Term::VecLit { level, elem, zero, one, width, bits } => {
            w.byte(70); put_level(w, level); put_type(w, elem); put_term(w, zero); put_term(w, one); w.u32(*width); w.u64(*bits);
        }
        // A vector-items node: its live elements, written from the start.
        Term::VecItems { level, elem, items, from } => {
            let live = items.get(*from as usize..).unwrap_or(&[]);
            w.byte(71); put_level(w, level); put_type(w, elem); w.len(live.len());
            for item in live {
                put_term(w, item);
            }
        }
    }
}

fn get_term_node(r: &mut Reader<'_>) -> Result<Term, ModuleImageDecodeError> {
    r.node(|r| Ok(match r.byte()? {
        0 => Term::Var(LocalVar(r.u32()?)),
        1 => Term::TmNat,
        2 => Term::TmPi { dom_level: get_level(r)?, cod_level: get_level(r)?, dom: term_rc(r)?, cod: term_rc(r)? },
        3 => Term::TmTy(get_level(r)?),
        4 => Term::TmId { level: get_level(r)?, ty: term_rc(r)?, lhs: term_rc(r)?, rhs: term_rc(r)? },
        5 => Term::TmSEq { level: get_level(r)?, ty: term_rc(r)?, lhs: term_rc(r)?, rhs: term_rc(r)? },
        6 => Term::TmSEmpty { level: get_level(r)? },
        7 => Term::TmSquash { level: get_level(r)?, ty: term_rc(r)? },
        8 => Term::TmSigma { fst_level: get_level(r)?, snd_level: get_level(r)?, fst: term_rc(r)?, snd: term_rc(r)? },
        9 => Term::TmUnit { level: get_level(r)? },
        10 => Term::TmEmpty { level: get_level(r)? },
        11 => Term::TmSum { lhs_level: get_level(r)?, rhs_level: get_level(r)?, lhs: term_rc(r)?, rhs: term_rc(r)? },
        12 => Term::TmW { shape_level: get_level(r)?, pos_level: get_level(r)?, shape: term_rc(r)?, pos: term_rc(r)? },
        13 => Term::TmVec { level: get_level(r)?, elem: term_rc(r)?, len: term_rc(r)? },
        14 => Term::TmFin { len: term_rc(r)? },
        15 => Term::TmWf { level: get_level(r)?, shape: term_rc(r)?, arity: term_rc(r)? },
        16 => Term::Zero,
        17 => Term::Succ(term_rc(r)?),
        18 => Term::ElimNat { level: get_level(r)?, motive: type_rc(r)?, base: term_rc(r)?, step: term_rc(r)?, scrut: term_rc(r)? },
        19 => Term::Refl { level: get_level(r)?, ty: type_rc(r)?, tm: term_rc(r)? },
        20 => Term::J { ty_level: get_level(r)?, motive_level: get_level(r)?, ty: type_rc(r)?, lhs: term_rc(r)?, motive: type_rc(r)?, case: term_rc(r)?, rhs: term_rc(r)?, proof: term_rc(r)? },
        21 => Term::SRefl { level: get_level(r)?, ty: type_rc(r)?, tm: term_rc(r)? },
        22 => Term::Squash { level: get_level(r)?, ty: type_rc(r)?, tm: term_rc(r)? },
        24 => Term::ElimSEmpty { level: get_level(r)?, scrut_level: get_level(r)?, motive: type_rc(r)?, scrut: term_rc(r)? },
        25 => Term::ElimSquash { src_level: get_level(r)?, dst_level: get_level(r)?, src_ty: type_rc(r)?, motive: type_rc(r)?, case: term_rc(r)?, scrut: term_rc(r)? },
        26 => Term::Pair { fst_level: get_level(r)?, snd_level: get_level(r)?, fst_ty: type_rc(r)?, snd_ty: type_rc(r)?, fst: term_rc(r)?, snd: term_rc(r)? },
        27 => Term::Fst { fst_level: get_level(r)?, snd_level: get_level(r)?, fst_ty: type_rc(r)?, snd_ty: type_rc(r)?, pair: term_rc(r)? },
        28 => Term::Snd { fst_level: get_level(r)?, snd_level: get_level(r)?, fst_ty: type_rc(r)?, snd_ty: type_rc(r)?, pair: term_rc(r)? },
        29 => Term::Triv { level: get_level(r)? },
        30 => Term::ElimEmpty { level: get_level(r)?, scrut_level: get_level(r)?, motive: type_rc(r)?, scrut: term_rc(r)? },
        31 => Term::Inl { lhs_level: get_level(r)?, rhs_level: get_level(r)?, lhs: type_rc(r)?, rhs: type_rc(r)?, val: term_rc(r)? },
        32 => Term::Inr { lhs_level: get_level(r)?, rhs_level: get_level(r)?, lhs: type_rc(r)?, rhs: type_rc(r)?, val: term_rc(r)? },
        33 => Term::Case { lhs_level: get_level(r)?, rhs_level: get_level(r)?, motive_level: get_level(r)?, lhs: type_rc(r)?, rhs: type_rc(r)?, motive: type_rc(r)?, case_l: term_rc(r)?, case_r: term_rc(r)?, scrut: term_rc(r)? },
        34 => Term::Sup { shape_level: get_level(r)?, pos_level: get_level(r)?, shape_ty: type_rc(r)?, pos_ty: type_rc(r)?, label: term_rc(r)?, children: term_rc(r)? },
        35 => Term::ElimW { shape_level: get_level(r)?, pos_level: get_level(r)?, motive_level: get_level(r)?, shape: type_rc(r)?, pos: type_rc(r)?, motive: type_rc(r)?, step: term_rc(r)?, scrut: term_rc(r)? },
        36 => Term::Supf { level: get_level(r)?, shape: type_rc(r)?, arity: term_rc(r)?, label: term_rc(r)?, children: term_rc(r)? },
        37 => Term::ElimWf { level: get_level(r)?, motive_level: get_level(r)?, shape: type_rc(r)?, arity: term_rc(r)?, motive: type_rc(r)?, step: term_rc(r)?, scrut: term_rc(r)? },
        38 => Term::Lam { dom_level: get_level(r)?, cod_level: get_level(r)?, dom: type_rc(r)?, body: term_rc(r)? },
        39 => Term::App { fun: term_rc(r)?, dom_level: get_level(r)?, cod_level: get_level(r)?, dom: type_rc(r)?, cod: type_rc(r)?, arg: term_rc(r)? },
        40 => Term::ULam { num_vars: r.u32()?, level: get_level(r)?, body: term_rc(r)? },
        41 => Term::UApp { fun: term_rc(r)?, levels: r.vec(get_level)? },
        42 => Term::GlobalTm { var: GlobalVar::from_key(r.u32()?), subst: get_subst(r)? },
        43 => Term::CtxLam { level: get_level(r)?, body: term_rc(r)? },
        44 => Term::CtxApp { fun: term_rc(r)?, ctx: get_ctx(r)? },
        45 => Term::TyLam { ctx: get_ctx(r)?, arg_level: get_level(r)?, body_level: get_level(r)?, body: term_rc(r)? },
        46 => Term::TyApp { fun: term_rc(r)?, arg: type_rc(r)? },
        47 => Term::BoxTy(type_rc(r)?),
        48 => Term::BoxTm(term_rc(r)?),
        49 => Term::LetBoxTy { motive_level: get_level(r)?, code_level: get_level(r)?, ctx: get_ctx(r)?, motive: type_rc(r)?, body: term_rc(r)?, scrut: term_rc(r)? },
        50 => Term::LetBoxTm { motive_level: get_level(r)?, code_level: get_level(r)?, ctx: get_ctx(r)?, ty: type_rc(r)?, motive: type_rc(r)?, body: term_rc(r)?, scrut: term_rc(r)? },
        51 => Term::ElimCodeTy { ty_motive_level: get_level(r)?, tm_motive_level: get_level(r)?, motives: Rc::new(get_motives(r)?), branches: Rc::new(get_branches(r)?), code_level: get_level(r)?, ctx: get_ctx(r)?, scrut: term_rc(r)? },
        52 => Term::ElimCodeTm { ty_motive_level: get_level(r)?, tm_motive_level: get_level(r)?, motives: Rc::new(get_motives(r)?), branches: Rc::new(get_branches(r)?), code_level: get_level(r)?, ctx: get_ctx(r)?, ty: type_rc(r)?, scrut: term_rc(r)? },
        53 => Term::NatLit(r.numeral()?),
        54 => Term::PairAt { ty: Some(type_rc(r)?), fst: term_rc(r)?, snd: term_rc(r)? },
        55 => Term::InlAt { ty: Some(type_rc(r)?), val: term_rc(r)? },
        56 => Term::InrAt { ty: Some(type_rc(r)?), val: term_rc(r)? },
        57 => Term::FstAt { pair: term_rc(r)? },
        58 => Term::SndAt { pair: term_rc(r)? },
        59 => Term::PairAt { ty: None, fst: term_rc(r)?, snd: term_rc(r)? },
        60 => Term::InlAt { ty: None, val: term_rc(r)? },
        61 => Term::InrAt { ty: None, val: term_rc(r)? },
        62 => Term::AppAt { fun: term_rc(r)?, arg: term_rc(r)? },
        63 => Term::Supi { sig: get_iwf_sig(r)?, label: term_rc(r)?, children: term_rc(r)? },
        64 => get_elim_iwf(r)?,
        65 => get_corec(r)?,
        66 => Term::Out { sig: get_m_sig(r)?, index: term_rc(r)?, scrut: term_rc(r)? },
        67 => get_tm_m(r)?,
        68 => Term::TmDVec { level: get_level(r)?, len: term_rc(r)?, fam: term_rc(r)? },
        69 => get_tm_iwf(r)?,
        70 => {
            let (level, elem, zero, one) = (get_level(r)?, type_rc(r)?, term_rc(r)?, term_rc(r)?);
            let (width, bits) = (r.u32()?, r.u64()?);
            Term::VecLit { level, elem, zero, one, width, bits }
        }
        71 => {
            let (level, elem) = (get_level(r)?, type_rc(r)?);
            let n = r.len()?;
            let items = (0..n).map(|_| term_rc(r)).collect::<Result<Vec<_>, _>>()?;
            if items.is_empty() {
                return Err(ModuleImageDecodeError::InvalidTag { sort: "term", tag: 71 });
            }
            Term::VecItems { level, elem, items: items.into(), from: 0 }
        }
        72 => Term::UnsquashEmpty { level: get_level(r)?, scrut: term_rc(r)? },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "term", tag }),
    }))
}

fn put_motives(w: &mut Writer, motives: &Motives) {
    put_type(w, &motives.ty_motive);
    put_type(w, &motives.tm_motive);
}

fn get_motives(r: &mut Reader<'_>) -> Result<Motives, ModuleImageDecodeError> {
    Ok(Motives {
        ty_motive: type_rc(r)?,
        tm_motive: type_rc(r)?,
    })
}

fn branch_terms(branches: &Branches) -> [&Rc<Term>; 66] {
    let Branches {
        ty_nat, ty_pi, ty_ty, ty_el, ty_id, ty_sigma, ty_unit, ty_empty,
        tm_var, tm_nat, tm_pi, tm_ty, tm_zero, tm_succ, tm_elim_nat, tm_lam, tm_app,
        tm_id, tm_refl, tm_j, tm_sigma, tm_pair, tm_fst, tm_snd, tm_unit, tm_empty,
        tm_triv, tm_elim_empty, ty_sum, tm_sum, tm_inl, tm_inr, tm_case, ty_w, tm_w,
        tm_sup, tm_elim_w, ty_vec, tm_vec, ty_fin, tm_fin, ty_wf, tm_wf, tm_supf,
        tm_elim_wf, ty_seq, tm_seq, ty_sempty, tm_sempty, tm_srefl,
        tm_elim_sempty, ty_squash, tm_squash, tm_squash_in, tm_elim_squash, tm_unsquash_empty,
        ty_m, tm_m, tm_corec, tm_out,
        ty_dvec, tm_dvec, ty_iwf, tm_iwf, tm_sup_i, tm_elim_iwf,
    } = branches;
    [
        ty_nat, ty_pi, ty_ty, ty_el, ty_id, ty_sigma, ty_unit, ty_empty,
        tm_var, tm_nat, tm_pi, tm_ty, tm_zero, tm_succ, tm_elim_nat, tm_lam, tm_app,
        tm_id, tm_refl, tm_j, tm_sigma, tm_pair, tm_fst, tm_snd, tm_unit, tm_empty,
        tm_triv, tm_elim_empty, ty_sum, tm_sum, tm_inl, tm_inr, tm_case, ty_w, tm_w,
        tm_sup, tm_elim_w, ty_vec, tm_vec, ty_fin, tm_fin, ty_wf, tm_wf, tm_supf,
        tm_elim_wf, ty_seq, tm_seq, ty_sempty, tm_sempty, tm_srefl,
        tm_elim_sempty, ty_squash, tm_squash, tm_squash_in, tm_elim_squash, tm_unsquash_empty,
        ty_m, tm_m, tm_corec, tm_out,
        ty_dvec, tm_dvec, ty_iwf, tm_iwf, tm_sup_i, tm_elim_iwf,
    ]
}

fn put_branches(w: &mut Writer, branches: &Branches) {
    for term in branch_terms(branches) {
        put_term(w, term);
    }
}

fn get_branches(r: &mut Reader<'_>) -> Result<Branches, ModuleImageDecodeError> {
    let mut terms = Vec::with_capacity(66);
    for _ in 0..66 {
        terms.push(term_rc(r)?);
    }
    let [
        ty_nat, ty_pi, ty_ty, ty_el, ty_id, ty_sigma, ty_unit, ty_empty,
        tm_var, tm_nat, tm_pi, tm_ty, tm_zero, tm_succ, tm_elim_nat, tm_lam, tm_app,
        tm_id, tm_refl, tm_j, tm_sigma, tm_pair, tm_fst, tm_snd, tm_unit, tm_empty,
        tm_triv, tm_elim_empty, ty_sum, tm_sum, tm_inl, tm_inr, tm_case, ty_w, tm_w,
        tm_sup, tm_elim_w, ty_vec, tm_vec, ty_fin, tm_fin, ty_wf, tm_wf, tm_supf,
        tm_elim_wf, ty_seq, tm_seq, ty_sempty, tm_sempty, tm_srefl,
        tm_elim_sempty, ty_squash, tm_squash, tm_squash_in, tm_elim_squash, tm_unsquash_empty,
        ty_m, tm_m, tm_corec, tm_out,
        ty_dvec, tm_dvec, ty_iwf, tm_iwf, tm_sup_i, tm_elim_iwf,
    ]: [Rc<Term>; 66] = terms.try_into().unwrap();
    Ok(Branches {
        ty_nat, ty_pi, ty_ty, ty_el, ty_id, ty_sigma, ty_unit, ty_empty,
        tm_var, tm_nat, tm_pi, tm_ty, tm_zero, tm_succ, tm_elim_nat, tm_lam, tm_app,
        tm_id, tm_refl, tm_j, tm_sigma, tm_pair, tm_fst, tm_snd, tm_unit, tm_empty,
        tm_triv, tm_elim_empty, ty_sum, tm_sum, tm_inl, tm_inr, tm_case, ty_w, tm_w,
        tm_sup, tm_elim_w, ty_vec, tm_vec, ty_fin, tm_fin, ty_wf, tm_wf, tm_supf,
        tm_elim_wf, ty_seq, tm_seq, ty_sempty, tm_sempty, tm_srefl,
        tm_elim_sempty, ty_squash, tm_squash, tm_squash_in, tm_elim_squash, tm_unsquash_empty,
        ty_m, tm_m, tm_corec, tm_out,
        ty_dvec, tm_dvec, ty_iwf, tm_iwf, tm_sup_i, tm_elim_iwf,
    })
}

// A probe program contains only evaluator inputs, never declarations for
// installation in a kernel context. Share the bounded term codec across
// all bodies, preserving the absolute positions their terms were built at.
const PROGRAM_MAGIC: &[u8; 8] = b"HTHRUN\0\x01";
const PROGRAM_BYTES: usize = 64 << 20;

pub(crate) fn encode_program(program: &heather_run::Program, roots: &[usize]) -> Option<Vec<u8>> {
    use crate::function_ir_source::RUN_PRIMS;
    let mut w = Writer::default();
    w.bytes.extend_from_slice(PROGRAM_MAGIC);
    w.usize(program.len);
    let mut bodies: Vec<_> = program.bodies.iter().collect();
    bodies.sort_unstable_by_key(|&(&at, _)| at);
    w.len(bodies.len());
    for (&at, (arity, body)) in bodies {
        w.usize(at);
        w.usize(*arity);
        put_term(&mut w, body);
        if w.bytes.len() > PROGRAM_BYTES { return None; }
    }
    let mut prims: Vec<_> = program.prims.iter().collect();
    prims.sort_unstable_by_key(|&(&at, _)| at);
    w.len(prims.len());
    for (&at, &prim) in prims {
        w.usize(at);
        w.byte(RUN_PRIMS.iter().position(|&(_, p)| p == prim)? as u8);
    }
    let mut redirects: Vec<_> = program.csimp.iter().collect();
    redirects.sort_unstable_by_key(|&(&at, _)| at);
    w.len(redirects.len());
    for (&from, &to) in redirects {
        w.usize(from);
        w.usize(to);
    }
    w.vec(roots, |w, &at| w.usize(at));
    (w.bytes.len() <= PROGRAM_BYTES).then_some(w.bytes)
}

pub(crate) fn decode_program(bytes: &[u8]) -> Option<(heather_run::Program, Vec<usize>)> {
    use crate::function_ir_source::RUN_PRIMS;
    let limits = ModuleImageLimits { max_bytes: PROGRAM_BYTES, ..Default::default() };
    decode_on_own_stack(&limits, || {
        let bad = || ModuleImageDecodeError::InvalidStructure("sparse program");
        let mut r = Reader::new(bytes, limits)?;
        if r.take(PROGRAM_MAGIC.len())? != PROGRAM_MAGIC { return Err(bad()); }
        let len = r.usize()?;
        if len > u32::MAX as usize { return Err(bad()); }
        let mut bodies = HashMap::new();
        for _ in 0..r.len()? {
            let at = r.usize()?;
            let arity = r.len()?;
            if at >= len || bodies.insert(at, (arity, term_rc(&mut r)?)).is_some() { return Err(bad()); }
        }
        let mut prims = heather_run::Prims::new();
        for _ in 0..r.len()? {
            let at = r.usize()?;
            let prim = RUN_PRIMS.get(r.byte()? as usize).ok_or_else(bad)?.1;
            if at >= len || prims.insert(at, prim).is_some() { return Err(bad()); }
        }
        let mut csimp = heather_run::Csimp::new();
        for _ in 0..r.len()? {
            let from = r.usize()?;
            let to = r.usize()?;
            if !bodies.contains_key(&from) || !bodies.contains_key(&to) || csimp.insert(from, to).is_some() { return Err(bad()); }
        }
        let count = r.len()?;
        if !(1..=64).contains(&count) { return Err(bad()); }
        let mut roots = Vec::with_capacity(count);
        for _ in 0..count {
            let at = r.usize()?;
            if !bodies.contains_key(&at) { return Err(bad()); }
            roots.push(at);
        }
        r.finish()?;
        Ok((heather_run::Program { len, bodies, prims, csimp }, roots))
    }).ok()
}

fn put_binding(w: &mut Writer, binding: &GlobalBinding) {
    w.nodes += 1;
    match binding {
        GlobalBinding::Ctx => w.byte(tag::BINDING_CTX),
        GlobalBinding::Ty { ctx, layer, level } => {
            w.byte(tag::BINDING_TY); put_ctx(w, ctx); put_layer(w, *layer); put_level(w, level);
        }
        GlobalBinding::Tm { ctx, layer, ty, level, body } => {
            w.byte(tag::BINDING_TM); put_ctx(w, ctx); put_layer(w, *layer); put_type(w, ty); put_level(w, level);
            w.option(body.as_deref(), put_term);
        }
    }
}

fn get_binding(r: &mut Reader<'_>) -> Result<GlobalBinding, ModuleImageDecodeError> {
    r.node(|r| Ok(match r.byte()? {
        tag::BINDING_CTX => GlobalBinding::Ctx,
        tag::BINDING_TY => GlobalBinding::Ty {
            ctx: get_ctx(r)?, layer: get_layer(r)?, level: get_level(r)?,
        },
        tag::BINDING_TM => GlobalBinding::Tm {
            ctx: get_ctx(r)?,
            layer: get_layer(r)?,
            ty: type_rc(r)?,
            level: get_level(r)?,
            body: r.option(|r| Ok(term_rc(r)?))?,
        },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "global binding", tag }),
    }))
}

// Surface nodes are persisted because they are semantic metadata: named and
// implicit application, repr generation and diagnostics consult them after a
// module has been loaded. Spans are byte offsets, not source identities; they
// remain useful when the loader retains the matching source artifact.

fn put_span(w: &mut Writer, span: Span) {
    if w.interface {
        w.usize(0);
        w.usize(0);
    } else {
        w.usize(span.start);
        w.usize(span.end);
    }
}

fn get_span(r: &mut Reader<'_>) -> Result<Span, ModuleImageDecodeError> {
    let (start, end) = (r.usize()?, r.usize()?);
    if r.span_offset == 0 {
        return Ok(Span { start, end });
    }
    let shift = |at: usize| {
        usize::try_from(i64::try_from(at).ok()?.checked_add(r.span_offset)?).ok()
    };
    match (shift(start), shift(end)) {
        (Some(start), Some(end)) => Ok(Span { start, end }),
        _ => Err(ModuleImageDecodeError::InvalidStructure("a relocated span leaves the source")),
    }
}

fn put_fixity(w: &mut Writer, fixity: OpFixity) {
    w.byte(match fixity { OpFixity::Prefix => 0, OpFixity::Infix => 1, OpFixity::Postfix => 2 });
}

fn get_fixity(r: &mut Reader<'_>) -> Result<OpFixity, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(OpFixity::Prefix),
        1 => Ok(OpFixity::Infix),
        2 => Ok(OpFixity::Postfix),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "operator fixity", tag }),
    }
}

fn put_ty(w: &mut Writer, ty: &Ty) {
    w.nodes += 1;
    put_span(w, ty.span);
    match &ty.kind {
        TyKind::Nat => w.byte(0),
        TyKind::Eq(lhs, rhs) => { w.byte(1); put_expr(w, lhs); put_expr(w, rhs); }
        TyKind::Univ { level } => { w.byte(2); w.u64(*level); }
        TyKind::OfExpr(expr) => { w.byte(3); put_expr(w, expr); }
        TyKind::Named { name, args } => { w.byte(4); w.string(name); w.vec(args, put_ty); }
        TyKind::Vec { elem, len } => { w.byte(5); put_ty(w, elem); put_expr(w, len); }
        TyKind::Fin(len) => { w.byte(6); put_expr(w, len); }
        TyKind::Squash(ty) => { w.byte(7); put_ty(w, ty); }
        TyKind::Fn { binder, implicit, dom, cod } => {
            w.byte(8); w.option(binder.as_ref(), |w, s| w.string(s)); w.bool(*implicit);
            put_ty(w, dom); put_ty(w, cod);
        }
        TyKind::Ctx => w.byte(9),
        TyKind::TyCode { ctx } => { w.byte(10); w.string(ctx); }
        TyKind::Code { ctx, ty } => { w.byte(11); w.string(ctx); put_ty(w, ty); }
        TyKind::Splice { name } => { w.byte(12); w.string(name); }
        TyKind::TypeOf(expr) => { w.byte(13); put_expr(w, expr); }
        TyKind::Tuple { fields, dependent } => {
            w.byte(14);
            w.vec(fields, |w, f| {
                w.option(f.name.as_ref(), |w, s| w.string(s));
                put_ty(w, &f.ty);
                put_return_view(w, f.view.as_ref());
                put_span(w, f.span);
            });
            w.bool(*dependent);
        }
    }
}

fn put_return_view(w: &mut Writer, view: Option<&heather_syntax::ReturnView>) {
    w.option(view, |w, rv| match rv {
        heather_syntax::ReturnView::Elided => w.byte(0),
        heather_syntax::ReturnView::Places(ps) => { w.byte(1); w.vec(ps, put_expr); }
        heather_syntax::ReturnView::Components(cs) => {
            w.byte(2);
            w.vec(cs, |w, (name, view)| { w.string(name); put_return_view(w, view.as_ref()); });
        }
    });
}

fn get_return_view(r: &mut Reader<'_>) -> Result<Option<heather_syntax::ReturnView>, ModuleImageDecodeError> {
    r.option(|r| match r.byte()? {
        0 => Ok(heather_syntax::ReturnView::Elided),
        1 => Ok(heather_syntax::ReturnView::Places(r.vec(get_expr)?)),
        2 => Ok(heather_syntax::ReturnView::Components(r.vec(|r| Ok((r.string()?, get_return_view(r)?)))?)),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "return view", tag }),
    })
}

fn get_ty(r: &mut Reader<'_>) -> Result<Ty, ModuleImageDecodeError> {
    r.node(|r| {
        let span = get_span(r)?;
        let kind = match r.byte()? {
            0 => TyKind::Nat,
            1 => TyKind::Eq(Box::new(get_expr(r)?), Box::new(get_expr(r)?)),
            2 => TyKind::Univ { level: r.u64()? },
            3 => TyKind::OfExpr(Box::new(get_expr(r)?)),
            4 => TyKind::Named { name: r.string()?, args: r.vec(get_ty)? },
            5 => TyKind::Vec { elem: Box::new(get_ty(r)?), len: Box::new(get_expr(r)?) },
            6 => TyKind::Fin(Box::new(get_expr(r)?)),
            7 => TyKind::Squash(Box::new(get_ty(r)?)),
            8 => TyKind::Fn {
                binder: r.option(Reader::string)?, implicit: r.bool()?,
                dom: Box::new(get_ty(r)?), cod: Box::new(get_ty(r)?),
            },
            9 => TyKind::Ctx,
            10 => TyKind::TyCode { ctx: r.string()? },
            11 => TyKind::Code { ctx: r.string()?, ty: Box::new(get_ty(r)?) },
            12 => TyKind::Splice { name: r.string()? },
            13 => TyKind::TypeOf(Box::new(get_expr(r)?)),
            14 => TyKind::Tuple {
                fields: r.vec(|r| Ok(heather_syntax::TupleField {
                    name: r.option(Reader::string)?, ty: get_ty(r)?, view: get_return_view(r)?, span: get_span(r)?,
                }))?,
                dependent: r.bool()?,
            },
            tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "surface type", tag }),
        };
        Ok(Ty { kind, span })
    })
}

fn put_pat(w: &mut Writer, pat: &Pat) {
    w.nodes += 1;
    match pat {
        Pat::Var { name, span } => { w.byte(0); w.string(name); put_span(w, *span); }
        Pat::Ctor { name, args, span } => {
            w.byte(1); w.string(name); w.vec(args, put_pat); put_span(w, *span);
        }
        Pat::Named { field, pat, span } => {
            w.byte(2); w.string(field); put_pat(w, pat); put_span(w, *span);
        }
        Pat::Rest { span } => { w.byte(3); put_span(w, *span); }
    }
}

fn get_pat(r: &mut Reader<'_>) -> Result<Pat, ModuleImageDecodeError> {
    r.node(|r| match r.byte()? {
        0 => Ok(Pat::Var { name: r.string()?, span: get_span(r)? }),
        1 => Ok(Pat::Ctor { name: r.string()?, args: r.vec(get_pat)?, span: get_span(r)? }),
        2 => Ok(Pat::Named {
            field: r.string()?, pat: Box::new(get_pat(r)?), span: get_span(r)?,
        }),
        3 => Ok(Pat::Rest { span: get_span(r)? }),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "pattern", tag }),
    })
}

fn put_arm(w: &mut Writer, arm: &Arm) {
    w.string(&arm.ctor); w.bool(arm.default); w.vec(&arm.binders, put_pat);
    put_expr(w, &arm.body); put_span(w, arm.span);
}

fn get_arm(r: &mut Reader<'_>) -> Result<Arm, ModuleImageDecodeError> {
    Ok(Arm {
        ctor: r.string()?, default: r.bool()?, binders: r.vec(get_pat)?,
        body: get_expr(r)?, span: get_span(r)?,
    })
}

fn put_named_arg(w: &mut Writer, arg: &NamedArg) {
    w.string(&arg.name); put_span(w, arg.name_span); put_expr(w, &arg.expr); put_span(w, arg.span);
}

fn get_named_arg(r: &mut Reader<'_>) -> Result<NamedArg, ModuleImageDecodeError> {
    Ok(NamedArg {
        name: r.string()?, name_span: get_span(r)?, expr: get_expr(r)?, span: get_span(r)?,
    })
}

fn put_lam_binder(w: &mut Writer, binder: &LamBinder) {
    w.string(&binder.name); w.option(binder.ty.as_ref(), put_ty); w.bool(binder.implicit);
    put_span(w, binder.span);
}

fn get_lam_binder(r: &mut Reader<'_>) -> Result<LamBinder, ModuleImageDecodeError> {
    Ok(LamBinder {
        name: r.string()?, ty: r.option(get_ty)?, implicit: r.bool()?, span: get_span(r)?,
    })
}

fn put_match_form(w: &mut Writer, form: MatchForm) {
    w.byte(match form { MatchForm::Match => 0, MatchForm::Split => 1, MatchForm::If => 2, MatchForm::IfLet => 3 });
}

fn get_match_form(r: &mut Reader<'_>) -> Result<MatchForm, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(MatchForm::Match), 1 => Ok(MatchForm::Split),
        2 => Ok(MatchForm::If), 3 => Ok(MatchForm::IfLet),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "match form", tag }),
    }
}

fn put_expr(w: &mut Writer, expr: &Expr) {
    w.nodes += 1;
    put_span(w, expr.span);
    match &expr.kind {
        ExprKind::Var(name) => { w.byte(0); w.string(name); }
        ExprKind::OpSymbol { symbol, fixity } => { w.byte(1); w.string(symbol); put_fixity(w, *fixity); }
        ExprKind::Univ { level } => { w.byte(2); w.u64(*level); }
        ExprKind::Num(value) => { w.byte(3); w.numeral(value); }
        ExprKind::SuffixedNum { value, suffix } => { w.byte(27); w.numeral(value); w.string(suffix); }
        ExprKind::ArgSlot(slot) => { w.byte(4); w.option(slot.as_ref(), |w, n| w.u64(*n)); }
        ExprKind::App { head, args, named, explicit, goal_oriented } => {
            w.byte(5); put_expr(w, head); w.vec(args, put_expr); w.vec(named, put_named_arg);
            w.bool(*explicit); w.bool(*goal_oriented);
        }
        ExprKind::TyApp { head, args } => { w.byte(6); put_expr(w, head); w.vec(args, put_ty); }
        ExprKind::Lam { binders, body } => { w.byte(7); w.vec(binders, put_lam_binder); put_expr(w, body); }
        ExprKind::CollectionLit(values) => { w.byte(8); w.vec(values, put_expr); }
        ExprKind::Eq(lhs, rhs) => { w.byte(9); put_expr(w, lhs); put_expr(w, rhs); }
        ExprKind::TyLit(ty) => { w.byte(10); put_ty(w, ty); }
        ExprKind::Ascribe { expr, ty } => { w.byte(28); put_expr(w, expr); put_ty(w, ty); }
        ExprKind::Refl => w.byte(11),
        ExprKind::AutoRefl => w.byte(12),
        ExprKind::Hole(name) => { w.byte(13); w.option(name.as_ref(), |w, s| w.string(s)); }
        ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } => {
            w.byte(14); put_match_form(w, *form); w.bool(*generated); put_expr(w, scrut);
            w.option(eqbind.as_ref(), |w, s| w.string(s));
            w.option(motive.as_deref(), put_expr); w.vec(arms, put_arm);
            w.option(test.as_ref(), |w, s| w.string(s));
        }
        ExprKind::MatchCode { scrut, motive, arms } => {
            w.byte(15); put_expr(w, scrut); put_ty(w, motive); w.vec(arms, put_arm);
        }
        ExprKind::Dot { recv, name, tyargs, args, named } => {
            w.byte(16); put_expr(w, recv); w.string(name);
            w.vec(tyargs, put_ty);
            w.option(args.as_ref(), |w, args| w.vec(args, put_expr)); w.vec(named, put_named_arg);
        }
        ExprKind::Index { recv, idx } => { w.byte(17); put_expr(w, recv); put_expr(w, idx); }
        ExprKind::Slice { recv, lo, hi } => {
            w.byte(31); put_expr(w, recv); w.option(lo.as_deref(), put_expr); w.option(hi.as_deref(), put_expr);
        }
        ExprKind::RecordLit { name, tyargs, fields } => {
            w.byte(18); w.string(name); w.vec(tyargs, put_ty);
            w.vec(fields, |w, field| {
                w.string(&field.name); put_expr(w, &field.expr); put_span(w, field.span);
            });
        }
        ExprKind::Block(block) => { w.byte(19); put_block(w, block); }
        ExprKind::Quote(expr) => { w.byte(20); put_expr(w, expr); }
        ExprKind::Splice(expr) => { w.byte(21); put_expr(w, expr); }
        ExprKind::J { proof, motive, case } => {
            w.byte(22); put_expr(w, proof); put_expr(w, motive); put_expr(w, case);
        }
        ExprKind::Char(c) => { w.byte(23); w.u64(u64::from(u32::from(*c))); }
        ExprKind::Str(text) => { w.byte(24); w.string(text); }
        // Its own tag, after the last, so every image written before byte
        // strings existed still reads.
        ExprKind::ByteStr(bytes) => { w.byte(29); w.vec(bytes, |w, b| w.byte(*b)); }
        ExprKind::ByteChar(byte) => { w.byte(30); w.byte(*byte); }
        ExprKind::RecordUpdate { base, fields } => {
            w.byte(25); put_expr(w, base);
            w.vec(fields, |w, field| {
                w.string(&field.name); put_expr(w, &field.expr); put_span(w, field.span);
            });
        }
        ExprKind::Scaled(lit) => {
            w.byte(26); w.numeral(&lit.mant); w.u64(lit.exp as u64); w.bool(lit.hex);
        }
    }
}

fn get_expr(r: &mut Reader<'_>) -> Result<Expr, ModuleImageDecodeError> {
    r.node(|r| {
        let span = get_span(r)?;
        let kind = match r.byte()? {
            0 => ExprKind::Var(r.string()?),
            1 => ExprKind::OpSymbol { symbol: r.string()?, fixity: get_fixity(r)? },
            2 => ExprKind::Univ { level: r.u64()? },
            3 => ExprKind::Num(r.numeral()?),
            4 => ExprKind::ArgSlot(r.option(Reader::u64)?),
            5 => ExprKind::App {
                head: Box::new(get_expr(r)?), args: r.vec(get_expr)?, named: r.vec(get_named_arg)?,
                explicit: r.bool()?, goal_oriented: r.bool()?,
            },
            6 => ExprKind::TyApp { head: Box::new(get_expr(r)?), args: r.vec(get_ty)? },
            7 => ExprKind::Lam { binders: r.vec(get_lam_binder)?, body: Box::new(get_expr(r)?) },
            8 => ExprKind::CollectionLit(r.vec(get_expr)?),
            9 => ExprKind::Eq(Box::new(get_expr(r)?), Box::new(get_expr(r)?)),
            10 => ExprKind::TyLit(Box::new(get_ty(r)?)),
            11 => ExprKind::Refl,
            12 => ExprKind::AutoRefl,
            13 => ExprKind::Hole(r.option(Reader::string)?),
            14 => ExprKind::Match {
                form: get_match_form(r)?, generated: r.bool()?, scrut: Box::new(get_expr(r)?),
                eqbind: r.option(Reader::string)?, motive: r.option(|r| Ok(Box::new(get_expr(r)?)))?,
                arms: r.vec(get_arm)?, test: r.option(Reader::string)?
            },
            15 => ExprKind::MatchCode {
                scrut: Box::new(get_expr(r)?), motive: Box::new(get_ty(r)?), arms: r.vec(get_arm)?,
            },
            16 => ExprKind::Dot {
                recv: Box::new(get_expr(r)?), name: r.string()?,
                tyargs: r.vec(get_ty)?,
                args: r.option(|r| r.vec(get_expr))?, named: r.vec(get_named_arg)?,
            },
            17 => ExprKind::Index { recv: Box::new(get_expr(r)?), idx: Box::new(get_expr(r)?) },
            31 => ExprKind::Slice {
                recv: Box::new(get_expr(r)?),
                lo: r.option(|r| Ok(Box::new(get_expr(r)?)))?,
                hi: r.option(|r| Ok(Box::new(get_expr(r)?)))?,
            },
            18 => ExprKind::RecordLit {
                name: r.string()?, tyargs: r.vec(get_ty)?, fields: r.vec(|r| Ok(RecordLitField {
                    name: r.string()?, expr: get_expr(r)?, span: get_span(r)?,
                }))?,
            },
            19 => ExprKind::Block(Box::new(get_block(r)?)),
            20 => ExprKind::Quote(Box::new(get_expr(r)?)),
            21 => ExprKind::Splice(Box::new(get_expr(r)?)),
            22 => ExprKind::J {
                proof: Box::new(get_expr(r)?), motive: Box::new(get_expr(r)?), case: Box::new(get_expr(r)?),
            },
            // A character payload is a scalar value by construction: the
            // lexer refuses anything else, so a code that is not one means a
            // corrupt image rather than a widened surface.
            23 => ExprKind::Char(
                u32::try_from(r.u64()?)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or(ModuleImageDecodeError::InvalidTag { sort: "character literal", tag: 23 })?,
            ),
            24 => ExprKind::Str(r.string()?),
            29 => ExprKind::ByteStr(r.vec(Reader::byte)?),
            30 => ExprKind::ByteChar(r.byte()?),
            25 => ExprKind::RecordUpdate {
                base: Box::new(get_expr(r)?), fields: r.vec(|r| Ok(RecordLitField {
                    name: r.string()?, expr: get_expr(r)?, span: get_span(r)?,
                }))?,
            },
            27 => ExprKind::SuffixedNum { value: r.numeral()?, suffix: r.string()? },
            28 => ExprKind::Ascribe { expr: Box::new(get_expr(r)?), ty: Box::new(get_ty(r)?) },
            26 => ExprKind::Scaled(heather_syntax::ScaledLit { mant: r.numeral()?, exp: r.u64()? as i64, hex: r.bool()? }),
            tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "expression", tag }),
        };
        Ok(Expr { kind, span })
    })
}

fn put_stmt(w: &mut Writer, stmt: &Stmt) {
    match stmt {
        // A `have` is its own tag (docs/language/have-design.md §5) rather than a
        // flag byte, so an image written before `have` existed still reads.
        Stmt::Let { name, ty, expr, span, opaque } => {
            w.byte(if *opaque { 3 } else { 0 }); w.string(name); w.option(ty.as_ref(), put_ty); put_expr(w, expr); put_span(w, *span);
        }
        Stmt::LetRecord { fields, expr, span } => {
            w.byte(1); w.vec(fields, |w, field| {
                w.string(&field.name); put_pat(w, &field.pat); put_span(w, field.span);
            }); put_expr(w, expr); put_span(w, *span);
        }
        Stmt::LetCode { name, expr, span } => {
            w.byte(2); w.string(name); put_expr(w, expr); put_span(w, *span);
        }
    }
}

fn get_stmt(r: &mut Reader<'_>) -> Result<Stmt, ModuleImageDecodeError> {
    match r.byte()? {
        tag @ (0 | 3) => Ok(Stmt::Let {
            name: r.string()?, ty: r.option(get_ty)?, expr: get_expr(r)?, span: get_span(r)?,
            opaque: tag == 3,
        }),
        1 => Ok(Stmt::LetRecord {
            fields: r.vec(|r| Ok(RecordPatField {
                name: r.string()?, pat: get_pat(r)?, span: get_span(r)?,
            }))?, expr: get_expr(r)?, span: get_span(r)?,
        }),
        2 => Ok(Stmt::LetCode { name: r.string()?, expr: get_expr(r)?, span: get_span(r)? }),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "statement", tag }),
    }
}

fn put_on(w: &mut Writer, on: &OnStmt) {
    match &on.target {
        OnTarget::Name(name) => { w.byte(0); w.string(name); }
        OnTarget::Stmt(ty) => { w.byte(1); put_ty(w, ty); }
        OnTarget::Ctor { ctor, binders, default } => {
            w.byte(2); w.string(ctor); w.vec(binders, put_pat); w.bool(*default);
        }
    }
    put_expr(w, &on.expr); put_span(w, on.span);
}

fn get_on(r: &mut Reader<'_>) -> Result<OnStmt, ModuleImageDecodeError> {
    let target = match r.byte()? {
        0 => OnTarget::Name(r.string()?),
        1 => OnTarget::Stmt(get_ty(r)?),
        2 => OnTarget::Ctor { ctor: r.string()?, binders: r.vec(get_pat)?, default: r.bool()? },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "on target", tag }),
    };
    Ok(OnStmt { target, expr: get_expr(r)?, span: get_span(r)? })
}

fn put_block(w: &mut Writer, block: &Block) {
    w.vec(&block.stmts, put_stmt); put_expr(w, &block.result); w.vec(&block.ons, put_on);
    put_span(w, block.span);
}

fn get_block(r: &mut Reader<'_>) -> Result<Block, ModuleImageDecodeError> {
    Ok(Block {
        stmts: r.vec(get_stmt)?, result: Box::new(get_expr(r)?), ons: r.vec(get_on)?,
        span: get_span(r)?,
    })
}

fn put_param(w: &mut Writer, param: &Param) {
    w.string(&param.name); put_ty(w, &param.ty); w.bool(param.implicit); w.bool(param.is_self);
    w.option(param.solver.as_ref(), |w, solver| match solver { Solver::Infer => w.byte(0) });
    w.option(param.default.as_deref(), put_expr);
    w.byte(match param.origin {
        ParamOrigin::Written => 0, ParamOrigin::InlineConstraint => 1, ParamOrigin::Assuming => 2,
    });
    w.option(param.symbol.as_ref(), |w, s| w.string(s)); put_mode(w, param.mode); put_span(w, param.span);
}

fn put_mode(w: &mut Writer, mode: ParamMode) {
    w.byte(match mode { ParamMode::Read => 0, ParamMode::Move => 1, ParamMode::Write => 2 });
}

fn get_mode(r: &mut Reader<'_>) -> Result<ParamMode, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(ParamMode::Read), 1 => Ok(ParamMode::Move), 2 => Ok(ParamMode::Write),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "parameter mode", tag }),
    }
}

fn get_param(r: &mut Reader<'_>) -> Result<Param, ModuleImageDecodeError> {
    let name = r.string()?;
    let ty = get_ty(r)?;
    let implicit = r.bool()?;
    let is_self = r.bool()?;
    let solver = r.option(|r| match r.byte()? {
        0 => Ok(Solver::Infer),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "solver", tag }),
    })?;
    let default = r.option(|r| Ok(Box::new(get_expr(r)?)))?;
    let origin = match r.byte()? {
        0 => ParamOrigin::Written, 1 => ParamOrigin::InlineConstraint, 2 => ParamOrigin::Assuming,
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "parameter origin", tag }),
    };
    Ok(Param {
        name, ty, implicit, is_self, solver, default, origin,
        symbol: r.option(Reader::string)?, mode: get_mode(r)?, span: get_span(r)?,
    })
}

fn put_visibility(w: &mut Writer, vis: heather_syntax::Visibility) {
    w.byte(match vis {
        heather_syntax::Visibility::Public => 0,
        heather_syntax::Visibility::Package => 1,
        heather_syntax::Visibility::Private => 2,
    });
}

fn get_visibility(r: &mut Reader<'_>) -> Result<heather_syntax::Visibility, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(heather_syntax::Visibility::Public),
        1 => Ok(heather_syntax::Visibility::Package),
        2 => Ok(heather_syntax::Visibility::Private),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "visibility", tag }),
    }
}

fn put_decl(w: &mut Writer, decl: &Decl) {
    put_visibility(w, decl.visibility);
    // A `def` is a `Fn` with the value flag, tagged 3: an image written
    // before `def` existed never holds the tag, so it still decodes.
    w.byte(match decl.kind {
        DeclKind::Fn if decl.value => 3,
        DeclKind::Fn => 0,
        DeclKind::Theorem => 1,
        DeclKind::Axiom => 2,
    });
    w.bool(decl.is_meta);
    w.bool(decl.is_evidence);
    w.bool(decl.is_csimp);
    w.bool(decl.is_interface);
    w.bool(decl.is_spec);
    w.option(decl.elaborates.as_ref(), |w, slot| {
        w.string(&slot.family); w.string(&slot.name); put_span(w, slot.span);
    });
    w.string(&decl.name);
    w.vec(&decl.tyvars, |w, var| { w.string(&var.name); w.u64(var.level); put_span(w, var.span); });
    w.vec(&decl.params, put_param); put_ty(w, &decl.result);
    put_return_view(w, decl.return_view.as_ref());
    w.option(decl.decreases.as_ref(), put_expr);
    w.option(decl.depth.as_ref(), put_expr);
    w.vec(&decl.unfolding, |w, name| w.string(name));
    let hide_body = w.private_headers && decl.visibility == heather_syntax::Visibility::Private
        && decl.kind == DeclKind::Fn && !decl.is_meta && !decl.is_interface && !decl.is_spec
        && !decl.is_csimp && !decl.is_evidence && decl.elaborates.is_none();
    if hide_body || (w.interface && matches!(decl.kind, DeclKind::Theorem | DeclKind::Axiom)) {
        // The checked kernel binding retains the statement and opacity bit.
        // The proof block is neither delta-visible nor re-lowered downstream.
        w.byte(0xff);
    } else {
        put_block(w, &decl.body);
    }
    put_span(w, decl.span);
}

fn get_decl(r: &mut Reader<'_>) -> Result<Decl, ModuleImageDecodeError> {
    let visibility = get_visibility(r)?;
    let (kind, value) = match r.byte()? {
        0 => (DeclKind::Fn, false), 1 => (DeclKind::Theorem, false), 2 => (DeclKind::Axiom, false),
        3 => (DeclKind::Fn, true),
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "declaration kind", tag }),
    };
    let is_meta = r.bool()?;
    let is_evidence = r.bool()?;
    let is_csimp = r.bool()?;
    let is_interface = r.bool()?;
    let is_spec = r.bool()?;
    let elaborates = r.option(|r| Ok(SlotPath {
        family: r.string()?, name: r.string()?, span: get_span(r)?,
    }))?;
    let name = r.string()?;
    let tyvars = r.vec(|r| Ok(TyParam {
        name: r.string()?, level: r.u64()?, span: get_span(r)?,
    }))?;
    let params = r.vec(get_param)?;
    let result = get_ty(r)?;
    let return_view = get_return_view(r)?;
    let decreases = r.option(get_expr)?;
    let depth = r.option(get_expr)?;
    let unfolding = r.vec(Reader::string)?;
    // Theorem/axiom proof bodies are stripped to synthetic `0..0` spans
    // (`declarations.rs`); keep them unshifted under slice relocation so
    // replayed images stay byte-identical and negative offsets never underflow.
    let body = if matches!(kind, DeclKind::Theorem | DeclKind::Axiom) && r.span_offset != 0 {
        let saved = std::mem::replace(&mut r.span_offset, 0);
        let res = get_block(r);
        r.span_offset = saved;
        res?
    } else {
        get_block(r)?
    };
    let span = get_span(r)?;
    Ok(Decl {
        visibility, kind, value, is_meta, is_evidence, is_csimp, is_interface, is_spec, partial: None, elaborates, name, tyvars,
        params, result, return_view, decreases, depth, unfolding, body, span,
    })
}

fn put_scope(w: &mut Writer, scope: &Scope) {
    w.string(&scope.module);
    w.bool(scope.pkg_private);
    w.vec(&scope.imports, |w, import| {
        w.string(&import.module);
        w.option(import.alias.as_ref(), |w, alias| w.string(alias));
        w.vec(&import.listed, |w, name| w.string(name));
        w.vec(&import.exported, |w, name| w.string(name));
        w.bool(import.hide_instances);
        w.vec(&import.hide_instance_classes, |w, c| w.string(c));
        w.bool(import.hide_designations);
        w.bool(import.hide_evidence);
    });
    // Apart from `imports`: a client never reads them
    // (issues/tactic-only-imports.md).
    w.vec(&scope.tactics, |w, m| w.string(m));
}

fn get_scope(r: &mut Reader<'_>) -> Result<Scope, ModuleImageDecodeError> {
    Ok(Scope {
        module: r.string()?,
        pkg_private: r.bool()?,
        imports: r.vec(|r| Ok(ImportSpec {
            module: r.string()?,
            alias: r.option(Reader::string)?,
            listed: r.vec(Reader::string)?,
            exported: r.vec(Reader::string)?,
            hide_instances: r.bool()?,
            hide_instance_classes: r.vec(Reader::string)?,
            hide_designations: r.bool()?,
            hide_evidence: r.bool()?,
        }))?,
        // A module's written paths are its own (§3.8): not stored.
        paths: Vec::new(),
        tactics: r.vec(Reader::string)?,
    })
}

fn put_name_kind(w: &mut Writer, kind: NameKind) {
    w.byte(match kind { NameKind::Global => 0, NameKind::Inductive => 1, NameKind::Ctor => 2, NameKind::Meta => 3 });
}

fn get_name_kind(r: &mut Reader<'_>) -> Result<NameKind, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(NameKind::Global), 1 => Ok(NameKind::Inductive),
        2 => Ok(NameKind::Ctor), 3 => Ok(NameKind::Meta),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "name kind", tag }),
    }
}

fn put_skel(w: &mut Writer, skel: &Skel) {
    w.nodes += 1;
    w.vec(&skel.params, |w, binder| {
        w.option(binder.name.as_ref(), |w, name| w.string(name));
        w.bool(binder.implicit); w.bool(binder.is_type);
        w.option(binder.dom.as_deref(), put_skel);
    });
}

fn get_skel(r: &mut Reader<'_>) -> Result<Skel, ModuleImageDecodeError> {
    r.node(|r| Ok(Skel { params: r.vec(|r| Ok(SkelBinder {
        name: r.option(Reader::string)?, implicit: r.bool()?, is_type: r.bool()?,
        dom: r.option(|r| Ok(Rc::new(get_skel(r)?)))?,
    }))? }))
}

fn put_param_meta(w: &mut Writer, param: &ParamMeta) {
    w.string(&param.name); w.bool(param.implicit); w.bool(param.is_type); w.bool(param.is_self);
    put_mode(w, param.mode);
    w.option(param.skel.as_deref(), put_skel); w.option(param.solver.as_deref(), put_ty);
    w.option(param.default.as_deref(), |w, default| {
        put_expr(w, &default.expr); put_scope(w, &default.scope);
        w.string(&default.owner); w.usize(default.index);
    });
}

fn get_param_meta(r: &mut Reader<'_>) -> Result<ParamMeta, ModuleImageDecodeError> {
    Ok(ParamMeta {
        name: r.string()?, implicit: r.bool()?, is_type: r.bool()?, is_self: r.bool()?,
        mode: get_mode(r)?,
        skel: r.option(|r| Ok(Rc::new(get_skel(r)?)))?,
        solver: r.option(|r| Ok(Rc::new(get_ty(r)?)))?,
        default: r.option(|r| Ok(Rc::new(ParamDefault {
            expr: get_expr(r)?, scope: Rc::new(get_scope(r)?),
            owner: r.string()?, index: r.usize()?,
        })))?,
    })
}

/// A surface [`Decl`] loaded lazily from a module image, or already decoded
/// for a freshly elaborated declaration.
///
/// Module images embed every declaration's surface AST for the rare callers
/// (`simp_only`, `datarepr`, `reprgen`, `measure_context`, `host`) that read a
/// specific declaration's source AST. Keeping image-loaded declarations as
/// their validated raw bytes until [`Self::get`] is actually called avoids
/// allocating and retaining tens of millions of unused `Expr`/`Stmt`/`Pat`/`Ty`
/// nodes across the library closure, and lets both full and interface encoding
/// stream directly from the encoded bytes without decoding.
pub(crate) struct LazyDecl {
    name: String,
    is_value_def: bool,
    is_theorem: bool,
    decoded: OnceLock<Decl>,
    encoded: Option<EncodedDecl>,
}

struct EncodedDecl {
    bytes: Box<[u8]>,
    nodes: u64,
    limits: ModuleImageLimits,
}

impl LazyDecl {
    pub(crate) fn from_decl(decl: Decl) -> Self {
        let name = decl.name.clone();
        let is_value_def = decl.value && decl.params.iter().all(|p| p.implicit);
        let is_theorem = decl.kind == DeclKind::Theorem;
        let decoded = OnceLock::new();
        let _ = decoded.set(decl);
        Self { name, is_value_def, is_theorem, decoded, encoded: None }
    }

    #[inline]
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    #[inline]
    pub(crate) fn is_value_def(&self) -> bool {
        self.is_value_def
    }

    #[inline]
    pub(crate) fn is_theorem(&self) -> bool {
        self.is_theorem
    }

    pub(crate) fn get(&self) -> &Decl {
        self.decoded.get_or_init(|| {
            let enc = self.encoded.as_ref().expect("LazyDecl has either decoded or encoded");
            decode_decl_bytes(enc)
        })
    }
}

fn decode_decl_bytes(enc: &EncodedDecl) -> Decl {
    let run = |bytes: &[u8], limits: ModuleImageLimits| -> Result<Decl, ModuleImageDecodeError> {
        let mut r = Reader::new(bytes, limits)?;
        let decl = get_decl(&mut r)?;
        r.finish()?;
        Ok(decl)
    };
    if enc.nodes > 512 {
        decode_on_own_stack(&enc.limits, || run(&enc.bytes, enc.limits))
            .expect("validated encoded Decl decodes")
    } else {
        run(&enc.bytes, enc.limits).expect("validated encoded Decl decodes")
    }
}

/// Zero-allocation walker over an encoded [`Decl`].
///
/// With `out: None` it validates every tag, UTF-8 string, char scalar, sequence
/// count, and node/depth budget identically to [`get_decl`] while extracting
/// only declaration metadata. With a writer it streams either the interface
/// projection (zero spans and replace proof blocks with `0xff`) or a shifted
/// copy of a validated declaration without allocating AST nodes.
struct DeclWalker<'a, 'b> {
    r: &'a mut Reader<'b>,
    out: Option<&'a mut Writer>,
    copied_to: usize,
}

impl<'a, 'b> DeclWalker<'a, 'b> {
    fn flush(&mut self) {
        if let Some(w) = self.out.as_deref_mut()
            && self.copied_to < self.r.at
        {
            w.bytes.extend_from_slice(&self.r.bytes[self.copied_to..self.r.at]);
            self.copied_to = self.r.at;
        }
    }

    fn span(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.flush();
        let span = get_span(self.r)?;
        if let Some(w) = self.out.as_deref_mut() {
            put_span(w, span);
            self.copied_to = self.r.at;
        }
        Ok(())
    }

    fn opt(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<(), ModuleImageDecodeError>,
    ) -> Result<(), ModuleImageDecodeError> {
        if self.r.bool()? {
            f(self)?;
        }
        Ok(())
    }

    fn vec(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<(), ModuleImageDecodeError>,
    ) -> Result<(), ModuleImageDecodeError> {
        let len = self.r.len()?;
        if len > self.r.bytes.len().saturating_sub(self.r.at) {
            return Err(ModuleImageDecodeError::Truncated);
        }
        for _ in 0..len {
            f(self)?;
        }
        Ok(())
    }

    fn node(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<(), ModuleImageDecodeError>,
    ) -> Result<(), ModuleImageDecodeError> {
        self.r.nodes_left = self
            .r
            .nodes_left
            .checked_sub(1)
            .ok_or(ModuleImageDecodeError::NodeBudget)?;
        if self.r.depth >= self.r.limits.max_depth {
            return Err(ModuleImageDecodeError::DepthBudget);
        }
        self.r.depth += 1;
        let res = f(self);
        self.r.depth -= 1;
        res
    }

    fn return_view(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.opt(|w| match w.r.byte()? {
            0 => Ok(()),
            1 => w.vec(Self::expr),
            2 => w.vec(|w| {
                w.r.skip_string()?;
                w.return_view()
            }),
            tag => Err(ModuleImageDecodeError::InvalidTag { sort: "return view", tag }),
        })
    }

    fn ty(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.node(|w| {
            w.span()?;
            match w.r.byte()? {
                0 | 9 => Ok(()),
                1 => { w.expr()?; w.expr() }
                2 => { w.r.u64()?; Ok(()) }
                3 | 6 | 13 => w.expr(),
                4 => { w.r.skip_string()?; w.vec(Self::ty) }
                5 => { w.ty()?; w.expr() }
                7 => w.ty(),
                8 => {
                    w.opt(|w| w.r.skip_string())?;
                    w.r.bool()?;
                    w.ty()?;
                    w.ty()
                }
                10 | 12 => w.r.skip_string(),
                11 => { w.r.skip_string()?; w.ty() }
                14 => {
                    w.vec(|w| {
                        w.opt(|w| w.r.skip_string())?;
                        w.ty()?;
                        w.return_view()?;
                        w.span()
                    })?;
                    w.r.bool()?;
                    Ok(())
                }
                tag => Err(ModuleImageDecodeError::InvalidTag { sort: "surface type", tag }),
            }
        })
    }

    fn pat(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.node(|w| match w.r.byte()? {
            0 => { w.r.skip_string()?; w.span() }
            1 => { w.r.skip_string()?; w.vec(Self::pat)?; w.span() }
            2 => { w.r.skip_string()?; w.pat()?; w.span() }
            3 => w.span(),
            tag => Err(ModuleImageDecodeError::InvalidTag { sort: "pattern", tag }),
        })
    }

    fn arm(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.r.skip_string()?;
        self.r.bool()?;
        self.vec(Self::pat)?;
        self.expr()?;
        self.span()
    }

    fn named_arg(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.r.skip_string()?;
        self.span()?;
        self.expr()?;
        self.span()
    }

    fn lam_binder(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.r.skip_string()?;
        self.opt(Self::ty)?;
        self.r.bool()?;
        self.span()
    }

    fn expr(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.node(|w| {
            w.span()?;
            match w.r.byte()? {
                0 | 24 => w.r.skip_string(),
                1 => { w.r.skip_string()?; get_fixity(w.r)?; Ok(()) }
                2 => { w.r.u64()?; Ok(()) }
                3 => w.r.skip_numeral(),
                4 => w.opt(|w| { w.r.u64()?; Ok(()) }),
                5 => {
                    w.expr()?;
                    w.vec(Self::expr)?;
                    w.vec(Self::named_arg)?;
                    w.r.bool()?;
                    w.r.bool()?;
                    Ok(())
                }
                6 => { w.expr()?; w.vec(Self::ty) }
                7 => { w.vec(Self::lam_binder)?; w.expr() }
                8 => w.vec(Self::expr),
                9 | 17 => { w.expr()?; w.expr() }
                10 => w.ty(),
                11 | 12 => Ok(()),
                13 => w.opt(|w| w.r.skip_string()),
                14 => {
                    get_match_form(w.r)?;
                    w.r.bool()?;
                    w.expr()?;
                    w.opt(|w| w.r.skip_string())?;
                    w.opt(Self::expr)?;
                    w.vec(Self::arm)?;
                    w.opt(|w| w.r.skip_string())
                }
                15 => { w.expr()?; w.ty()?; w.vec(Self::arm) }
                16 => {
                    w.expr()?;
                    w.r.skip_string()?;
                    w.vec(Self::ty)?;
                    w.opt(|w| w.vec(Self::expr))?;
                    w.vec(Self::named_arg)
                }
                18 => {
                    w.r.skip_string()?;
                    w.vec(Self::ty)?;
                    w.vec(|w| {
                        w.r.skip_string()?;
                        w.expr()?;
                        w.span()
                    })
                }
                19 => w.block(),
                20 | 21 => w.expr(),
                22 => { w.expr()?; w.expr()?; w.expr() }
                23 => {
                    u32::try_from(w.r.u64()?)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or(ModuleImageDecodeError::InvalidTag { sort: "character literal", tag: 23 })?;
                    Ok(())
                }
                25 => {
                    w.expr()?;
                    w.vec(|w| {
                        w.r.skip_string()?;
                        w.expr()?;
                        w.span()
                    })
                }
                26 => { w.r.skip_numeral()?; w.r.u64()?; w.r.bool()?; Ok(()) }
                27 => { w.r.skip_numeral()?; w.r.skip_string() }
                28 => { w.expr()?; w.ty() }
                29 => w.r.skip_vec(|r| { r.byte()?; Ok(()) }),
                30 => { w.r.byte()?; Ok(()) }
                31 => { w.expr()?; w.opt(Self::expr)?; w.opt(Self::expr) }
                tag => Err(ModuleImageDecodeError::InvalidTag { sort: "expression", tag }),
            }
        })
    }

    fn stmt(&mut self) -> Result<(), ModuleImageDecodeError> {
        match self.r.byte()? {
            0 | 3 => {
                self.r.skip_string()?;
                self.opt(Self::ty)?;
                self.expr()?;
                self.span()
            }
            1 => {
                self.vec(|w| {
                    w.r.skip_string()?;
                    w.pat()?;
                    w.span()
                })?;
                self.expr()?;
                self.span()
            }
            2 => {
                self.r.skip_string()?;
                self.expr()?;
                self.span()
            }
            tag => Err(ModuleImageDecodeError::InvalidTag { sort: "statement", tag }),
        }
    }

    fn on(&mut self) -> Result<(), ModuleImageDecodeError> {
        match self.r.byte()? {
            0 => self.r.skip_string()?,
            1 => self.ty()?,
            2 => {
                self.r.skip_string()?;
                self.vec(Self::pat)?;
                self.r.bool()?;
            }
            tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "on target", tag }),
        }
        self.expr()?;
        self.span()
    }

    fn block(&mut self) -> Result<(), ModuleImageDecodeError> {
        self.vec(Self::stmt)?;
        self.expr()?;
        self.vec(Self::on)?;
        self.span()
    }

    fn param(&mut self) -> Result<bool, ModuleImageDecodeError> {
        self.r.skip_string()?;
        self.ty()?;
        let implicit = self.r.bool()?;
        self.r.bool()?;
        self.opt(|w| match w.r.byte()? {
            0 => Ok(()),
            tag => Err(ModuleImageDecodeError::InvalidTag { sort: "solver", tag }),
        })?;
        self.opt(Self::expr)?;
        match self.r.byte()? {
            0 | 1 | 2 => {}
            tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "parameter origin", tag }),
        }
        self.opt(|w| w.r.skip_string())?;
        get_mode(self.r)?;
        self.span()?;
        Ok(implicit)
    }

    fn decl(&mut self) -> Result<(String, bool, bool, Option<(usize, usize, u64)>), ModuleImageDecodeError> {
        let visibility = get_visibility(self.r)?;
        let kind_tag = self.r.byte()?;
        let (is_theorem_or_axiom, is_theorem, value) = match kind_tag {
            0 => (false, false, false),
            1 => (true, true, false),
            2 => (true, false, false),
            3 => (false, false, true),
            tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "declaration kind", tag }),
        };
        // Same private-header projection as put_decl, without forcing
        // a validated lazy surface (potentially a deeply nested body).
        let mut ordinary = !is_theorem_or_axiom;
        for _ in 0..5 { // meta, evidence, csimp, interface, spec
            ordinary &= !self.r.bool()?;
        }
        self.opt(|w| {
            ordinary = false;
            w.r.skip_string()?;
            w.r.skip_string()?;
            w.span()
        })?;
        let name = if self.out.is_none() {
            self.r.string()?
        } else {
            self.r.skip_string()?;
            String::new()
        };
        self.vec(|w| {
            w.r.skip_string()?;
            w.r.u64()?;
            w.span()
        })?;
        let mut all_implicit = true;
        self.vec(|w| {
            let imp = w.param()?;
            all_implicit &= imp;
            Ok(())
        })?;
        self.ty()?;
        self.return_view()?;
        self.opt(Self::expr)?;
        self.opt(Self::expr)?;
        self.r.skip_vec(Reader::skip_string)?;
        let mut strip_body = None;
        let hide_body = ordinary && visibility == heather_syntax::Visibility::Private
            && self.out.as_ref().is_some_and(|w| w.private_headers);
        if (is_theorem_or_axiom || hide_body) && self.out.is_some() {
            self.flush();
            // As in get_decl, stripped proof bodies have synthetic zero spans.
            let offset = std::mem::take(&mut self.r.span_offset);
            let mut skip = DeclWalker { r: self.r, out: None, copied_to: 0 };
            let result = skip.block();
            self.r.span_offset = offset;
            result?;
            if let Some(w) = self.out.as_deref_mut() {
                if w.interface {
                    w.byte(0xff);
                } else {
                    w.bytes.extend_from_slice(&self.r.bytes[self.copied_to..self.r.at]);
                }
            }
            self.copied_to = self.r.at;
        } else if is_theorem_or_axiom {
            let body_start = self.r.at;
            let body_budget = self.r.nodes_left;
            self.block()?;
            let body_end = self.r.at;
            let body_nodes = body_budget - self.r.nodes_left;
            let (empty, _) = empty_proof_block_bytes();
            if &self.r.bytes[body_start..body_end] != empty {
                strip_body = Some((body_start, body_end, body_nodes));
            }
        } else {
            self.block()?;
        }
        self.span()?;
        self.flush();
        Ok((name, value && all_implicit, is_theorem, strip_body))
    }
}

fn empty_proof_block_bytes() -> (&'static [u8], u64) {
    static BYTES: OnceLock<(Vec<u8>, u64)> = OnceLock::new();
    let (bytes, nodes) = BYTES.get_or_init(|| {
        let mut w = Writer::default();
        put_block(
            &mut w,
            &Block {
                stmts: Vec::new(),
                result: Box::new(Expr { kind: ExprKind::Hole(None), span: Span { start: 0, end: 0 } }),
                ons: Vec::new(),
                span: Span { start: 0, end: 0 },
            },
        );
        (w.bytes, w.nodes)
    });
    (bytes.as_slice(), *nodes)
}

fn put_lazy_decl(w: &mut Writer, decl: &LazyDecl) {
    if let Some(enc) = &decl.encoded {
        if !w.interface {
            w.bytes.extend_from_slice(&enc.bytes);
            w.nodes += enc.nodes;
            return;
        }
        let mut r = Reader::new(&enc.bytes, enc.limits).expect("validated encoded Decl");
        let mut walker = DeclWalker { r: &mut r, out: Some(w), copied_to: 0 };
        walker.decl().expect("validated encoded Decl streams interface");
        return;
    }
    put_decl(w, decl.get());
}

fn get_lazy_decl(r: &mut Reader<'_>) -> Result<LazyDecl, ModuleImageDecodeError> {
    if r.span_offset != 0 {
        return Ok(LazyDecl::from_decl(get_decl(r)?));
    }
    let (start, budget) = (r.at, r.nodes_left);
    let mut walker = DeclWalker { r, out: None, copied_to: 0 };
    let (name, is_value_def, is_theorem, strip_body) = walker.decl()?;
    let end = walker.r.at;
    let total_nodes = budget - walker.r.nodes_left;
    let limits = walker.r.limits;
    let (bytes, nodes): (Box<[u8]>, u64) = match strip_body {
        Some((body_start, body_end, body_nodes)) => {
            let (empty, empty_nodes) = empty_proof_block_bytes();
            let mut out = Vec::with_capacity((body_start - start) + empty.len() + (end - body_end));
            out.extend_from_slice(&walker.r.bytes[start..body_start]);
            out.extend_from_slice(empty);
            out.extend_from_slice(&walker.r.bytes[body_end..end]);
            (out.into_boxed_slice(), total_nodes - body_nodes + empty_nodes)
        }
        None => (walker.r.bytes[start..end].into(), total_nodes),
    };
    Ok(LazyDecl {
        name,
        is_value_def,
        is_theorem,
        decoded: OnceLock::new(),
        encoded: Some(EncodedDecl { bytes, nodes, limits }),
    })
}

fn put_registration(w: &mut Writer, registration: &GlobalRegistration) {
    w.string(&registration.name); w.string(&registration.key);
    w.vec(&registration.params, put_param_meta);
    w.option(registration.member_base.as_ref(), |w, name| w.string(name));
    put_lazy_decl(w, &registration.surface);
    put_visibility(w, registration.vis);
}

fn get_registration(r: &mut Reader<'_>) -> Result<GlobalRegistration, ModuleImageDecodeError> {
    Ok(GlobalRegistration {
        name: r.string()?, key: r.string()?, params: Rc::new(r.vec(get_param_meta)?),
        member_base: r.option(Reader::string)?, surface: Rc::new(get_lazy_decl(r)?),
        vis: get_visibility(r)?,
    })
}

fn put_gen_def(w: &mut Writer, key: GenDef) {
    match key {
        // 0–2 and 4 were route 2b's `μ`, index devices and skeleton code.
        GenDef::IdxCode(tag) => { w.byte(3); w.u32(tag); }
        GenDef::TyCode(tag) => { w.byte(5); w.u32(tag); }
        GenDef::ShapeCode(tag) => { w.byte(6); w.u32(tag); }
        GenDef::ArityFn(tag) => { w.byte(7); w.u32(tag); }
        GenDef::Fam(tag) => { w.byte(8); w.u32(tag); }
        GenDef::RecProj(tag, field) => { w.byte(9); w.u32(tag); w.usize(field); }
        GenDef::RecTail(tag, field) => { w.byte(10); w.u32(tag); w.usize(field); }
        GenDef::RecFam(tag, field) => { w.byte(11); w.u32(tag); w.usize(field); }
        GenDef::PayloadCode(tag, ctor) => { w.byte(12); w.u32(tag); w.usize(ctor); }
        GenDef::SuffixCode(tag, ctor) => { w.byte(13); w.u32(tag); w.usize(ctor); }
        GenDef::TyCodeFn(tag) => { w.byte(14); w.u32(tag); }
        GenDef::WCanon(tag) => { w.byte(15); w.u32(tag); }
        GenDef::MShape(tag) => { w.byte(16); w.u32(tag); }
        GenDef::MPos(tag) => { w.byte(17); w.u32(tag); }
        GenDef::MNext(tag) => { w.byte(18); w.u32(tag); }
        GenDef::IArity(tag) => { w.byte(19); w.u32(tag); }
        GenDef::IOut(tag) => { w.byte(20); w.u32(tag); }
        GenDef::IChild(tag) => { w.byte(21); w.u32(tag); }
        GenDef::IDnth(tag) => { w.byte(22); w.u32(tag); }
    }
}

fn get_gen_def(r: &mut Reader<'_>) -> Result<GenDef, ModuleImageDecodeError> {
    Ok(match r.byte()? {
        3 => GenDef::IdxCode(r.u32()?),
        5 => GenDef::TyCode(r.u32()?), 6 => GenDef::ShapeCode(r.u32()?),
        7 => GenDef::ArityFn(r.u32()?), 8 => GenDef::Fam(r.u32()?),
        9 => GenDef::RecProj(r.u32()?, r.usize()?),
        10 => GenDef::RecTail(r.u32()?, r.usize()?),
        11 => GenDef::RecFam(r.u32()?, r.usize()?),
        12 => GenDef::PayloadCode(r.u32()?, r.usize()?),
        13 => GenDef::SuffixCode(r.u32()?, r.usize()?),
        14 => GenDef::TyCodeFn(r.u32()?), 15 => GenDef::WCanon(r.u32()?),
        16 => GenDef::MShape(r.u32()?), 17 => GenDef::MPos(r.u32()?), 18 => GenDef::MNext(r.u32()?),
        19 => GenDef::IArity(r.u32()?), 20 => GenDef::IOut(r.u32()?), 21 => GenDef::IChild(r.u32()?),
        22 => GenDef::IDnth(r.u32()?),
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "generated definition", tag }),
    })
}

fn put_field_kind(w: &mut Writer, kind: FieldKind) {
    match kind {
        FieldKind::Payload => w.byte(0), FieldKind::Plain => w.byte(1),
        FieldKind::Container { len_payload } => { w.byte(2); w.usize(len_payload); }
        FieldKind::IndexVar => w.byte(3),
        FieldKind::FnChild => w.byte(4),
    }
}

fn get_field_kind(r: &mut Reader<'_>) -> Result<FieldKind, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(FieldKind::Payload), 1 => Ok(FieldKind::Plain),
        2 => Ok(FieldKind::Container { len_payload: r.usize()? }),
        3 => Ok(FieldKind::IndexVar),
        4 => Ok(FieldKind::FnChild),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "inductive field kind", tag }),
    }
}

fn put_ctor(w: &mut Writer, ctor: &Ctor) {
    w.string(&ctor.name);
    w.vec(&ctor.fields, |w, (name, ty)| {
        w.option(name.as_ref(), |w, name| w.string(name)); put_ty(w, ty);
    });
    w.vec(&ctor.kind, |w, kind| put_field_kind(w, *kind));
    w.option(ctor.res.as_ref(), |w, pat| {
        w.usize(pat.ctor); w.vec(&pat.vars, |w, var| w.usize(*var));
    });
    w.vec(&ctor.rec_at, |w, at| w.option(at.as_ref(), |w, at| w.usize(*at)));
    w.option(ctor.res_expr.as_ref(), put_expr);
    w.vec(&ctor.defaults, |w, default| w.option(default.as_ref(), put_expr));
    w.vec(&ctor.child_index, |w, at| w.option(at.as_ref(), |w, es| w.vec(es, put_expr)));
}

fn get_ctor(r: &mut Reader<'_>) -> Result<Ctor, ModuleImageDecodeError> {
    Ok(Ctor {
        name: r.string()?,
        fields: r.vec(|r| Ok((r.option(Reader::string)?, get_ty(r)?)))?,
        kind: r.vec(get_field_kind)?,
        res: r.option(|r| Ok(IdxPat { ctor: r.usize()?, vars: r.vec(Reader::usize)? }))?,
        rec_at: r.vec(|r| r.option(Reader::usize))?,
        res_expr: r.option(get_expr)?,
        defaults: r.vec(|r| r.option(get_expr))?,
        child_index: r.vec(|r| r.option(|r| r.vec(get_expr)))?,
    })
}

fn put_inductive(w: &mut Writer, info: &Inductive) {
    w.nodes += 1;
    w.string(&info.name); put_scope(w, &info.scope); w.u32(info.tag);
    w.vec(&info.params, |w, name| w.string(name));
    w.option(info.varies.as_ref(), |w, k| w.u32(*k as u32));
    w.vec(&info.valparams, |w, (name, ty)| { w.string(name); put_ty(w, ty); });
    w.vec(&info.valparam_defaults, |w, d| w.option(d.as_deref(), put_expr));
    w.vec(&info.op_symbols, |w, (symbol, name)| { w.string(symbol); w.string(name); });
    w.vec(&info.ctors, put_ctor); w.bool(info.recursive); w.bool(info.is_record); w.bool(info.codata);
    w.option(info.index.as_ref(), |w, index| w.string(index));
    w.option(info.index_ty.as_ref(), |w, ty| match ty {
        IdxTy::Nat => w.byte(0),
        IdxTy::Decl(info) => { w.byte(1); put_inductive(w, info); }
        IdxTy::Open { ty, name } => { w.byte(2); put_ty(w, ty); w.string(name); }
    });
    w.option(info.skel.as_deref(), put_inductive);
    w.vec(&info.co_index, |w, (name, ty)| { w.string(name); put_ty(w, ty); });
    w.vec(&info.members, |w, m| {
        w.string(&m.name);
        w.option(m.index.as_ref(), |w, index| w.string(index));
        w.vec(&m.ctors, |w, k| w.u32(*k as u32));
    });
    w.vec(&info.ancestors, put_class_ref);
    w.vec(&info.field_owner, |w, owner| w.option(owner.as_ref(), |w, k| w.u32(*k as u32)));
}

fn get_inductive(r: &mut Reader<'_>) -> Result<Inductive, ModuleImageDecodeError> {
    r.node(|r| Ok(Inductive {
        name: r.string()?, scope: Rc::new(get_scope(r)?), tag: r.u32()?,
        params: r.vec(Reader::string)?,
        varies: r.option(|r| Ok(r.u32()? as usize))?,
        valparams: r.vec(|r| Ok((r.string()?, get_ty(r)?)))?,
        valparam_defaults: r.vec(|r| r.option(|r| Ok(Rc::new(get_expr(r)?))))?,
        op_symbols: r.vec(|r| Ok((r.string()?, r.string()?)))?,
        ctors: r.vec(get_ctor)?, recursive: r.bool()?, is_record: r.bool()?, codata: r.bool()?,
        index: r.option(Reader::string)?,
        index_ty: r.option(|r| match r.byte()? {
            0 => Ok(IdxTy::Nat), 1 => Ok(IdxTy::Decl(Rc::new(get_inductive(r)?))),
            2 => Ok(IdxTy::Open { ty: get_ty(r)?, name: r.string()? }),
            tag => Err(ModuleImageDecodeError::InvalidTag { sort: "index type", tag }),
        })?,
        skel: r.option(|r| Ok(Rc::new(get_inductive(r)?)))?,
        co_index: r.vec(|r| Ok((r.string()?, get_ty(r)?)))?,
        members: r.vec(|r| Ok(Member {
            name: r.string()?,
            index: r.option(Reader::string)?,
            ctors: r.vec(|r| Ok(r.u32()? as usize))?,
        }))?,
        ancestors: r.vec(get_class_ref)?,
        field_owner: r.vec(|r| r.option(|r| Ok(r.u32()? as usize)))?,
    }))
}

fn put_field_decl(w: &mut Writer, field: &FieldDecl) {
    w.option(field.name.as_ref(), |w, name| w.string(name)); put_ty(w, &field.ty);
    w.option(field.default.as_deref(), put_expr); put_span(w, field.span);
}

fn get_field_decl(r: &mut Reader<'_>) -> Result<FieldDecl, ModuleImageDecodeError> {
    Ok(FieldDecl { name: r.option(Reader::string)?, ty: get_ty(r)?, default: r.option(get_expr)?.map(Box::new), span: get_span(r)? })
}

fn put_class_ref(w: &mut Writer, class: &ClassRef) {
    w.string(&class.name); w.vec(&class.args, put_ty); w.vec(&class.index, put_expr);
    w.vec(&class.path, |w, part| w.string(part)); put_span(w, class.span);
}

fn get_class_ref(r: &mut Reader<'_>) -> Result<ClassRef, ModuleImageDecodeError> {
    Ok(ClassRef {
        name: r.string()?, args: r.vec(get_ty)?, index: r.vec(get_expr)?,
        path: r.vec(Reader::string)?, span: get_span(r)?,
    })
}

fn put_class(w: &mut Writer, info: &ClassInfo) {
    w.string(&info.name); w.vec(&info.params, |w, s| w.string(s));
    w.vec(&info.kinds, |w, k| w.option(k.as_ref(), put_ty)); w.vec(&info.outs, |w, o| w.byte(*o as u8));
    w.vec(&info.valparams, put_param);
    w.vec(&info.fields, put_field_decl); w.vec(&info.ancestors, put_class_ref);
    w.vec(&info.owner, |w, owner| w.option(owner.as_ref(), |w, s| w.string(s)));
    w.vec(&info.spec_fields, |w, s| w.string(s));
}

fn get_class(r: &mut Reader<'_>) -> Result<ClassInfo, ModuleImageDecodeError> {
    Ok(ClassInfo {
        name: r.string()?, params: r.vec(Reader::string)?, kinds: r.vec(|r| r.option(get_ty))?,
        outs: r.vec(|r| Ok(r.byte()? != 0))?,
        valparams: r.vec(get_param)?,
        fields: r.vec(get_field_decl)?, ancestors: r.vec(get_class_ref)?,
        owner: r.vec(|r| r.option(Reader::string))?,
        spec_fields: r.vec(Reader::string)?,
    })
}

fn put_provenance(w: &mut Writer, provenance: Provenance) {
    w.byte(match provenance { Provenance::Named => 0, Provenance::Inline => 1, Provenance::Derived => 2, Provenance::ViaDerived => 3 });
}

fn get_provenance(r: &mut Reader<'_>) -> Result<Provenance, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(Provenance::Named), 1 => Ok(Provenance::Inline),
        2 => Ok(Provenance::Derived), 3 => Ok(Provenance::ViaDerived),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "artifact provenance", tag }),
    }
}

fn put_obligation(w: &mut Writer, obligation: &Obligation) {
    w.string(&obligation.owner); w.string(&obligation.path); w.string(&obligation.field);
    w.byte(match obligation.state { "supplied" => 0, "defaulted" => 1, state => panic!("unpersistable obligation state {state}") });
    w.option(obligation.provenance.as_ref(), |w, p| put_provenance(w, *p));
    w.string(&obligation.statement);
}

fn get_obligation(r: &mut Reader<'_>) -> Result<Obligation, ModuleImageDecodeError> {
    let owner = r.string()?; let path = r.string()?; let field = r.string()?;
    let state = match r.byte()? {
        0 => "supplied", 1 => "defaulted",
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "obligation state", tag }),
    };
    Ok(Obligation {
        owner, path, field, state, provenance: r.option(get_provenance)?, statement: r.string()?,
    })
}

fn put_slot(w: &mut Writer, slot: Slot) {
    w.byte(match slot {
        Slot::VecMap => 0, Slot::VecFold => 1, Slot::VecTabulate => 2, Slot::VecNth => 3,
        Slot::CertgenTranscribe => 4, Slot::CertgenCheckSig => 5,
    });
}

fn get_slot(r: &mut Reader<'_>) -> Result<Slot, ModuleImageDecodeError> {
    match r.byte()? {
        0 => Ok(Slot::VecMap), 1 => Ok(Slot::VecFold), 2 => Ok(Slot::VecTabulate),
        3 => Ok(Slot::VecNth), 4 => Ok(Slot::CertgenTranscribe), 5 => Ok(Slot::CertgenCheckSig),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "elaboration slot", tag }),
    }
}

fn put_instance(w: &mut Writer, info: &InstanceInfo) {
    w.string(&info.global); w.string(&info.written); w.string(&info.index); w.bool(info.parameterized);
    put_visibility(w, info.vis);
}

fn get_instance(r: &mut Reader<'_>) -> Result<InstanceInfo, ModuleImageDecodeError> {
    Ok(InstanceInfo {
        global: r.string()?, written: r.string()?, index: r.string()?, parameterized: r.bool()?,
        vis: get_visibility(r)?,
    })
}

fn put_designation(w: &mut Writer, info: &DesignationInfo) {
    w.string(&info.op); w.string(&info.written); w.string(&info.carrier);
    put_visibility(w, info.vis);
}

fn get_designation(r: &mut Reader<'_>) -> Result<DesignationInfo, ModuleImageDecodeError> {
    Ok(DesignationInfo {
        op: r.string()?, written: r.string()?, carrier: r.string()?, vis: get_visibility(r)?,
    })
}

fn put_derived(w: &mut Writer, info: &DerivedInst) {
    w.string(&info.name); w.u32(info.abs); put_type(w, &info.ty); put_level(w, &info.level);
    w.option(info.head.as_ref(), |w, head| w.string(head));
}

fn get_derived(r: &mut Reader<'_>) -> Result<DerivedInst, ModuleImageDecodeError> {
    Ok(DerivedInst {
        name: r.string()?, abs: r.u32()?, ty: get_type(r)?, level: get_level(r)?,
        head: r.option(|r| r.string())?,
    })
}

fn put_datarepr(w: &mut Writer, info: &DatareprInfo) {
    w.string(&info.global); w.string(&info.written); w.string(&info.carrier); w.string(&info.record);
    w.vec(&info.ctors, |w, ctor| {
        w.string(&ctor.name);
        w.vec(&ctor.fields, |w, field| {
            w.string(&field.binder); w.bool(field.rec); w.string(&field.spell);
        });
    });
}

fn get_datarepr(r: &mut Reader<'_>) -> Result<DatareprInfo, ModuleImageDecodeError> {
    Ok(DatareprInfo {
        global: r.string()?, written: r.string()?, carrier: r.string()?, record: r.string()?,
        ctors: Rc::new(r.vec(|r| Ok(CtorView {
            name: r.string()?, fields: r.vec(|r| Ok(FieldView {
                binder: r.string()?, rec: r.bool()?, spell: r.string()?,
            }))?,
        }))?),
    })
}

fn put_meta(w: &mut Writer, definition: &MetaDef) {
    put_term(w, &definition.term); put_type(w, &definition.stmt); w.u32(definition.psi_len);
    w.vec(&definition.order, |w, index| w.usize(*index));
}

fn get_meta(r: &mut Reader<'_>) -> Result<MetaDef, ModuleImageDecodeError> {
    Ok(MetaDef {
        term: term_rc(r)?, stmt: type_rc(r)?, psi_len: r.u32()?,
        order: r.vec(Reader::usize)?,
    })
}

/// The deterministic encoding of a run of events, for comparing two runs
/// structurally (`ModuleDelta` slices: `docs/infrastructure/declaration-slice-replay-design.md`
/// §4). With `interface`, the projection a dependent observes — spans
/// zeroed, theorem proofs and proof dependency edges dropped — which is what
/// "the same contribution" means for the declarations after it.
pub(crate) fn encode_events(events: &[DeltaEvent], interface: bool) -> Vec<u8> {
    let mut w = Writer { interface, ..Writer::default() };
    w.vec(events, put_event);
    w.bytes
}

/// A name has no spans. For a parameterless global all spans live in its
/// surface declaration. Keep an already validated surface lazy when a large
/// suffix moves, without serializing the registration or its dependencies.
/// Parameter defaults, solvers and other event kinds use the full codec.
fn shift_simple_events(events: &[DeltaEvent], offset: i64) -> Option<Vec<DeltaEvent>> {
    if !events.iter().all(|event| match event {
        DeltaEvent::Name { .. } => true,
        DeltaEvent::Global { registration, .. } => registration.params.is_empty()
            && registration.surface.encoded.is_some(),
        _ => false,
    }) {
        return None;
    }
    let mut shifted = events.to_vec();
    for event in &mut shifted {
        let DeltaEvent::Global { registration, .. } = event else { continue };
        let surface = &registration.surface;
        let enc = surface.encoded.as_ref()?;
        // The caller's decode stack is sized for the default depth even
        // when this surface originally came from a larger custom budget.
        let mut r = Reader::new(&enc.bytes, ModuleImageLimits::default()).ok()?;
        r.span_offset = offset;
        let mut w = Writer { bytes: Vec::with_capacity(enc.bytes.len()), ..Writer::default() };
        DeclWalker { r: &mut r, out: Some(&mut w), copied_to: 0 }.decl().ok()?;
        r.finish().ok()?;
        registration.surface = Rc::new(LazyDecl {
            name: surface.name.clone(),
            is_value_def: surface.is_value_def,
            is_theorem: surface.is_theorem,
            decoded: OnceLock::new(),
            encoded: Some(EncodedDecl {
                bytes: w.bytes.into_boxed_slice(), nodes: enc.nodes, limits: enc.limits,
            }),
        });
    }
    Some(shifted)
}

/// The same events with every span moved by `offset`: a replayed slice's
/// events, at the position its unchanged text now has. Through the image
/// encoding, because `put_span`/`get_span` are the one place every span in
/// every event payload passes.
pub(crate) fn relocate_events(
    events: &[DeltaEvent],
    offset: i64,
) -> Result<Vec<DeltaEvent>, ModuleImageDecodeError> {
    if offset == 0 {
        return Ok(events.to_vec());
    }
    if HAS_DECODE_STACK.with(|c| c.get())
        && let Some(shifted) = shift_simple_events(events, offset)
    {
        return Ok(shifted);
    }
    let bytes = encode_events(events, false);
    let limits = ModuleImageLimits::default();
    // A length-changing edit can move every following declaration. As in
    // decode_decl_records, stay on the CLI's sized stack when available.
    let decode = || {
        let mut r = Reader::new(&bytes, limits)?;
        r.span_offset = offset;
        let events = r.vec(get_event)?;
        r.finish()?;
        Ok(events)
    };
    if HAS_DECODE_STACK.with(|c| c.get()) {
        decode()
    } else {
        decode_on_own_stack(&limits, decode)
    }
}

/// The ambient part of incremental validation. Keep every registration
/// in commit order. Plain functions contribute their entire call surface.
/// A body observed through a dependency slot is separately checked at
/// replay, including transitive dependencies and opened sealed proofs.
pub fn encode_replay_environment(
    scopes: &[Scope], aliases: &[(String, String, String)], records: &[crate::DeclRecord],
) -> Vec<u8> {
    let mut w = Writer { interface: true, private_headers: true, ..Writer::default() };
    // Qualified paths are local to the declaring module and are not
    // persisted by put_scope. Use the same projection on misses and hits.
    w.vec(scopes, put_scope);
    w.vec(aliases, |w, (via, origin, name)| {
        w.string(via); w.string(origin); w.string(name);
    });
    w.vec(records, |w, record| {
        w.string(&record.module);
        w.usize(record.base_psi_len);
        w.usize(record.extension.len());
        w.vec(&record.events, put_event);
    });
    w.bytes
}

fn put_event(w: &mut Writer, event: &DeltaEvent) {
    match event {
        DeltaEvent::Name { name, kind, vis } => { w.byte(0); w.string(name); put_name_kind(w, *kind); put_visibility(w, *vis); }
        DeltaEvent::Global { abs, registration, is_axiom, direct_dependencies } => {
            w.byte(1); w.u32(*abs); put_registration(w, registration); w.bool(*is_axiom);
            if w.interface {
                // Proof dependency edges feed provenance reports dynamically
                // from the restored prefix; dependent elaboration does not
                // specialize against the body of an opaque theorem.
                w.len(0);
            } else {
                w.vec(direct_dependencies, |w, dependency| w.string(dependency));
            }
        }
        DeltaEvent::GenDef { key, abs } => { w.byte(2); put_gen_def(w, *key); w.u32(*abs); }
        DeltaEvent::GenTyCode { tag, inline, level } => {
            w.byte(3); w.u32(*tag); put_type(w, inline); put_level(w, level);
        }
        DeltaEvent::GenWfSlots { tag, slots } => {
            w.byte(4); w.u32(*tag); put_type(w, &slots.shape); put_type(w, &slots.shape_decoded);
            put_term(w, &slots.arity); put_level(w, &slots.level);
        }
        DeltaEvent::GenFamLevels { tag, level, index_level } => {
            w.byte(5); w.u32(*tag); put_level(w, level); put_level(w, index_level);
        }
        DeltaEvent::Inductive { module, info } => {
            w.byte(6); w.string(module); put_inductive(w, info);
        }
        DeltaEvent::Class { key, info } => { w.byte(7); w.string(key); put_class(w, info); }
        DeltaEvent::Instance { key, info } => {
            w.byte(8); w.string(&key.0); w.string(&key.1); w.string(&key.2); put_instance(w, info);
        }
        DeltaEvent::UseInstance { module, class_key, global } => {
            w.byte(22); w.string(module); w.string(class_key); w.string(global);
        }
        DeltaEvent::Designation { key, info } => {
            w.byte(9); put_fixity(w, key.0); w.string(&key.1); w.string(&key.2); put_designation(w, info);
        }
        DeltaEvent::Derived(info) => { w.byte(10); put_derived(w, info); }
        DeltaEvent::Evidence(rule) => {
            w.byte(18); w.string(&rule.global); w.string(&rule.relation);
            w.vec(&rule.heads, |w, head| w.option(head.as_ref(), |w, head| w.string(head)));
        }
        DeltaEvent::Registered { ty, global } => { w.byte(20); w.string(ty); w.string(global); }
        DeltaEvent::Csimp(rule) => { w.byte(21); w.string(&rule.src); w.string(&rule.dst); w.string(&rule.theorem); }
        DeltaEvent::Interface { key, info } => {
            w.byte(19); w.string(key); w.string(&info.module); w.u32(info.arity); w.string(&info.name);
            w.vec(&info.equations, |w, eq| w.string(eq));
        }
        DeltaEvent::Repr { key, name, info, monomorph, obligations } => {
            w.byte(11); w.option(key.0.as_ref(), |w, tag| w.u32(*tag)); w.string(&key.1);
            w.string(name); put_datarepr(w, info);
            w.option(monomorph.as_ref(), |w, (tag, name)| { w.u32(*tag); w.string(name); });
            w.vec(obligations, put_obligation);
        }
        DeltaEvent::Impl { repr, op, entry, obligations } => {
            w.byte(12); w.string(repr); w.string(op); w.string(&entry.global);
            put_provenance(w, entry.provenance); w.vec(obligations, put_obligation);
        }
        DeltaEvent::Access { designed, minted } => { w.byte(13); w.string(designed); w.string(minted); }
        DeltaEvent::InternalAccess { minted, owner } => { w.byte(14); w.string(minted); w.string(owner); }
        DeltaEvent::Meta { module, name, slot, definition } => {
            w.byte(15); w.string(module); w.string(name); w.option(slot.as_ref(), |w, slot| put_slot(w, *slot));
            put_meta(w, definition);
        }
        DeltaEvent::GenTyCodeFn { tag, entry } => {
            w.byte(17); w.u32(*tag); put_type(w, &entry.template); put_type(w, &entry.stmt);
            w.vec(&entry.param_levels, put_level); put_level(w, &entry.level);
        }
        DeltaEvent::GenSpineCodes { tag, codes } => {
            w.byte(16); w.u32(*tag);
            w.vec(&codes.ctors, |w, (ty, level)| { put_type(w, ty); put_level(w, level); });
            w.vec(&codes.nodes, |w, (ty, level)| { put_type(w, ty); put_level(w, level); });
        }
    }
}

fn get_event(r: &mut Reader<'_>) -> Result<DeltaEvent, ModuleImageDecodeError> {
    Ok(match r.byte()? {
        0 => DeltaEvent::Name { name: r.string()?, kind: get_name_kind(r)?, vis: get_visibility(r)? },
        1 => DeltaEvent::Global {
            abs: r.u32()?, registration: get_registration(r)?, is_axiom: r.bool()?,
            direct_dependencies: r.vec(Reader::string)?,
        },
        2 => DeltaEvent::GenDef { key: get_gen_def(r)?, abs: r.u32()? },
        3 => DeltaEvent::GenTyCode { tag: r.u32()?, inline: type_rc(r)?, level: get_level(r)? },
        4 => DeltaEvent::GenWfSlots { tag: r.u32()?, slots: WfSlots {
            shape: type_rc(r)?, shape_decoded: type_rc(r)?,
            arity: term_rc(r)?, level: get_level(r)?,
        } },
        5 => DeltaEvent::GenFamLevels { tag: r.u32()?, level: get_level(r)?, index_level: get_level(r)? },
        6 => DeltaEvent::Inductive { module: r.string()?, info: Rc::new(get_inductive(r)?) },
        7 => DeltaEvent::Class { key: r.string()?, info: get_class(r)? },
        8 => DeltaEvent::Instance {
            key: (r.string()?, r.string()?, r.string()?), info: get_instance(r)?,
        },
        22 => DeltaEvent::UseInstance {
            module: r.string()?, class_key: r.string()?, global: r.string()?,
        },
        9 => DeltaEvent::Designation {
            key: (get_fixity(r)?, r.string()?, r.string()?), info: get_designation(r)?,
        },
        10 => DeltaEvent::Derived(get_derived(r)?),
        18 => DeltaEvent::Evidence(EvidenceRule {
            global: r.string()?, relation: r.string()?, heads: r.vec(|r| r.option(Reader::string))?,
        }),
        20 => DeltaEvent::Registered { ty: r.string()?, global: r.string()? },
        21 => DeltaEvent::Csimp(CsimpRule { src: r.string()?, dst: r.string()?, theorem: r.string()? }),
        19 => DeltaEvent::Interface { key: r.string()?, info: crate::interfaces::InterfaceInfo {
            module: r.string()?, arity: r.u32()?, name: r.string()?, equations: r.vec(Reader::string)?,
        } },
        11 => DeltaEvent::Repr {
            key: (r.option(Reader::u32)?, r.string()?), name: r.string()?, info: get_datarepr(r)?,
            monomorph: r.option(|r| Ok((r.u32()?, r.string()?)))?, obligations: r.vec(get_obligation)?,
        },
        12 => DeltaEvent::Impl {
            repr: r.string()?, op: r.string()?,
            entry: ImplEntry { global: r.string()?, provenance: get_provenance(r)? },
            obligations: r.vec(get_obligation)?,
        },
        13 => DeltaEvent::Access { designed: r.string()?, minted: r.string()? },
        14 => DeltaEvent::InternalAccess { minted: r.string()?, owner: r.string()? },
        15 => DeltaEvent::Meta {
            module: r.string()?, name: r.string()?, slot: r.option(get_slot)?, definition: get_meta(r)?,
        },
        17 => DeltaEvent::GenTyCodeFn { tag: r.u32()?, entry: TyCodeFn {
            template: type_rc(r)?, stmt: type_rc(r)?,
            param_levels: r.vec(get_level)?, level: get_level(r)?,
        } },
        16 => DeltaEvent::GenSpineCodes { tag: r.u32()?, codes: SpineCodes {
            ctors: r.vec(|r| Ok((type_rc(r)?, get_level(r)?)))?,
            nodes: r.vec(|r| Ok((type_rc(r)?, get_level(r)?)))?,
        } },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "module event", tag }),
    })
}

fn validate_inductive(info: &Inductive) -> Result<(), ModuleImageDecodeError> {
    if info.index.is_some() != info.index_ty.is_some() {
        return Err(ModuleImageDecodeError::InvalidStructure("inductive index name/type disagree"));
    }
    for ctor in &info.ctors {
        if ctor.fields.len() != ctor.kind.len() || ctor.fields.len() != ctor.rec_at.len()
            || !(ctor.child_index.is_empty() || ctor.fields.len() == ctor.child_index.len())
        {
            return Err(ModuleImageDecodeError::InvalidStructure("constructor field tables disagree"));
        }
        if let Some(pat) = &ctor.res
            && pat.vars.iter().any(|index| *index >= ctor.fields.len())
        {
            return Err(ModuleImageDecodeError::InvalidStructure("constructor index pattern is out of bounds"));
        }
    }
    if let Some(IdxTy::Decl(index)) = &info.index_ty { validate_inductive(index)?; }
    if let Some(skel) = &info.skel { validate_inductive(skel)?; }
    // A flattened record's owner table runs beside its one constructor's
    // fields and points into its ancestors (docs/language/surface-records.md §6.4).
    if !info.field_owner.is_empty()
        && (info.ctors.len() != 1
            || info.ctors[0].fields.len() != info.field_owner.len()
            || info.field_owner.iter().flatten().any(|k| *k >= info.ancestors.len()))
    {
        return Err(ModuleImageDecodeError::InvalidStructure("record field/owner tables disagree"));
    }
    // A group's members partition its family's constructors, one member per
    // constructor of the family's index type.
    if !info.members.is_empty() {
        let Some(IdxTy::Decl(index)) = &info.index_ty else {
            return Err(ModuleImageDecodeError::InvalidStructure("a mutual family has no member index"));
        };
        let mut seen = vec![false; info.ctors.len()];
        for m in &info.members {
            for &k in &m.ctors {
                if k >= seen.len() || std::mem::replace(&mut seen[k], true) {
                    return Err(ModuleImageDecodeError::InvalidStructure("mutual members do not partition the constructors"));
                }
            }
        }
        if info.members.len() != index.ctors.len() || seen.contains(&false) {
            return Err(ModuleImageDecodeError::InvalidStructure("mutual members do not partition the constructors"));
        }
    }
    Ok(())
}

fn validate_delta(delta: &ModuleDelta) -> Result<(), ModuleImageDecodeError> {
    let base = delta.dependency_psi.bindings.len();
    let end = base.checked_add(delta.extension.len()).ok_or(ModuleImageDecodeError::InvalidStructure("global range overflows"))?;
    let valid_abs = |abs: u32| usize::try_from(abs).is_ok_and(|abs| (base..end).contains(&abs));
    let mut globals = HashSet::new();
    let mut global_positions = HashSet::new();
    let mut gen_defs = HashSet::new();
    let mut gen_positions = HashSet::new();
    let mut ty_codes = HashSet::new();
    let mut ty_code_fns = HashSet::new();
    let mut wf_slots = HashSet::new();
    let mut spine_codes = HashSet::new();
    let mut fam_levels = HashSet::new();
    let mut inductives = HashSet::new();
    let mut inductive_tags = HashSet::new();
    let mut classes = HashSet::new();
    let mut instances = HashSet::new();
    let mut designations = HashSet::new();
    let mut derived = HashSet::new();
    let mut reprs = HashSet::new();
    let mut repr_names = HashSet::new();
    let mut monomorphs = HashSet::new();
    let mut impls = HashSet::new();
    let mut access: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut designed_minted = HashSet::new();
    let mut internal_access = HashSet::new();
    let mut metas = HashSet::new();
    let mut meta_slots = HashSet::new();
    let mut csimp: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    for event in &delta.events {
        match event {
            DeltaEvent::Global { abs, .. } if !valid_abs(*abs) => {
                return Err(ModuleImageDecodeError::InvalidStructure("event references a global outside the module suffix"));
            }
            DeltaEvent::Global { abs, registration, .. } => {
                if registration.key != format!("{}::{}", delta.module, registration.name)
                    || registration.surface.name() != registration.name
                {
                    return Err(ModuleImageDecodeError::InvalidStructure("global registration names disagree"));
                }
                if !globals.insert(registration.key.clone()) || !global_positions.insert(*abs) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate global registration"));
                }
            }
            DeltaEvent::GenDef { key, abs } if !valid_abs(*abs) => {
                return Err(ModuleImageDecodeError::InvalidStructure("event references a global outside the module suffix"));
            }
            DeltaEvent::GenDef { key, abs } => {
                if !gen_defs.insert(*key) || !gen_positions.insert(*abs) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated-definition registration"));
                }
            }
            DeltaEvent::GenTyCode { tag, .. } if !ty_codes.insert(*tag) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated type-code guard"));
            }
            DeltaEvent::GenTyCodeFn { tag, .. } if !ty_code_fns.insert(*tag) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated type-code function guard"));
            }
            DeltaEvent::GenWfSlots { tag, .. } if !wf_slots.insert(*tag) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated Wf-slot guard"));
            }
            DeltaEvent::GenSpineCodes { tag, codes, .. } => {
                if !spine_codes.insert(*tag) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated spine-code guard"));
                }
                if codes.ctors.len() < 2 || codes.nodes.len() + 1 != codes.ctors.len() {
                    return Err(ModuleImageDecodeError::InvalidStructure("generated spine-code guard is not a spine"));
                }
            }
            DeltaEvent::GenFamLevels { tag, .. } if !fam_levels.insert(*tag) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate generated family-level entry"));
            }
            DeltaEvent::Derived(info) if !valid_abs(info.abs) => {
                return Err(ModuleImageDecodeError::InvalidStructure("derived instance references a global outside the module suffix"));
            }
            DeltaEvent::Derived(info) if !derived.insert(info.abs) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate derived instance"));
            }
            DeltaEvent::Inductive { module, info } => {
                if module != &delta.module || info.scope.module != delta.module {
                    return Err(ModuleImageDecodeError::InvalidStructure("inductive belongs to another module"));
                }
                if !inductives.insert((module.clone(), info.name.clone())) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate inductive registration"));
                }
                if !inductive_tags.insert(info.tag)
                    || info.skel.as_ref().is_some_and(|skel| !inductive_tags.insert(skel.tag))
                {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate inductive tag"));
                }
                validate_inductive(info)?;
            }
            DeltaEvent::Class { info, .. } if info.fields.len() != info.owner.len() => {
                return Err(ModuleImageDecodeError::InvalidStructure("class field/owner tables disagree"));
            }
            DeltaEvent::Class { key, .. } if !classes.insert(key.clone()) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate class registration"));
            }
            DeltaEvent::Instance { key, .. } if !instances.insert(key.clone()) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate instance registration"));
            }
            DeltaEvent::UseInstance { module, .. } if module != &delta.module => {
                return Err(ModuleImageDecodeError::InvalidStructure("use instance belongs to another module"));
            }
            DeltaEvent::Designation { key, .. } if !designations.insert(key.clone()) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate designation registration"));
            }
            DeltaEvent::Repr { key, name, .. }
                if !reprs.insert(key.clone()) || !repr_names.insert(name.clone()) =>
            {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate representation registration"));
            }
            DeltaEvent::Repr { monomorph: Some(key), .. } if !monomorphs.insert(key.clone()) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate representation monomorph"));
            }
            DeltaEvent::Impl { repr, op, .. } if !impls.insert((repr.clone(), op.clone())) => {
                return Err(ModuleImageDecodeError::InvalidStructure("duplicate implementation registration"));
            }
            DeltaEvent::Access { designed, minted } => {
                // Multiple designed paths may alias the same minted name (e.g. a
                // lifted `while` loop's `f#run::body` and `f::run::body` both
                // point to `f#run#body`), and idempotent re-designation of the
                // same `(designed, minted)` pair is harmless (`access.rs:63`).
                // Reject conflicting targets or collisions with `InternalAccess`.
                if access.get(designed).is_some_and(|prev| prev != minted)
                    || internal_access.contains(minted)
                {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate designed access path"));
                }
                access.insert(designed.clone(), minted.clone());
                designed_minted.insert(minted.clone());
            }
            DeltaEvent::InternalAccess { minted, .. } => {
                if !internal_access.insert(minted.clone()) || designed_minted.contains(minted) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate internal access path"));
                }
            }
            DeltaEvent::Meta { module, name, slot, .. } => {
                if module != &delta.module {
                    return Err(ModuleImageDecodeError::InvalidStructure("meta-program belongs to another module"));
                }
                if !metas.insert((module.clone(), name.clone()))
                    || slot.is_some_and(|slot| !meta_slots.insert(slot))
                {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate meta-program registration"));
                }
            }
            DeltaEvent::Csimp(rule) => {
                if rule.src == rule.dst {
                    return Err(ModuleImageDecodeError::InvalidStructure("cyclic csimp registration"));
                }
                if csimp.contains_key(&rule.src) {
                    return Err(ModuleImageDecodeError::InvalidStructure("duplicate csimp registration"));
                }
                let mut cur = rule.dst.as_str();
                let mut steps = 0usize;
                while let Some(next) = csimp.get(cur) {
                    if next == &rule.src || steps > csimp.len() {
                        return Err(ModuleImageDecodeError::InvalidStructure("cyclic csimp registration"));
                    }
                    cur = next.as_str();
                    steps += 1;
                }
                csimp.insert(rule.src.clone(), rule.dst.clone());
            }
            _ => {}
        }
    }
    Ok(())
}

/// A scope's interface encoding, for a registry projection
/// (`module_relocate::RegistryPart`).
pub(crate) fn encode_interface_scope(scope: &Scope) -> Vec<u8> {
    let mut w = Writer { interface: true, ..Writer::default() };
    put_scope(&mut w, scope);
    w.bytes
}

/// A global's surface signature — its parameter metadata and declaration,
/// spans zeroed — for a name observation
/// (`NameWorld::observations`).
pub(crate) fn encode_interface_signature(
    params: &[ParamMeta],
    surface: Option<&LazyDecl>,
) -> Vec<u8> {
    let mut w = Writer { interface: true, ..Writer::default() };
    w.vec(params, put_param_meta);
    w.option(surface, put_lazy_decl);
    w.bytes
}

/// The full dependency slot already checks the body, parameter metadata
/// and visibility. Only these additional surface fields reach the host.
pub(crate) fn generator_signature(surface: Option<&LazyDecl>) -> Vec<u8> {
    let mut w = Writer { interface: true, ..Writer::default() };
    w.option(surface, |w, surface| {
        let decl = surface.get();
        w.bool(decl.is_spec);
        put_return_view(w, decl.return_view.as_ref());
    });
    w.bytes
}

fn put_import_use(w: &mut Writer, event: &UsageEvent) {
    match event {
        UsageEvent::Name { origin, via, name, written, listed, via_alias, in_tactic } => {
            w.byte(0);
            w.string(origin);
            w.option(via.as_ref(), |w, s| w.string(s));
            w.string(name);
            w.string(written);
            w.option(listed.as_ref(), |w, (module, symbol)| {
                w.string(module);
                w.string(symbol);
            });
            w.option(via_alias.as_ref(), |w, s| w.string(s));
            w.bool(*in_tactic);
        }
        UsageEvent::Instance { origin, global, class_key, in_tactic } => {
            w.byte(1);
            w.string(origin);
            w.string(global);
            w.string(class_key);
            w.bool(*in_tactic);
        }
        UsageEvent::Evidence { origin, global, relation, in_tactic } => {
            w.byte(2);
            w.string(origin);
            w.string(global);
            w.string(relation);
            w.bool(*in_tactic);
        }
        UsageEvent::Designation { origin, symbol, carrier, op, in_tactic } => {
            w.byte(3);
            w.string(origin);
            w.string(symbol);
            w.string(carrier);
            w.string(op);
            w.bool(*in_tactic);
        }
        UsageEvent::Registered { origin, global, ty_key, in_tactic } => {
            w.byte(4);
            w.string(origin);
            w.string(global);
            w.string(ty_key);
            w.bool(*in_tactic);
        }
        UsageEvent::Feature { origin, detail, in_tactic } => {
            w.byte(5);
            w.string(origin);
            w.string(detail);
            w.bool(*in_tactic);
        }
    }
}

fn get_import_use(r: &mut Reader<'_>, keep: bool) -> Result<UsageEvent, ModuleImageDecodeError> {
    Ok(match r.byte()? {
        0 => UsageEvent::Name {
            origin: r.metadata_string(keep)?, via: r.option(|r| r.metadata_string(keep))?,
            name: r.metadata_string(keep)?, written: r.metadata_string(keep)?,
            listed: r.option(|r| Ok((r.metadata_string(keep)?, r.metadata_string(keep)?)))?,
            via_alias: r.option(|r| r.metadata_string(keep))?, in_tactic: r.bool()?,
        },
        1 => UsageEvent::Instance {
            origin: r.metadata_string(keep)?, global: r.metadata_string(keep)?, class_key: r.metadata_string(keep)?, in_tactic: r.bool()?,
        },
        2 => UsageEvent::Evidence {
            origin: r.metadata_string(keep)?, global: r.metadata_string(keep)?, relation: r.metadata_string(keep)?, in_tactic: r.bool()?,
        },
        3 => UsageEvent::Designation {
            origin: r.metadata_string(keep)?, symbol: r.metadata_string(keep)?, carrier: r.metadata_string(keep)?,
            op: r.metadata_string(keep)?, in_tactic: r.bool()?,
        },
        4 => UsageEvent::Registered {
            origin: r.metadata_string(keep)?, global: r.metadata_string(keep)?, ty_key: r.metadata_string(keep)?, in_tactic: r.bool()?,
        },
        5 => UsageEvent::Feature {
            origin: r.metadata_string(keep)?, detail: r.metadata_string(keep)?, in_tactic: r.bool()?,
        },
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "import use", tag }),
    })
}

/// Constructor order and field names can be inspected by a generator
/// even when the returned declarations never mention the type.
pub(crate) fn inductive_signature(info: &Inductive) -> Vec<u8> {
    let mut w = Writer { interface: true, ..Writer::default() };
    put_inductive(&mut w, info);
    w.bytes
}

fn put_generator_reads(w: &mut Writer, reads: &crate::generator_reads::Reads) {
    w.vec(&reads.names, |w, name| w.string(name));
    for bytes in [&reads.observations, &reads.resolution] {
        w.len(bytes.len());
        w.bytes.extend_from_slice(bytes);
    }
    w.vec(&reads.types, |w, (tag, bytes)| {
        w.u32(*tag);
        w.len(bytes.len());
        w.bytes.extend_from_slice(bytes);
    });
    w.vec(&reads.registries, |w, (key, names)| {
        w.string(key);
        w.vec(names, |w, name| w.string(name));
    });
    w.option(reads.machine.as_ref(), |w, names| w.vec(names, |w, name| w.string(name)));
}

fn get_generator_reads(r: &mut Reader<'_>, keep: bool) -> Result<crate::generator_reads::Reads, ModuleImageDecodeError> {
    let names = |r: &mut Reader<'_>| r.metadata_vec(keep, |r| r.metadata_string(keep));
    let observations_of = names(r)?;
    let observations = r.metadata_bytes(keep)?;
    let resolution = r.metadata_bytes(keep)?;
    let types = r.metadata_vec(keep, |r| Ok((r.u32()?, r.metadata_bytes(keep)?)))?;
    let registries = r.metadata_vec(keep, |r| Ok((r.metadata_string(keep)?, names(r)?)))?;
    let machine = r.option(names)?;
    Ok(crate::generator_reads::Reads { names: observations_of, observations, resolution, types, registries, machine })
}

/// Encode a sequence of [`crate::decl_record::DeclRecord`]s (excluding
/// warnings, which callers store alongside using their own lint codec).
pub fn encode_decl_records(records: &[crate::decl_record::DeclRecord]) -> Vec<u8> {
    let mut w = Writer::default();
    // Preserve byte identity for blocks with no generator read sets.
    let has_reads = records.iter().any(|rec| rec.generator_reads.is_some());
    w.bytes.extend_from_slice(if has_reads { DECL_RECORDS_MAGIC } else { DECL_RECORDS_V6 });
    w.vec(records, |w, rec| {
        w.string(&rec.module);
        w.string(&rec.item_name);
        w.string(&rec.source);
        w.usize(rec.span_start);
        w.usize(rec.base_psi_len);
        w.vec(&rec.dep_positions, |w, p| w.usize(*p));
        w.vec(&rec.extension, put_binding);
        w.vec(&rec.sealed, put_sealed);
        w.vec(&rec.export_proofs, put_sealed);
        w.bool(rec.export_proofs_captured);
        w.vec(&rec.opened_deps, put_sealed);
        w.vec(&rec.glued_deps, |w, p| w.usize(*p));
        w.vec(&rec.events, put_event);
        w.vec(&rec.imports, put_import_use);
        w.len(rec.static_fingerprint.len());
        w.bytes.extend_from_slice(&rec.static_fingerprint);
        if has_reads {
            w.option(rec.generator_reads.as_deref(), put_generator_reads);
        }
    });
    w.bytes
}

/// Decode a sequence of [`crate::decl_record::DeclRecord`]s encoded by
/// [`encode_decl_records`], bounded by `limits`.
pub fn decode_decl_records(
    bytes: &[u8],
    limits: ModuleImageLimits,
) -> Result<Vec<crate::decl_record::DeclRecord>, ModuleImageDecodeError> {
    decode_records(bytes, limits, true)
}

/// Only usable for whole-group replay. In particular the omitted source
/// slices and generator evidence cannot enter an incremental lookup or
/// get saved back to disk as if they were complete.
pub struct ReplayRecords(Vec<crate::DeclRecord>);

impl ReplayRecords {
    pub fn decode(bytes: &[u8], limits: ModuleImageLimits) -> Result<Self, ModuleImageDecodeError> {
        decode_records(bytes, limits, false).map(Self)
    }

    pub fn positions(&self) -> impl ExactSizeIterator<Item = &[usize]> {
        self.0.iter().map(|r| r.dep_positions.as_slice())
    }

    pub fn base(&self) -> usize {
        self.0.first().map_or(0, |r| r.base_psi_len)
    }

    pub fn replay(
        &self, elab: &mut crate::Elaborator, scopes: &[Scope], aliases: &[(String, String, String)],
        dep_map: impl FnMut(usize, usize, &crate::Elaborator) -> Option<usize>,
    ) -> Result<(), crate::ModuleReplayError> {
        elab.replay_scc_records(scopes, &self.0, aliases, dep_map).map(drop)
    }
}

fn decode_records(
    bytes: &[u8], limits: ModuleImageLimits, keep_metadata: bool,
) -> Result<Vec<crate::DeclRecord>, ModuleImageDecodeError> {
    let stack = (limits.max_depth as usize)
        .saturating_mul(DECODE_FRAME_BYTES)
        .saturating_add(DECODE_BASE_BYTES);
    let decode = || decode_decl_records_here(bytes, limits, keep_metadata);
    if stack <= DEFAULT_DECODE_STACK && HAS_DECODE_STACK.with(|c| c.get()) {
        return decode();
    }
    decode_on_own_stack(&limits, decode)
}

fn decode_decl_records_here(
    bytes: &[u8], limits: ModuleImageLimits, keep_metadata: bool,
) -> Result<Vec<crate::DeclRecord>, ModuleImageDecodeError> {
    let mut r = Reader::new(bytes, limits)?;
    let magic = r.take(DECL_RECORDS_MAGIC.len())?;
    let has_reads = magic == DECL_RECORDS_MAGIC;
    if !has_reads && magic != DECL_RECORDS_V6 {
        return Err(ModuleImageDecodeError::UnsupportedFormat);
    }
    let records = r.vec(|r| {
        let module = r.string()?;
        let item_name = r.metadata_string(keep_metadata)?;
        let source = r.metadata_string(keep_metadata)?;
        let span_start = r.usize()?;
        let base_psi_len = r.usize()?;
        let dep_positions = r.vec(Reader::usize)?;
        let extension = r.vec(get_binding)?;
        let sealed = r.vec(get_sealed)?;
        let export_proofs = r.vec(get_sealed)?;
        let export_proofs_captured = r.bool()?;
        let opened_deps = r.vec(get_sealed)?;
        let glued_deps = r.metadata_vec(keep_metadata, Reader::usize)?;
        let events = r.vec(get_event)?;
        let imports = r.metadata_vec(keep_metadata, |r| get_import_use(r, keep_metadata))?.into();
        let static_fingerprint = r.metadata_bytes(keep_metadata)?;
        // A legacy record has no evidence, distinct from a tracked generator
        // that read nothing.
        let generator_reads = if has_reads {
            r.option(|r| get_generator_reads(r, keep_metadata))?.filter(|_| keep_metadata).map(std::sync::Arc::new)
        } else {
            None
        };
        Ok(crate::decl_record::DeclRecord {
            replayed: false,
            replay_ordinal: None,
            module,
            item_name,
            source,
            span_start,
            base_psi_len,
            dep_positions,
            extension,
            sealed,
            export_proofs,
            export_proofs_captured,
            opened_deps,
            glued_deps,
            events,
            static_fingerprint,
            generator_reads,
            imports,
            warnings: Vec::new(),
        })
    })?;
    r.finish()?;
    Ok(records)
}

/// Encode a slice of module [`Scope`]s (for persisted SCC bundles).
pub fn encode_scopes(scopes: &[Scope]) -> Vec<u8> {
    let mut w = Writer::default();
    w.bytes.extend_from_slice(SCOPES_MAGIC);
    w.vec(scopes, put_scope);
    w.bytes
}

/// Decode module [`Scope`]s encoded by [`encode_scopes`].
pub fn decode_scopes(
    bytes: &[u8],
    limits: ModuleImageLimits,
) -> Result<Vec<Scope>, ModuleImageDecodeError> {
    let mut r = Reader::new(bytes, limits)?;
    if r.take(SCOPES_MAGIC.len())? != SCOPES_MAGIC {
        return Err(ModuleImageDecodeError::UnsupportedFormat);
    }
    let scopes = r.vec(get_scope)?;
    r.finish()?;
    Ok(scopes)
}

pub(crate) fn encode_delta(delta: &ModuleDelta) -> Vec<u8> {
    encode_delta_counted(delta).0
}

/// The image bytes and the syntax-node count the reader will charge for
/// them — the number a publisher compares against `max_nodes` before writing
/// an image the reader would only decode up to the budget and refuse.
/// The syntax nodes `ty` costs in an image, counted by the writer itself so
/// the number is the one the decode budget charges: its distinct subterms,
/// each repeat one more ([`Share`]). For `HEATHER_IMAGE_ATTRIBUTION`
/// (`emission_walk::tally_decl`).
pub(crate) fn type_image_nodes(ty: &Type) -> u64 {
    let mut w = Writer::default();
    put_type(&mut w, ty);
    w.nodes
}

/// [`type_image_nodes`] for a term.
pub(crate) fn term_image_nodes(t: &Term) -> u64 {
    let mut w = Writer::default();
    put_term(&mut w, t);
    w.nodes
}

pub(crate) fn encode_delta_counted(delta: &ModuleDelta) -> (Vec<u8>, u64) {
    let mut w = Writer::default();
    encode_delta_into(&mut w, delta, MAGIC);
    (w.bytes, w.nodes)
}

pub(crate) fn encode_delta_interface(delta: &ModuleDelta) -> Vec<u8> {
    let mut w = Writer { interface: true, ..Writer::default() };
    encode_delta_into(&mut w, delta, INTERFACE_MAGIC);
    w.bytes
}

fn encode_delta_into(w: &mut Writer, delta: &ModuleDelta, magic: &[u8; 8]) {
    w.bytes.extend_from_slice(magic);
    w.string(&delta.module);
    w.len(delta.dependencies.ordered_interface_hashes().len());
    for hash in delta.dependencies.ordered_interface_hashes() { w.bytes.extend_from_slice(hash); }
    w.len(delta.dependency_psi.bindings.len());
    w.vec(&delta.extension, put_binding); put_scope(w, &delta.scope); w.vec(&delta.events, put_event);
    // The declaration slices (`docs/infrastructure/declaration-slice-replay-design.md` §3):
    // the semantic image only, never the interface projection, since a
    // slice's text is not something a dependent observes.
    if !w.interface {
        w.vec(&delta.items, put_slice);
        w.option(delta.scope_at_entry.as_ref(), put_scope);
        // Sealed proofs (`issues/theorem-witness-unfolding.md`): the
        // semantic image only, like the slices. A dependent observes a proof
        // by opening it and records the copy it opened, so leaving proofs out
        // of the interface is what keeps a proof edit from invalidating
        // every dependent.
        w.vec(&delta.sealed, put_sealed);
        w.vec(&delta.opened_dependencies, put_sealed);
        w.vec(&delta.export_proofs, put_sealed);
    }
}

fn put_sealed(w: &mut Writer, (at, proof): &(usize, Rc<SealedProof>)) {
    w.usize(*at);
    match ImageProof::of(proof) {
        // Kept as its encoding: written back as it was read, unloaded.
        Some(image) => {
            w.bytes.extend_from_slice(&image.bytes);
            w.nodes += image.nodes;
        }
        // Its own sharing scope: the bytes are kept and decoded apart from
        // the image ([`ImageProof::load`]), so they may not refer outside.
        None => {
            std::mem::swap(&mut w.share, &mut w.sealed_share);
            w.share.clear();
            put_term(w, proof.term());
            std::mem::swap(&mut w.share, &mut w.sealed_share);
        }
    }
}

/// Zero-allocation structural validator for an encoded [`Term`] in a sealed
/// proof: checks every tag, depth/node/sequence budget, and `SHARED` index
/// identically to [`get_term`] without building or dropping `Rc<Term>`/`Rc<Type>`
/// trees.
fn skip_level(r: &mut Reader<'_>) -> Result<(), ModuleImageDecodeError> {
    r.node(|r| match r.byte()? {
        tag::LEVEL_NF => {
            match r.byte()? {
                0 => {}
                1 => { r.take(8)?; }
                tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "level constant", tag }),
            }
            let len = r.len()?;
            let bytes = len.checked_mul(12).ok_or(ModuleImageDecodeError::Truncated)?;
            r.take(bytes)?;
            Ok(())
        }
        tag::LEVEL_OMEGA => Ok(()),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "level", tag }),
    })
}

fn skip_numeral(r: &mut Reader<'_>) -> Result<(), ModuleImageDecodeError> {
    let len = r.len()?;
    let bytes = len.checked_mul(8).ok_or(ModuleImageDecodeError::Truncated)?;
    r.take(bytes)?;
    Ok(())
}

// The wire spelling of each global is a fixed-width word. Collect
// its offset once during validation. A de Bruijn index may depend on
// binders inside the proof, so leave such proofs to the scoped mover.
fn skip_global(r: &mut Reader<'_>) -> Result<(), ModuleImageDecodeError> {
    let offset = u32::try_from(r.at - r.proof_start);
    let var = GlobalVar::from_key(r.u32()?);
    match (&mut r.proof_constants, offset) {
        (Some(slots), Ok(at)) if var.is_const() => slots.push(at),
        _ => r.proof_constants = None,
    }
    Ok(())
}

fn skip_base(r: &mut Reader<'_>) -> Result<(), ModuleImageDecodeError> {
    match r.byte()? {
        tag::BASE_NIL => Ok(()),
        tag::BASE_VAR => skip_global(r),
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "context base", tag }),
    }
}

fn skip_ctx(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    skip_base(r)?;
    let len = r.len()?;
    for _ in 0..len {
        skip_type(r, terms, types)?;
        skip_level(r)?;
    }
    Ok(())
}

fn skip_subst(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    match r.byte()? {
        tag::TAIL_EMPTY => {}
        tag::TAIL_WK => { r.take(4)?; skip_global(r)?; }
        tag => return Err(ModuleImageDecodeError::InvalidTag { sort: "substitution tail", tag }),
    }
    let len = r.len()?;
    for _ in 0..len {
        skip_term(r, terms, types)?;
    }
    Ok(())
}

fn skip_iwf_sig(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    skip_level(r)?; skip_level(r)?;
    skip_type(r, terms, types)?; skip_type(r, terms, types)?;
    skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
}

fn skip_m_sig(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    skip_level(r)?; skip_level(r)?; skip_level(r)?;
    skip_type(r, terms, types)?; skip_type(r, terms, types)?; skip_type(r, terms, types)?;
    skip_term(r, terms, types)
}

fn skip_type(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    if let Some(at) = r.shared()? {
        return if at < *types as usize {
            Ok(())
        } else {
            Err(ModuleImageDecodeError::InvalidStructure("shared type index"))
        };
    }
    r.node(|r| match r.byte()? {
        0 => Ok(()),
        1 | 9 | 12 | 13 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)
        }
        2 | 7 | 10 | 11 => skip_level(r),
        3 => { r.take(4)?; skip_level(r)?; skip_type(r, terms, types) }
        4 => { skip_level(r)?; skip_term(r, terms, types) }
        5 | 6 => {
            skip_level(r)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        8 | 18 => { skip_level(r)?; skip_type(r, terms, types) }
        14 | 16 => { skip_level(r)?; skip_type(r, terms, types)?; skip_term(r, terms, types) }
        15 => skip_term(r, terms, types),
        17 => { skip_global(r)?; skip_subst(r, terms, types) }
        19 => {
            skip_ctx(r, terms, types)?; skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)
        }
        20 => { skip_ctx(r, terms, types)?; skip_level(r) }
        21 => { skip_ctx(r, terms, types)?; skip_type(r, terms, types)?; skip_level(r) }
        22 => { skip_level(r)?; skip_term(r, terms, types)?; skip_type(r, terms, types) }
        23 => { skip_iwf_sig(r, terms, types)?; skip_term(r, terms, types) }
        24 => { skip_m_sig(r, terms, types)?; skip_term(r, terms, types) }
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "type", tag }),
    })?;
    *types += 1;
    Ok(())
}

fn skip_term(r: &mut Reader<'_>, terms: &mut u32, types: &mut u32) -> Result<(), ModuleImageDecodeError> {
    if let Some(at) = r.shared()? {
        return if at < *terms as usize {
            Ok(())
        } else {
            Err(ModuleImageDecodeError::InvalidStructure("shared term index"))
        };
    }
    r.node(|r| match r.byte()? {
        0 => { r.take(4)?; Ok(()) }
        1 | 16 => Ok(()),
        2 | 8 | 11 | 12 => {
            skip_level(r)?; skip_level(r)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        3 | 6 | 9 | 10 | 29 => skip_level(r),
        4 | 5 => {
            skip_level(r)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        7 | 43 | 72 => { skip_level(r)?; skip_term(r, terms, types) }
        13 | 15 | 68 => { skip_level(r)?; skip_term(r, terms, types)?; skip_term(r, terms, types) }
        14 | 17 | 48 | 57 | 58 | 60 | 61 => skip_term(r, terms, types),
        18 | 36 => {
            skip_level(r)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        19 | 21 | 22 => { skip_level(r)?; skip_type(r, terms, types)?; skip_term(r, terms, types) }
        20 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_term(r, terms, types)?;
            skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        24 | 30 | 38 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_term(r, terms, types)
        }
        25 | 26 | 34 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        27 | 28 | 31 | 32 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)
        }
        33 => {
            skip_level(r)?; skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        35 => {
            skip_level(r)?; skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        37 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_term(r, terms, types)?;
            skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        39 => {
            skip_term(r, terms, types)?;
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)
        }
        40 => { r.take(4)?; skip_level(r)?; skip_term(r, terms, types) }
        41 => {
            skip_term(r, terms, types)?;
            let len = r.len()?;
            for _ in 0..len { skip_level(r)?; }
            Ok(())
        }
        42 => { skip_global(r)?; skip_subst(r, terms, types) }
        44 => { skip_term(r, terms, types)?; skip_ctx(r, terms, types) }
        45 => { skip_ctx(r, terms, types)?; skip_level(r)?; skip_level(r)?; skip_term(r, terms, types) }
        46 => { skip_term(r, terms, types)?; skip_type(r, terms, types) }
        47 => skip_type(r, terms, types),
        49 => {
            skip_level(r)?; skip_level(r)?; skip_ctx(r, terms, types)?;
            skip_type(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        50 => {
            skip_level(r)?; skip_level(r)?; skip_ctx(r, terms, types)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        51 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            for _ in 0..66 { skip_term(r, terms, types)?; }
            skip_level(r)?; skip_ctx(r, terms, types)?; skip_term(r, terms, types)
        }
        52 => {
            skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            for _ in 0..66 { skip_term(r, terms, types)?; }
            skip_level(r)?; skip_ctx(r, terms, types)?;
            skip_type(r, terms, types)?; skip_term(r, terms, types)
        }
        53 => skip_numeral(r),
        54 => { skip_type(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types) }
        55 | 56 => { skip_type(r, terms, types)?; skip_term(r, terms, types) }
        59 | 62 => { skip_term(r, terms, types)?; skip_term(r, terms, types) }
        63 => { skip_iwf_sig(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types) }
        64 => {
            skip_level(r)?; skip_level(r)?; skip_level(r)?;
            skip_type(r, terms, types)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)?;
            skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        65 => {
            skip_m_sig(r, terms, types)?; skip_level(r)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types)
        }
        66 => { skip_m_sig(r, terms, types)?; skip_term(r, terms, types)?; skip_term(r, terms, types) }
        67 => {
            skip_level(r)?; skip_level(r)?; skip_level(r)?;
            for _ in 0..5 { skip_term(r, terms, types)?; }
            Ok(())
        }
        69 => {
            skip_level(r)?; skip_level(r)?;
            for _ in 0..6 { skip_term(r, terms, types)?; }
            Ok(())
        }
        70 => {
            skip_level(r)?; skip_type(r, terms, types)?;
            skip_term(r, terms, types)?; skip_term(r, terms, types)?;
            r.take(12)?;
            Ok(())
        }
        71 => {
            skip_level(r)?; skip_type(r, terms, types)?;
            let n = r.len()?;
            if n == 0 {
                return Err(ModuleImageDecodeError::InvalidTag { sort: "term", tag: 71 });
            }
            for _ in 0..n { skip_term(r, terms, types)?; }
            Ok(())
        }
        tag => Err(ModuleImageDecodeError::InvalidTag { sort: "term", tag }),
    })?;
    *terms += 1;
    Ok(())
}

/// A sealed proof as an image encodes it, kept unloaded
/// (`issues/sealed-proof-memory.md`). The encoding is validated in place
/// without allocating syntax trees, so a warm run holds each kept proof only
/// as its encoded bytes until something opens it.
fn get_sealed(r: &mut Reader<'_>) -> Result<(usize, Rc<SealedProof>), ModuleImageDecodeError> {
    let at = r.usize()?;
    let (start, budget) = (r.at, r.nodes_left);
    let (mut terms, mut types) = (0u32, 0u32);
    r.proof_start = start;
    r.proof_constants = Some(Vec::new());
    skip_term(r, &mut terms, &mut types)?;
    let image = ImageProof {
        bytes: r.bytes[start..r.at].into(), nodes: budget - r.nodes_left, limits: r.limits,
        constants: r.proof_constants.take().map(Vec::into_boxed_slice),
    };
    Ok((at, Rc::new(SealedProof::lazy(image))))
}

/// The [`ProofSource`] of a sealed proof read from an image: the bytes of
/// its term exactly as [`put_term`] wrote them, which decoded once already
/// when the image was read.
pub(crate) struct ImageProof {
    constants: Option<Box<[u32]>>,
    bytes: Box<[u8]>,
    /// The reader's node charge for the term, so re-writing the bytes keeps
    /// the writer's count the one a reader of the new image pays.
    nodes: u64,
    limits: ModuleImageLimits,
}

impl ImageProof {
    /// Rewrite only the constant words in a validated proof. No other
    /// bytes change, so sharing indices, depths and node charges survive.
    /// None selects scoped relocation. A missing counterpart is an error,
    /// including when no client will ever open the proof.
    pub(crate) fn relocate_constants(
        proof: &Rc<SealedProof>, mut map: impl FnMut(usize) -> Option<usize>,
    ) -> Option<Result<Rc<SealedProof>, ()>> {
        let image = Self::of(proof)?;
        let offsets = image.constants.as_ref()?;
        let mut changed = None;
        for &at in offsets.iter() {
            let at = at as usize;
            let key = u32::from_le_bytes(image.bytes[at..at + 4].try_into().unwrap());
            let from = GlobalVar::from_key(key).as_const().expect("constant recorded by skip_global");
            let Some(to) = map(from as usize).filter(|&p| p < 1 << 31) else {
                return Some(Err(()));
            };
            if to != from as usize {
                let bytes = changed.get_or_insert_with(|| image.bytes.clone());
                bytes[at..at + 4].copy_from_slice(&GlobalVar::constant(to as u32).key().to_le_bytes());
            }
        }
        Some(Ok(match changed {
            None => Rc::clone(proof),
            Some(bytes) => Rc::new(SealedProof::lazy(Self {
                bytes, constants: image.constants.clone(), nodes: image.nodes, limits: image.limits,
            })),
        }))
    }

    pub(crate) fn of(proof: &SealedProof) -> Option<&ImageProof> {
        proof.source()?.as_any().downcast_ref()
    }
}

impl ProofSource for ImageProof {
    fn load(&self) -> Term {
        decode_on_own_stack(&self.limits, || {
            let mut r = Reader::new(&self.bytes, self.limits)?;
            let term = get_term(&mut r)?;
            r.finish()?;
            Ok(term)
        })
        .expect("a sealed proof decodes as it did when its image was read")
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

/// Two sealed proofs are the same proof: one allocation, the same encoding,
/// or equal terms. A proof kept as its encoding is compared as one — the
/// other side is encoded, never this side decoded — so asking whether an
/// unopened dependency proof changed leaves it unloaded. The encoding is
/// faithful and canonical ([`Share`]), so equal bytes are equal terms and
/// equal terms equal bytes.
pub(crate) fn same_proof(a: &Rc<SealedProof>, b: &Rc<SealedProof>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    let encoded = |t: &Term| {
        let mut w = Writer::default();
        put_term(&mut w, t);
        w.bytes
    };
    match (ImageProof::of(a), ImageProof::of(b)) {
        (Some(x), Some(y)) => x.bytes == y.bytes,
        (Some(x), None) => *x.bytes == *encoded(b.term()),
        (None, Some(y)) => *encoded(a.term()) == *y.bytes,
        (None, None) => a.term() == b.term(),
    }
}

fn put_slice(w: &mut Writer, slice: &crate::module_delta::ItemSlice) {
    w.string(&slice.source);
    w.usize(slice.start);
    for range in [&slice.psi, &slice.events, &slice.warnings] {
        w.usize(range.start);
        w.usize(range.end);
    }
    w.vec(&slice.unsealed, |w, at| w.usize(*at));
    w.vec(&slice.glued, |w, at| w.usize(*at));
}

fn get_slice(r: &mut Reader<'_>) -> Result<crate::module_delta::ItemSlice, ModuleImageDecodeError> {
    let source = r.string()?;
    let start = r.usize()?;
    let mut ranges = [0..0, 0..0, 0..0];
    for range in &mut ranges {
        let (a, b) = (r.usize()?, r.usize()?);
        if a > b {
            return Err(ModuleImageDecodeError::InvalidStructure("a slice range is reversed"));
        }
        *range = a..b;
    }
    let [psi, events, warnings] = ranges;
    let unsealed = r.vec(|r| r.usize())?;
    let glued = r.vec(|r| r.usize())?;
    Ok(crate::module_delta::ItemSlice { source, start, psi, events, warnings, unsealed, glued })
}

/// The stack one nesting level of decoding stands on, at most. `node` is the
/// only recursion the decoder has, so a thread with `max_depth` of these
/// (plus [`DECODE_BASE_BYTES`]) answers `DepthBudget` before it can overflow.
/// Measured by `every_nesting_level_fits_the_decoders_frame_bound` in
/// `crates/elab/tests/slice_replay.rs`, which fails when a level outgrows it;
/// the deepest shape today is a surface block's `let`, at about 2.5 KiB.
/// A kernel term level was 16 KiB until its children were decoded through
/// [`term_rc`]/[`type_rc`], out of line, so that the one large match holds
/// pointers rather than every arm's decoded fields.
const DECODE_FRAME_BYTES: usize = 4 << 10;

/// The decoder's frames outside any node (the envelope, an event, a
/// declaration) and the thread's own start.
const DECODE_BASE_BYTES: usize = 1 << 20;

const DEFAULT_DECODE_STACK: usize = 2048 * DECODE_FRAME_BYTES + DECODE_BASE_BYTES;

struct DecodeWorker {
    tx: std::sync::mpsc::SyncSender<Box<dyn FnOnce() + Send>>,
}

impl DecodeWorker {
    fn new(stack: usize) -> Result<Self, ModuleImageDecodeError> {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Box<dyn FnOnce() + Send>>(0);
        std::thread::Builder::new()
            .name("module-image-worker".into())
            .stack_size(stack)
            .spawn(move || {
                while let Ok(job) = rx.recv() {
                    job();
                }
            })
            .map_err(|_| ModuleImageDecodeError::NoStack)?;
        Ok(Self { tx })
    }

    fn run<T: Send + 'static>(&self, f: impl FnOnce() -> T + Send + 'static) -> Result<T, ModuleImageDecodeError> {
        let (res_tx, res_rx) = std::sync::mpsc::sync_channel(1);
        let job: Box<dyn FnOnce() + Send> = Box::new(move || {
            let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
            let _ = res_tx.send(out);
        });
        self.tx.send(job).map_err(|_| ModuleImageDecodeError::NoStack)?;
        match res_rx.recv().map_err(|_| ModuleImageDecodeError::NoStack)? {
            Ok(val) => Ok(val),
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }
}

thread_local! {
    static DECODE_WORKER: std::cell::RefCell<Option<DecodeWorker>> = const { std::cell::RefCell::new(None) };
    /// Set on threads spawned with at least [`DECODE_THREAD_STACK`] bytes of
    /// stack so `.hmi` decoding runs inline on the caller's own thread and
    /// allocator heap instead of bouncing through [`DECODE_WORKER`].
    static HAS_DECODE_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Stack size (16 MiB) for threads that decode module images inline without
/// hopping onto [`DECODE_WORKER`].
pub const DECODE_THREAD_STACK: usize = 16 * 1024 * 1024;

/// Mark the current thread as having at least [`DECODE_THREAD_STACK`] bytes of
/// stack so module-image decoding runs inline on this thread.
pub fn mark_thread_has_decode_stack() {
    HAS_DECODE_STACK.with(|c| c.set(true));
}

/// Run `f` on a thread with [`DECODE_THREAD_STACK`] bytes of stack, allowing
/// module-image decoding to run inline on that thread (avoiding cross-thread
/// allocator retention in [`DECODE_WORKER`]).
pub fn run_on_decode_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("heather-main".into())
            .stack_size(DECODE_THREAD_STACK)
            .spawn_scoped(scope, move || {
                mark_thread_has_decode_stack();
                f()
            })
            .expect("spawn thread with decode stack")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

pub(crate) fn clear_decode_worker() {
    DECODE_WORKER.with(|cell| {
        *cell.borrow_mut() = None;
    });
}

fn run_on_decode_worker<T: Send + 'static>(
    limits: &ModuleImageLimits,
    f: impl FnOnce() -> Result<T, ModuleImageDecodeError> + Send + 'static,
) -> Result<T, ModuleImageDecodeError> {
    let stack = (limits.max_depth as usize)
        .saturating_mul(DECODE_FRAME_BYTES)
        .saturating_add(DECODE_BASE_BYTES);
    if stack <= DEFAULT_DECODE_STACK {
        if HAS_DECODE_STACK.with(|c| c.get()) || cfg!(target_family = "wasm") {
            return f();
        }
        return DECODE_WORKER.with(|cell| {
            let mut slot = cell.borrow_mut();
            if slot.is_none() {
                *slot = Some(DecodeWorker::new(DEFAULT_DECODE_STACK)?);
            }
            slot.as_ref().expect("worker").run(f)?
        });
    }
    decode_on_own_stack(limits, f)
}

/// Run a decode on a thread whose stack is sized from `limits.max_depth`, so
/// the depth budget holds whatever stack the caller has: the main thread's
/// 8 MiB, a spawned thread's 2 MiB default, or a test runner's
/// (issues/module-image-decode-depth-vs-stack.md).
///
/// WebAssembly has no threads to spawn (`crates/web`): there a decode within
/// the default depth runs on the caller's stack, which the module links at
/// 16 MiB (`scripts/web-build`), and a deeper budget is refused.
fn decode_on_own_stack<T: Send>(
    limits: &ModuleImageLimits,
    decode: impl FnOnce() -> Result<T, ModuleImageDecodeError> + Send,
) -> Result<T, ModuleImageDecodeError> {
    let stack = (limits.max_depth as usize)
        .saturating_mul(DECODE_FRAME_BYTES)
        .saturating_add(DECODE_BASE_BYTES);
    if cfg!(target_family = "wasm") {
        return if stack <= DEFAULT_DECODE_STACK { decode() } else { Err(ModuleImageDecodeError::NoStack) };
    }
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("module-image".into())
            .stack_size(stack)
            .spawn_scoped(scope, decode)
            .map_err(|_| ModuleImageDecodeError::NoStack)?
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

pub(crate) fn decode_delta(
    bytes: &[u8],
    dependency_psi: GlobalCtx,
    limits: ModuleImageLimits,
) -> Result<ModuleDelta, ModuleImageDecodeError> {
    let stack = (limits.max_depth as usize)
        .saturating_mul(DECODE_FRAME_BYTES)
        .saturating_add(DECODE_BASE_BYTES);
    if stack <= DEFAULT_DECODE_STACK && HAS_DECODE_STACK.with(|c| c.get()) {
        return decode_delta_here(bytes, dependency_psi, limits);
    }
    decode_on_own_stack(&limits, || decode_delta_here(bytes, dependency_psi, limits))
}

pub(crate) fn decode_delta_slice(
    bytes: Vec<u8>,
    range: std::ops::Range<usize>,
    dependency_psi: GlobalCtx,
    limits: ModuleImageLimits,
) -> (Vec<u8>, Result<ModuleDelta, ModuleImageDecodeError>) {
    match run_on_decode_worker(&limits, move || {
        let res = decode_delta_here(&bytes[range], dependency_psi, limits);
        Ok((bytes, res))
    }) {
        Ok(pair) => pair,
        Err(e) => (Vec::new(), Err(e)),
    }
}

fn decode_delta_here(
    bytes: &[u8],
    dependency_psi: GlobalCtx,
    limits: ModuleImageLimits,
) -> Result<ModuleDelta, ModuleImageDecodeError> {
    let mut r = Reader::new(bytes, limits)?;
    if r.take(MAGIC.len())? != MAGIC { return Err(ModuleImageDecodeError::UnsupportedFormat); }
    let module = r.string()?;
    let hash_count = r.len()?;
    if hash_count > r.bytes.len().saturating_sub(r.at) / 32 {
        return Err(ModuleImageDecodeError::Truncated);
    }
    let mut hashes = Vec::with_capacity(hash_count);
    for _ in 0..hash_count { hashes.push(r.take(32)?.try_into().unwrap()); }
    let expected = r.len()?;
    let actual = dependency_psi.bindings.len();
    if expected != actual {
        return Err(ModuleImageDecodeError::DependencyPrefixLength { expected, actual });
    }
    let extension = r.vec(get_binding)?;
    let scope = get_scope(&mut r)?;
    let events = r.vec(get_event)?;
    let items = r.vec(get_slice)?;
    let scope_at_entry = r.option(get_scope)?;
    let sealed = r.vec(get_sealed)?;
    let opened_dependencies = r.vec(get_sealed)?;
    let export_proofs = r.vec(get_sealed)?;
    r.finish()?;
    // A sealed proof sits beside a theorem of the extension, in order; an
    // opened dependency proof inside the prefix it was opened from.
    let theorem = |k: usize| matches!(extension.get(k), Some(GlobalBinding::Tm { body: None, .. }));
    if sealed.windows(2).any(|w| w[0].0 >= w[1].0) || sealed.iter().any(|(k, _)| !theorem(*k)) {
        return Err(ModuleImageDecodeError::InvalidStructure("a sealed proof is not beside a theorem"));
    }
    if export_proofs.windows(2).any(|w| w[0].0 >= w[1].0) || export_proofs.iter().any(|(k, _)| !theorem(*k)) {
        return Err(ModuleImageDecodeError::InvalidStructure("an export proof is not beside a theorem"));
    }
    if opened_dependencies.windows(2).any(|w| w[0].0 >= w[1].0)
        || opened_dependencies.iter().any(|(i, _)| *i >= actual)
    {
        return Err(ModuleImageDecodeError::InvalidStructure("an opened proof is outside the dependency prefix"));
    }
    if scope.module != module {
        return Err(ModuleImageDecodeError::InvalidStructure("module and scope names disagree"));
    }
    // Slices partition the extension and the events in order; the warning
    // ranges are checked by whoever decodes the warnings beside this image.
    let (mut psi_at, mut events_at) = (0, 0);
    for slice in &items {
        if slice.psi.start != psi_at || slice.events.start != events_at {
            return Err(ModuleImageDecodeError::InvalidStructure("slices do not partition the delta"));
        }
        psi_at = slice.psi.end;
        events_at = slice.events.end;
    }
    if !items.is_empty() && (psi_at != extension.len() || events_at != events.len()) {
        return Err(ModuleImageDecodeError::InvalidStructure("slices do not cover the delta"));
    }
    let delta = ModuleDelta {
        module, dependencies: ModuleDependencyIdentity::new(hashes), dependency_psi,
        extension, sealed, export_proofs, opened_dependencies, scope, events,
        items,
        warnings: Vec::new(),
        scope_at_entry,
    };
    validate_delta(&delta)?;
    Ok(delta)
}

/// Decoder/encoder stack-frame checks invoked by integration tests
/// (`crates/elab/tests/slice_replay.rs`) so they measure `heather-elab-lib`'s
/// optimized (`opt-level = 3`) frames rather than `heather-elab-unit`'s
/// unoptimized dev frames.
#[doc(hidden)]
pub mod stack_checks {
    use super::*;

    /// Deep spines through each recursive path of the decoder, for the stack
    /// checks below. Each returns the spine's image and its depth in nodes.
    mod deep {
        use super::*;

        fn sp() -> Span { Span { start: 0, end: 0 } }
        fn var() -> Expr { Expr { kind: ExprKind::Var("x".into()), span: sp() } }

        fn terms(levels: u32, per: u32, wrap: impl Fn(Term) -> Term) -> (Vec<u8>, u32) {
            let mut t = Term::Zero;
            for _ in 0..levels / per { t = wrap(t); }
            let mut w = Writer::default();
            put_term(&mut w, &t);
            (w.bytes, levels / per * per + 1)
        }

        fn exprs(levels: u32, per: u32, wrap: impl Fn(Expr) -> Expr) -> (Vec<u8>, u32) {
            let mut e = var();
            for _ in 0..levels / per { e = wrap(e); }
            let mut w = Writer::default();
            put_expr(&mut w, &e);
            (w.bytes, levels / per * per + 1)
        }

        pub(super) type Decode = fn(&mut Reader<'_>) -> Result<(), ModuleImageDecodeError>;

        /// Every spine at about `levels` nodes deep: its name, image, depth
        /// and the decoder for its root sort.
        pub(super) fn spines(levels: u32) -> Vec<(&'static str, Vec<u8>, u32, Decode)> {
            let term: Decode = |r| get_term(r).map(drop);
            let expr: Decode = |r| get_expr(r).map(drop);
            let (block, block_depth) = exprs(levels, 1, |e| Expr { kind: ExprKind::Block(Box::new(Block {
                stmts: vec![Stmt::Let { name: "x".into(), ty: None, expr: e, span: sp(), opaque: false }],
                result: Box::new(var()), ons: vec![], span: sp() })), span: sp() });
            let (arm, arm_depth) = exprs(levels, 1, |e| Expr { kind: ExprKind::Match {
                form: MatchForm::Match, generated: false, scrut: Box::new(var()), eqbind: None, motive: None,
                arms: vec![Arm { ctor: "C".into(), default: false, binders: vec![], body: e, span: sp() }], test: None }, span: sp() });
            let (arg, arg_depth) = exprs(levels, 1, |e| Expr { kind: ExprKind::App {
                head: Box::new(var()), args: vec![e], named: vec![], explicit: false, goal_oriented: false }, span: sp() });
            let (ty, ty_depth) = exprs(levels, 2, |e| Expr {
                kind: ExprKind::TyLit(Box::new(Ty { kind: TyKind::OfExpr(Box::new(e)), span: sp() })), span: sp() });
            let (succ, succ_depth) = terms(levels, 1, |t| Term::Succ(Rc::new(t)));
            let (fun, fun_depth) = terms(levels, 1, |t| Term::AppAt { fun: Rc::new(t), arg: Rc::new(Term::Zero) });
            let (subst, subst_depth) = terms(levels, 1, |t| Term::GlobalTm { var: GlobalVar::index(0), subst: LocalSubst {
                tail: SubstTail::Wk { len: 0, ctx_var: GlobalVar::index(0) }, terms: vec![Rc::new(t)] } });
            let (el, el_depth) = terms(levels, 2, |t| Term::BoxTy(Rc::new(Type::El { level: Level::Zero, tm: Rc::new(t) })));
            vec![
                ("term succ", succ, succ_depth, term),
                ("term application head", fun, fun_depth, term),
                ("term substitution", subst, subst_depth, term),
                ("type through term", el, el_depth, term),
                ("block let", block, block_depth, expr),
                ("match arm", arm, arm_depth, expr),
                ("call argument", arg, arg_depth, expr),
                ("type through expression", ty, ty_depth, expr),
            ]
        }
    }

    /// Run `f` where a frame past the bound fails an assertion rather than
    /// the process.
    fn on_large_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
        std::thread::Builder::new().stack_size(256 << 20).spawn(f).unwrap().join().unwrap()
    }

    pub fn check_every_nesting_level_fits_frame_bound() {
        #[cfg(debug_assertions)]
        on_large_stack(|| {
            for (name, bytes, depth, decode) in deep::spines(ModuleImageLimits::default().max_depth - 1) {
                let mut r = Reader::new(&bytes, ModuleImageLimits::default()).unwrap();
                r.low_water = usize::MAX;
                let top = 0_u8;
                let top = std::hint::black_box(&top) as *const u8 as usize;
                decode(&mut r).unwrap();
                let per_level = (top - r.low_water) / depth as usize;
                r.finish().unwrap();
                assert!(
                    per_level <= DECODE_FRAME_BYTES,
                    "a {name} level decodes on {per_level} bytes of stack, past DECODE_FRAME_BYTES ({DECODE_FRAME_BYTES})"
                );
            }
        });
    }

    pub fn check_depth_budget_holds_on_small_callers_stack() {
        let limits = ModuleImageLimits::default();
        let (at_budget, over_budget) = on_large_stack(move || (deep::spines(limits.max_depth - 1), deep::spines(limits.max_depth + 2)));
        // A quarter of a megabyte: far below what any spine needs natively.
        std::thread::Builder::new().stack_size(256 << 10).spawn(move || {
            for (name, bytes, depth, decode) in at_budget {
                assert!(depth <= limits.max_depth, "{name}");
                decode_on_own_stack(&limits, || {
                    let mut r = Reader::new(&bytes, limits)?;
                    decode(&mut r)?;
                    r.finish()
                }).unwrap_or_else(|e| panic!("{name} at depth {depth}: {e}"));
            }
            for (name, bytes, depth, decode) in over_budget {
                assert!(depth > limits.max_depth, "{name}");
                let refused = decode_on_own_stack(&limits, || decode(&mut Reader::new(&bytes, limits)?));
                assert_eq!(refused, Err(ModuleImageDecodeError::DepthBudget), "{name}");
            }
        }).unwrap().join().unwrap();
    }

    pub fn check_depth_budget_encodes_on_half_main_stack() {
        let limits = ModuleImageLimits::default();
        std::thread::Builder::new().stack_size(4 << 20).spawn(move || {
            assert!(!deep::spines(limits.max_depth - 1).is_empty());
        }).unwrap().join().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Elaborator;

    #[test]
    fn sealed_constant_relocation_preserves_sharing_and_laziness() {
        fn image(term: Term) -> Rc<SealedProof> {
            let mut w = Writer::default();
            put_sealed(&mut w, &(0, Rc::new(SealedProof::new(Rc::new(term)))));
            let mut r = Reader::new(&w.bytes, ModuleImageLimits::default()).unwrap();
            let (_, proof) = get_sealed(&mut r).unwrap();
            r.finish().unwrap();
            proof
        }
        // Exercise all four global reference sites, including one in a
        // shared subtree and a substitution length that must stay fixed.
        let example = |g: GlobalVar| {
            let arg = Rc::new(Term::BoxTy(Rc::new(Type::GlobalTy {
                var: GlobalVar::constant(2),
                subst: Box::new(LocalSubst { tail: SubstTail::Empty, terms: vec![] }),
            })));
            Term::CtxApp {
                ctx: LocalCtx::ctx_var(GlobalVar::constant(1)),
                fun: Rc::new(Term::GlobalTm {
                    var: g,
                    subst: LocalSubst {
                        tail: SubstTail::Wk { len: 7, ctx_var: GlobalVar::constant(3) },
                        terms: vec![arg.clone(), arg],
                    },
                }),
            }
        };
        let original = example(GlobalVar::constant(0));
        let proof = image(original.clone());
        let same = ImageProof::relocate_constants(&proof, Some).unwrap().unwrap();
        assert!(Rc::ptr_eq(&proof, &same));
        for omitted in 0..4 {
            assert!(ImageProof::relocate_constants(&proof, |a| (a != omitted).then_some(a)).unwrap().is_err());
        }
        let moved = ImageProof::relocate_constants(&proof, |a| Some(a + 5)).unwrap().unwrap();
        let back = ImageProof::relocate_constants(&moved, |a| a.checked_sub(5)).unwrap().unwrap();
        assert!(same_proof(&back, &proof));
        assert!(proof.loaded().is_none() && moved.loaded().is_none() && back.loaded().is_none());
        let expected = original.reindex_global(&mut |r| {
            use heather_kernel::term::GlobalRef;
            match r { GlobalRef::Const(a) => Some(GlobalRef::Const(a + 5)), _ => None }
        }).unwrap();
        assert_eq!(moved.term().as_ref(), &expected);
        let scoped = image(example(GlobalVar::index(0)));
        assert!(ImageProof::relocate_constants(&scoped, Some).is_none());
    }

    #[test]
    fn declaration_import_uses_round_trip_and_replay_with_fresh_deduplication() {
        use crate::import_usage::ImportUsage;
        let mut usage = ImportUsage::default();
        usage.record_name("origin", Some("via"), "name", "v::name",
            Some(("via", "name")), Some("via"), true);
        usage.record_name("bare", None, "x", "x", None, None, false);
        usage.record_instance("i", "global", "class", false);
        usage.record_evidence("e", "lemma", "relation", true);
        usage.record_designation("d", "symbol", "carrier", "op", false);
        usage.record_registered("r", "global", "ty", true);
        usage.record_feature("f", "feature", false);
        let original: Vec<_> = usage.drain().collect();
        let mut w = Writer::default();
        w.vec(&original, put_import_use);
        let mut r = Reader::new(&w.bytes, ModuleImageLimits::default()).unwrap();
        let decoded = r.vec(|r| get_import_use(r, true)).unwrap();
        r.finish().unwrap();
        assert_eq!(decoded, original);
        usage.replay(&decoded);
        usage.replay(&decoded);
        assert_eq!(usage.drain().collect::<Vec<_>>(), original);

        let mut r = Reader::new(&[255], ModuleImageLimits::default()).unwrap();
        assert!(matches!(get_import_use(&mut r, true), Err(ModuleImageDecodeError::InvalidTag { .. })));
    }

    #[test]
    fn generator_reads_preserve_legacy_blocks_and_bound_mixed_blocks() {
        let mut e = Elaborator::with_prelude().unwrap();
        let src = "fn one() -> Nat { 1 }\nfn two() -> Nat { 2 }\n";
        let mut records = e.elab_modules_on_demand(
            &[("demo", src, crate::LintProfile::Default)], &[0], None, true,
        ).unwrap().records;
        let limits = ModuleImageLimits::default();
        let old = encode_decl_records(&records);
        assert!(old.starts_with(DECL_RECORDS_V6));
        assert!(decode_decl_records(&old, limits).unwrap().iter().all(|r| r.generator_reads.is_none()));

        records[0].generator_reads = Some(std::sync::Arc::new(crate::generator_reads::Reads {
            names: vec!["x".into()],
            observations: vec![3, 2, 1],
            types: vec![(42, vec![9, 8])],
            resolution: vec![4, 5],
            registries: vec![("k".into(), vec!["b".into(), "a".into()])],
            machine: Some(vec!["source".into(), "target".into()]),
        }));
        let bytes = encode_decl_records(&records);
        assert!(bytes.starts_with(DECL_RECORDS_MAGIC));
        let decoded = decode_decl_records(&bytes, limits).unwrap();
        assert!(decoded[0].generator_reads.is_some() && decoded[1].generator_reads.is_none());
        assert_eq!(encode_decl_records(&decoded), bytes);
        let replay = ReplayRecords::decode(&bytes, limits).unwrap();
        for (record, full) in replay.0.iter().zip(&decoded) {
            assert!(record.source.is_empty() && record.item_name.is_empty());
            assert!(record.static_fingerprint.is_empty() && record.generator_reads.is_none());
            assert_eq!(record.dep_positions, full.dep_positions);
            assert_eq!(record.extension.len(), full.extension.len());
        }
        assert!(decode_decl_records(&bytes[..bytes.len() - 1], limits).is_err());
        assert!(ReplayRecords::decode(&bytes[..bytes.len() - 1], limits).is_err());
        // Even discarded strings must be legal UTF-8.
        let mut corrupt = bytes.clone();
        let at = corrupt.windows(6).position(|s| s == b"target").unwrap();
        corrupt[at] = 0xff;
        assert!(matches!(ReplayRecords::decode(&corrupt, limits), Err(ModuleImageDecodeError::InvalidUtf8)));

        let mut w = Writer::default();
        put_generator_reads(&mut w, records[0].generator_reads.as_deref().unwrap());
        let mut r = Reader::new(&w.bytes, ModuleImageLimits { max_sequence: 2, ..limits }).unwrap();
        assert!(matches!(get_generator_reads(&mut r, true), Err(ModuleImageDecodeError::SequenceTooLong)));
    }

    #[test]
    fn replay_environment_uses_private_headers_without_decoding_bodies() {
        let environment = |src| {
            let mut e = Elaborator::with_prelude().unwrap();
            let cached = e.elab_cyclic_modules_cached(
                &[("demo", src, crate::LintProfile::Default)], None, true,
            ).unwrap();
            let bytes = encode_decl_records(&cached.records);
            let decoded = decode_decl_records(&bytes, ModuleImageLimits::default()).unwrap();
            let project = |records: &[crate::DeclRecord]| {
                encode_replay_environment(&cached.scopes, &cached.reexport_aliases, records)
            };
            let expected = project(&cached.records);
            assert_eq!(expected, project(&decoded));
            for record in &decoded {
                for event in &record.events {
                    if let DeltaEvent::Global { registration, .. } = event {
                        assert!(registration.surface.decoded.get().is_none());
                    }
                }
            }
            expected
        };
        let private = environment("priv fn helper(x: Nat) -> Nat { x }");
        assert_eq!(private, environment("priv fn helper(x: Nat) -> Nat { Succ(x) }"));
        assert_ne!(private, environment("priv fn helper(y: Nat) -> Nat { y }"));
        assert_ne!(private, environment("fn helper(x: Nat) -> Nat { x }"));
        assert_ne!(environment("fn helper(x: Nat) -> Nat { x }"),
            environment("fn helper(x: Nat) -> Nat { Succ(x) }"));
    }

    #[test]
    fn shifted_lazy_surfaces_match_full_event_relocation() {
        let src = "    fn f() -> Nat { Succ(0) }\n\
                   theorem ok(): f() = 1 { refl }\n\
                   axiom magic(): 0 = 0;\n\
                   fn other(n: Nat) -> Nat { n }\n";
        let mut elab = Elaborator::with_prelude().unwrap();
        let outcome = elab.elab_modules_on_demand(
            &[("demo", src, crate::LintProfile::Default)], &[0], None, true,
        ).unwrap();
        let bytes = encode_decl_records(&outcome.records);
        let records = decode_decl_records(&bytes, ModuleImageLimits::default()).unwrap();
        assert_eq!(records.len(), 4);
        for record in &records[..3] {
            let original = encode_events(&record.events, false);
            for offset in [-4, 27] {
                let mut r = Reader::new(&original, ModuleImageLimits::default()).unwrap();
                r.span_offset = offset;
                let expected = r.vec(get_event).unwrap();
                r.finish().unwrap();
                let shifted = shift_simple_events(&record.events, offset).unwrap();
                assert_eq!(encode_events(&shifted, false), encode_events(&expected, false));
                assert_eq!(encode_events(&shifted, true), encode_events(&record.events, true));
                for event in &shifted {
                    if let DeltaEvent::Global { registration, .. } = event {
                        let surface = &registration.surface;
                        assert!(surface.decoded.get().is_none());
                        assert_eq!(surface.get().span.start, record.span_start.checked_add_signed(offset as isize).unwrap());
                    }
                }
            }
            assert!(shift_simple_events(&record.events, i64::MAX).is_none());
        }
        assert!(shift_simple_events(&records[3].events, 1).is_none());
    }

    #[test]
    fn span_relocation_rejects_overflow_and_underflow() {
        let mut w = Writer::default();
        put_span(&mut w, Span { start: 1, end: 2 });
        for offset in [i64::MAX, -2] {
            let mut reader = Reader::new(&w.bytes, ModuleImageLimits::default()).unwrap();
            reader.span_offset = offset;
            assert!(matches!(get_span(&mut reader), Err(ModuleImageDecodeError::InvalidStructure(_))));
        }
    }

    /// A term whose every level uses the one below twice: `2^levels` nodes
    /// as a tree, `levels` as allocated.
    fn doubling(levels: usize, share: bool) -> Rc<Term> {
        match levels {
            0 => Rc::new(Term::Zero),
            _ if share => {
                let t = doubling(levels - 1, true);
                Rc::new(Term::AppAt { fun: t.clone(), arg: t })
            }
            _ => Rc::new(Term::AppAt { fun: doubling(levels - 1, false), arg: doubling(levels - 1, false) }),
        }
    }

    fn encode(t: &Rc<Term>) -> (Vec<u8>, u64) {
        let mut w = Writer::default();
        put_term(&mut w, t);
        (w.bytes, w.nodes)
    }

    fn decode(bytes: &[u8]) -> Rc<Term> {
        let mut r = Reader::new(bytes, ModuleImageLimits::default()).unwrap();
        let t = term_rc(&mut r).unwrap();
        r.finish().unwrap();
        t
    }

    /// A shared subterm is written once and read back as one allocation:
    /// the image and its node charge grow with the DAG, not the tree.
    #[test]
    fn shared_subterms_are_written_once() {
        let (bytes, nodes) = encode(&doubling(40, true));
        assert!(nodes <= 2 * 41, "{nodes} nodes charged for 41 distinct ones");
        assert!(bytes.len() < 41 * 16, "{} bytes for 41 distinct nodes", bytes.len());
        let back = decode(&bytes);
        let Term::AppAt { fun, arg } = &*back else { panic!("an application") };
        assert!(Rc::ptr_eq(fun, arg), "the shared child decodes as one allocation");
        assert_eq!(encode(&back).0, bytes);
    }

    /// Sharing is by equal structure, so the bytes do not depend on how the
    /// writer's terms happened to share memory: an interface hash or
    /// `same_proof` compares encodings made by different processes.
    #[test]
    fn the_encoding_does_not_depend_on_allocation() {
        let shared = encode(&doubling(12, true));
        assert_eq!(encode(&doubling(12, false)), shared);
        // An inline position shares too: the second copy of `t` refers to the
        // first.
        let t = doubling(3, true);
        let mut w = Writer::default();
        put_term(&mut w, &*t);
        put_term(&mut w, &Term::clone(&t));
        let mut r = Reader::new(&w.bytes, ModuleImageLimits::default()).unwrap();
        let (a, b) = (get_term(&mut r).unwrap(), get_term(&mut r).unwrap());
        assert_eq!(r.terms.len(), 4, "four distinct nodes decoded, the copy by reference");
        r.finish().unwrap();
        assert!(a == *t && b == *t);
    }

    /// A reference past the nodes read so far is refused, not followed.
    #[test]
    fn a_shared_reference_must_point_backwards() {
        let mut bytes = vec![tag::SHARED];
        bytes.extend_from_slice(&0_u32.to_le_bytes());
        let mut r = Reader::new(&bytes, ModuleImageLimits::default()).unwrap();
        assert_eq!(term_rc(&mut r), Err(ModuleImageDecodeError::InvalidStructure("shared term index")));
    }

    fn ordinary_delta() -> (GlobalCtx, ModuleDelta) {
        let mut elaborator = Elaborator::new();
        let prefix = elaborator.psi().clone();
        let identity = ModuleDependencyIdentity::new(vec![[0x17; 32], [0xa4; 32]]);
        let delta = elaborator
            .elab_module_delta(
                "codec",
                "inductive Box<A> { Wrap(A) }\n\
                 fn Box::get<A>(self b: Box<A>) -> A { match b { Wrap(x) => x } }\n\
                 theorem get_zero(): Wrap(0).get<Nat>() = 0 { refl }\n\
                 fn id(x: Nat) -> Nat { x }\n\
                 theorem id_zero(): id(0) = 0 { refl }\n\
                 def five: Nat = 5;\n\
                 def six = Succ(five);",
                identity,
            )
            .expect("build test delta");
        (prefix, delta)
    }

    #[test]
    fn module_image_is_deterministic_roundtrips_and_replays() {
        let (prefix, delta) = ordinary_delta();
        let bytes = delta.to_image_bytes();
        let decoded = ModuleDelta::from_image_bytes(
            &bytes,
            prefix,
            ModuleImageLimits::default(),
        )
        .expect("decode image");
        assert_eq!(decoded.to_image_bytes(), bytes);
        assert_eq!(decoded.dependencies, delta.dependencies);

        let mut target = Elaborator::new();
        target
            .replay_module_delta(&decoded, &delta.dependencies)
            .expect("recheck decoded suffix");

        let (_, rebuilt) = ordinary_delta();
        assert_eq!(rebuilt.to_image_bytes(), bytes);
    }

    #[test]
    fn every_truncation_and_any_trailing_byte_is_rejected() {
        let (prefix, delta) = ordinary_delta();
        let bytes = delta.to_image_bytes();
        for cut in 0..bytes.len() {
            assert!(
                ModuleDelta::from_image_bytes(
                    &bytes[..cut],
                    prefix.clone(),
                    ModuleImageLimits::default(),
                )
                .is_err(),
                "accepted truncation at {cut} of {} bytes",
                bytes.len()
            );
        }
        let mut trailing = bytes;
        trailing.push(0);
        assert_eq!(
            ModuleDelta::from_image_bytes(&trailing, prefix, ModuleImageLimits::default())
                .err().expect("trailing byte must fail"),
            ModuleImageDecodeError::TrailingBytes
        );
    }

    #[test]
    fn hostile_lengths_and_recursion_budgets_fail_before_publication() {
        let mut huge_string = MAGIC.to_vec();
        huge_string.extend_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            ModuleDelta::from_image_bytes(
                &huge_string,
                GlobalCtx::default(),
                ModuleImageLimits::default(),
            )
            .err().expect("huge string must fail"),
            ModuleImageDecodeError::StringTooLong
        );

        let mut impossible_hashes = MAGIC.to_vec();
        impossible_hashes.extend_from_slice(&0_u64.to_le_bytes());
        impossible_hashes.extend_from_slice(&u64::MAX.to_le_bytes());
        let permissive = ModuleImageLimits {
            max_sequence: usize::MAX,
            ..ModuleImageLimits::default()
        };
        assert_eq!(
            ModuleDelta::from_image_bytes(&impossible_hashes, GlobalCtx::default(), permissive)
                .err().expect("impossible hash count must fail"),
            ModuleImageDecodeError::Truncated
        );

        let (prefix, delta) = ordinary_delta();
        let bytes = delta.to_image_bytes();
        let no_sequences = ModuleImageLimits { max_sequence: 0, ..ModuleImageLimits::default() };
        assert_eq!(
            ModuleDelta::from_image_bytes(&bytes, prefix.clone(), no_sequences)
                .err().expect("sequence budget must fail"),
            ModuleImageDecodeError::SequenceTooLong
        );
        let no_nodes = ModuleImageLimits { max_nodes: 0, ..ModuleImageLimits::default() };
        assert_eq!(
            ModuleDelta::from_image_bytes(&bytes, prefix.clone(), no_nodes)
                .err().expect("node budget must fail"),
            ModuleImageDecodeError::NodeBudget
        );
        let no_depth = ModuleImageLimits { max_depth: 0, ..ModuleImageLimits::default() };
        assert_eq!(
            ModuleDelta::from_image_bytes(&bytes, prefix, no_depth)
                .err().expect("depth budget must fail"),
            ModuleImageDecodeError::DepthBudget
        );
    }

    #[test]
    fn decoded_absolute_references_must_point_into_the_suffix() {
        let delta = ModuleDelta {
            module: "bad".into(),
            dependencies: ModuleDependencyIdentity::default(),
            dependency_psi: GlobalCtx::default(),
            extension: vec![GlobalBinding::Ctx],
            scope: Scope::new("bad"),
            events: vec![DeltaEvent::GenDef { key: GenDef::TyCode(0), abs: 99 }],
            items: Vec::new(),
            warnings: Vec::new(),
            scope_at_entry: None,
            sealed: Vec::new(),
            export_proofs: Vec::new(),
            opened_dependencies: Vec::new(),
        };
        assert_eq!(
            ModuleDelta::from_image_bytes(
                &delta.to_image_bytes(),
                GlobalCtx::default(),
                ModuleImageLimits::default(),
            )
            .err().expect("dangling absolute reference must fail"),
            ModuleImageDecodeError::InvalidStructure(
                "event references a global outside the module suffix"
            )
        );
    }

    #[test]
    fn duplicate_correlated_events_are_rejected() {
        let delta = ModuleDelta {
            module: "bad".into(),
            dependencies: ModuleDependencyIdentity::default(),
            dependency_psi: GlobalCtx::default(),
            extension: vec![GlobalBinding::Ctx, GlobalBinding::Ctx],
            scope: Scope::new("bad"),
            events: vec![
                DeltaEvent::GenDef { key: GenDef::TyCode(0), abs: 0 },
                DeltaEvent::GenDef { key: GenDef::TyCode(0), abs: 1 },
            ],
            items: Vec::new(),
            warnings: Vec::new(),
            scope_at_entry: None,
            sealed: Vec::new(),
            export_proofs: Vec::new(),
            opened_dependencies: Vec::new(),
        };
        assert_eq!(
            ModuleDelta::from_image_bytes(
                &delta.to_image_bytes(),
                GlobalCtx::default(),
                ModuleImageLimits::default(),
            )
            .err().expect("duplicate generated definition must fail"),
            ModuleImageDecodeError::InvalidStructure(
                "duplicate generated-definition registration"
            )
        );
    }

    #[test]
    fn rich_frontend_registry_payloads_roundtrip_and_replay() {
        let mut source = Elaborator::with_prelude().expect("build prelude");
        let prefix = source.psi().clone();
        let identity = ModuleDependencyIdentity::new(vec![[0x42; 32]]);
        let delta = source
            .elab_module_delta(
                "features",
                r#"
inductive Z { Z0 }
inductive Chain { End, Link(tail: Chain) }
fn zop(x: Z, y: Z) -> Z { x }
class Mag<A> { op: A -> A -> A }
class Pointed<A>(op: A -> A -> A) {
    point: A,
    stable: (x, y: A) -> op(x, y) = op(x, y),
}
class TwoPointed<A>(first, second: A -> A -> A)
    extends Pointed<A>(first) as first_laws,
            Pointed<A>(second) as second_laws
{}
instance Mag<Z> { op := zop }
designation + at Z := zop
meta fn zero_code(g: Ctx) -> Code(g |- Nat) { code { 0 } }
datarepr NatN for Nat := repr::naive();
fn twice<A>(a: A, f: A -> A) -> A { have b: A = f(a); let c = f(b); c }
fn twice_zero(f: Z -> Z) -> Z { twice(Z0, f) }
"#,
                identity.clone(),
            )
            .expect("build registry-rich delta");
        let bytes = delta.to_image_bytes();
        let decoded = ModuleDelta::from_image_bytes(
            &bytes,
            prefix,
            ModuleImageLimits::default(),
        )
        .expect("decode registry-rich image");
        assert_eq!(decoded.to_image_bytes(), bytes);

        let mut target = Elaborator::with_prelude().expect("rebuild prelude");
        target
            .replay_module_delta(&decoded, &identity)
            .expect("recheck and publish registry-rich image");
        assert_eq!(target.psi(), source.psi());
    }

    /// A parameter's mode (docs/language/sequencing-surface-design.md §24)
    /// survives the image: the replayed parameter table keeps what was
    /// written, found by name and by the global's place (`tactic::modes`).
    #[test]
    fn parameter_modes_roundtrip_and_replay() {
        use heather_syntax::ParamMode::{Move, Read, Write};
        let mut source = Elaborator::with_prelude().expect("build prelude");
        let prefix = source.psi().clone();
        let identity = ModuleDependencyIdentity::new(vec![[0x5a; 32]]);
        let delta = source
            .elab_module_delta(
                "modes",
                "fn f<A>(a: &mut Nat, move b: A, c: Nat) -> Nat { a := c; c }",
                identity.clone(),
            )
            .expect("build modes delta");
        let bytes = delta.to_image_bytes();
        let decoded = ModuleDelta::from_image_bytes(&bytes, prefix, ModuleImageLimits::default())
            .expect("decode modes image");
        assert_eq!(decoded.to_image_bytes(), bytes);
        let mut target = Elaborator::with_prelude().expect("rebuild prelude");
        target.replay_module_delta(&decoded, &identity).expect("replay modes image");
        let key = crate::names::qkey("modes", "f");
        let info = target.names.global(&key).expect("f is registered");
        let modes: Vec<_> = info.params.iter().map(|p| p.mode).collect();
        assert_eq!(modes, [Read, Write, Move, Read]);
        // What the host's `Modes` request reads, by the global's place.
        let by_abs: Vec<_> = target.names.params_at(info.abs).expect("a table").iter().map(|p| p.mode).collect();
        assert_eq!(by_abs, modes);
    }

    #[test]
    fn replay_reports_dependency_metadata_conflicts_without_panicking() {
        const META: &str =
            "meta fn zero_code(g: Ctx) -> Code(g |- Nat) { code { 0 } }";
        let mut source = Elaborator::with_prelude().expect("build source prelude");
        let prefix = source.psi().clone();
        let identity = ModuleDependencyIdentity::new(vec![[0x81; 32]]);
        let delta = source
            .elab_module_delta("templates", META, identity.clone())
            .expect("build meta delta");
        let decoded = ModuleDelta::from_image_bytes(
            &delta.to_image_bytes(),
            prefix,
            ModuleImageLimits::default(),
        )
        .expect("decode meta image");

        let mut target = Elaborator::with_prelude().expect("build target prelude");
        target.elab_module_source("templates", META).expect("install conflicting metadata");
        assert!(matches!(
            target.replay_module_delta(&decoded, &identity),
            Err(crate::ModuleReplayError::MetadataConflict(_))
        ));
    }

    /// `spec` (docs/language/spec-functions-design.md) survives the image:
    /// a replayed module's `spec fn`, its instance member filling a class's
    /// spec field, and the class's spec fields read as written, by name and
    /// by the global's place (what a compiling run's gate asks).
    #[test]
    fn spec_flags_roundtrip_and_replay() {
        const SRC: &str = "spec fn view(x: Nat) -> Nat { x }\n\
                           fn plain(x: Nat) -> Nat { view(x) }\n\
                           class Sized<A> { spec fn size(a: A) -> Nat, tag: A -> Nat }\n\
                           record Cell { n: Nat }\n\
                           instance Sized<Cell> { fn size(a: Cell) -> Nat { a.n } fn tag(a: Cell) -> Nat { a.n } }";
        let mut source = Elaborator::with_prelude().expect("build prelude");
        let prefix = source.psi().clone();
        let identity = ModuleDependencyIdentity::new(vec![[0x5c; 32]]);
        let delta = source.elab_module_delta("specs", SRC, identity.clone()).expect("build spec delta");
        let bytes = delta.to_image_bytes();
        let decoded = ModuleDelta::from_image_bytes(&bytes, prefix, ModuleImageLimits::default())
            .expect("decode spec image");
        assert_eq!(decoded.to_image_bytes(), bytes);
        // The interface encoding streams declarations through the walker.
        let _ = decoded.to_interface_bytes();
        let mut target = Elaborator::with_prelude().expect("rebuild prelude");
        target.replay_module_delta(&decoded, &identity).expect("replay spec image");
        let spec_of = |name: &str| {
            let info = target.names.global(&crate::names::qkey("specs", name)).unwrap_or_else(|| panic!("{name} is registered"));
            target.names.spec_at(info.abs).is_some()
        };
        assert!(spec_of("view"));
        assert!(!spec_of("plain"));
        // The member filling the spec field is a `spec fn` without saying so.
        assert!(spec_of("Cell::Sized::size"));
        assert!(!spec_of("Cell::Sized::tag"));
    }

    /// A return tuple's components' views, which its lowering leaves on the
    /// declaration (`ReturnView::Components`), come back from the image as
    /// written: the tactic host's `ReturnTuple` reads them off an imported
    /// declaration.
    #[test]
    fn a_return_tuples_component_views_survive_the_image() {
        let src = "fn field(line: List<Nat>, k: Nat) → (lo: Nat, hi: Nat, f: &{line[lo..hi]} List<Nat>) { (k, k, line) }";
        let mut file = heather_syntax::parse_file(src).unwrap();
        crate::return_tuples::expand(&mut file.items).unwrap();
        let decl = file.items.iter().find_map(|i| match i { heather_syntax::Item::Decl(d) if d.name == "field" => Some(d), _ => None }).unwrap();
        let mut w = Writer::default();
        put_decl(&mut w, decl);
        let mut r = Reader::new(&w.bytes, ModuleImageLimits::default()).unwrap();
        let back = get_decl(&mut r).unwrap();
        r.finish().unwrap();
        let Some(heather_syntax::ReturnView::Components(cs)) = &back.return_view else {
            panic!("the components' views are lost: {:?}", back.return_view)
        };
        let names: Vec<&str> = cs.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["lo", "hi", "f"]);
        assert!(cs[0].1.is_none() && cs[1].1.is_none());
        let Some(heather_syntax::ReturnView::Places(ps)) = &cs[2].1 else { panic!("`f`'s view is lost: {:?}", cs[2].1) };
        assert!(matches!(&ps[..], [p] if matches!(&p.kind, ExprKind::Slice { lo: Some(_), hi: Some(_), .. })));
        // The result is the generated record, not the tuple.
        assert!(!matches!(back.result.kind, TyKind::Tuple { .. }));
    }
}
