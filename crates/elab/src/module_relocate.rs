//! Moving a module delta onto another dependency world: the early cutoff for
//! an upstream edit the module never observed
//! (`docs/infrastructure/module-interface-cutoff-design.md`).
//!
//! A delta's Ψ references are de Bruijn indices counted from the Ψ length a
//! term is scoped at, so the same module elaborated over a world with one
//! more theorem in `nat` differs from the stored one only in the indices that
//! cross that theorem. [`ModuleDelta::relocate`] rewrites exactly those,
//! through a map from old dependency positions to new ones that the caller
//! builds (by content identity; the elaborator does not know the hashes).
//!
//! The one thing this file must get right is the **scope** of every kernel
//! payload: the Ψ length its free globals count from. The inventory, by
//! `DeltaEvent` variant, is the match in [`Mover::event`]; every variant is
//! named there, so a new event kind fails to compile until its payloads are
//! classified. The guard copies of a declaration's lowering and a derived
//! instance's goal name constants only, so they have no scope: they move
//! through [`Mover::closed_ty`], which refuses a global variable.
//!
//! Nothing here is trusted. A relocated delta goes through
//! [`crate::Elaborator::replay_module_delta`] like any decoded image: the
//! kernel (or the verdict store, by content key) judges every binding, and
//! the registry events face the same preflight.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use heather_kernel::rc::Rc;

use heather_kernel::subst::{GlobalPositionCollector, GlobalReindexer, ReindexConstMiss};
use heather_kernel::term::{GlobalBinding, GlobalCtx, GlobalRef, LocalVar, SealedProof, Term, Type};

use crate::gendefs::{SpineCodes, TyCodeFn, WfSlots};
use crate::metaprograms::MetaDef;
use crate::module_delta::{DeltaEvent, ModuleDelta, ModuleDependencyIdentity};
use crate::names::Scope;
use crate::resolve::DerivedInst;

/// Why a delta could not be moved. Always an ordinary miss for the caller:
/// the module is elaborated instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelocationRefusal(pub &'static str);

impl fmt::Display for RelocationRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for RelocationRefusal {}

/// The world a delta is moved onto.
pub struct RelocationTarget<'a> {
    /// The new dependency prefix, already accepted.
    pub dependency_psi: GlobalCtx,
    /// Its loader identity, as [`crate::Elaborator::replay_module_delta`]
    /// will compare it.
    pub dependencies: ModuleDependencyIdentity,
    /// Old dependency position (below the delta's old base) to new position.
    /// `None` refuses the move.
    pub map: &'a mut dyn FnMut(usize) -> Option<usize>,
}

const NO_COUNTERPART: RelocationRefusal =
    RelocationRefusal("a referenced dependency binding has no counterpart in the new world");

const NOT_CLOSED: RelocationRefusal =
    RelocationRefusal("a payload that names constants only names a global variable, or a binding with no counterpart");

/// The scope a [`WorldHasher`] is given for a payload that names constants
/// only: a constant is hashed through its position whatever the scope, so
/// any length covering the world will do.
const CLOSED: usize = u32::MAX as usize;

struct Mover<'a> {
    old_base: usize,
    new_base: usize,
    map: &'a mut dyn FnMut(usize) -> Option<usize>,
    reindexer: GlobalReindexer,
}

impl Mover<'_> {
    fn abs_map(old_base: usize, new_base: usize, map: &mut dyn FnMut(usize) -> Option<usize>, a: usize) -> Option<usize> {
        if a >= old_base {
            Some(a - old_base + new_base)
        } else {
            map(a)
        }
    }

    fn abs(&mut self, a: usize) -> Option<usize> {
        Self::abs_map(self.old_base, self.new_base, self.map, a)
    }

    /// A position the module itself bound (a registration's, a generated
    /// definition's): it moves with the module's base.
    fn own(&self, a: u32) -> Result<u32, RelocationRefusal> {
        let a = a as usize;
        if a < self.old_base {
            return Err(RelocationRefusal("a registration names a position below the module"));
        }
        u32::try_from(a - self.old_base + self.new_base).map_err(|_| RelocationRefusal("Ψ position overflows"))
    }

    /// A Ψ length a payload is scoped at. Every scoped payload of a module's
    /// own events was built while the module was being elaborated, so its
    /// scope is at or past the module's base.
    fn scope(&self, p: usize) -> Result<usize, RelocationRefusal> {
        if p < self.old_base {
            return Err(RelocationRefusal("a payload is scoped below the module"));
        }
        Ok(p - self.old_base + self.new_base)
    }

    fn scope32(&self, p: u32) -> Result<u32, RelocationRefusal> {
        u32::try_from(self.scope(p as usize)?).map_err(|_| RelocationRefusal("Ψ position overflows"))
    }

    /// The free index `i` of a term scoped at old length `p`, at new length
    /// `p2`: through the absolute position it names.
    fn index_map(old_base: usize, new_base: usize, map: &mut dyn FnMut(usize) -> Option<usize>, p: usize, p2: usize, i: u32) -> Option<u32> {
        let a = p.checked_sub(1)?.checked_sub(i as usize)?;
        let a2 = Self::abs_map(old_base, new_base, map, a)?;
        u32::try_from(p2.checked_sub(1)?.checked_sub(a2)?).ok()
    }

    /// [`Self::index_map`] for either spelling: a constant is the absolute
    /// position already, and moves to its counterpart's.
    fn reference_map(old_base: usize, new_base: usize, map: &mut dyn FnMut(usize) -> Option<usize>, p: usize, p2: usize, r: GlobalRef) -> Option<GlobalRef> {
        match r {
            GlobalRef::Var(i) => Self::index_map(old_base, new_base, map, p, p2, i).map(GlobalRef::Var),
            GlobalRef::Const(a) => Some(GlobalRef::Const(u32::try_from(Self::abs_map(old_base, new_base, map, a as usize)?).ok()?)),
        }
    }

    fn ty_rc(&mut self, p: usize, t: &Rc<Type>) -> Result<Rc<Type>, RelocationRefusal> {
        let p2 = self.scope(p)?;
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        match self.reindexer.try_reindex_ty_rc(t, &mut |a| {
            u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok()
        }) {
            Ok(out) => Ok(out),
            Err(ReindexConstMiss::NoCounterpart) => Err(NO_COUNTERPART),
            Err(ReindexConstMiss::FreeVar) => t
                .reindex_global(&mut |r| Self::reference_map(old_base, new_base, *map, p, p2, r))
                .map(Rc::new)
                .ok_or(NO_COUNTERPART),
        }
    }

    fn tm_rc(&mut self, p: usize, t: &Rc<Term>) -> Result<Rc<Term>, RelocationRefusal> {
        let p2 = self.scope(p)?;
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        match self.reindexer.try_reindex_tm_rc(t, &mut |a| {
            u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok()
        }) {
            Ok(out) => Ok(out),
            Err(ReindexConstMiss::NoCounterpart) => Err(NO_COUNTERPART),
            Err(ReindexConstMiss::FreeVar) => t
                .reindex_global(&mut |r| Self::reference_map(old_base, new_base, *map, p, p2, r))
                .map(Rc::new)
                .ok_or(NO_COUNTERPART),
        }
    }

    fn closed_ty(&mut self, t: &Type) -> Result<Type, RelocationRefusal> {
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        self.reindexer
            .try_reindex_ty(t, &mut |a| u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok())
            .map_err(|_| NOT_CLOSED)
    }

    fn closed_ty_rc(&mut self, t: &Rc<Type>) -> Result<Rc<Type>, RelocationRefusal> {
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        self.reindexer
            .try_reindex_ty_rc(t, &mut |a| u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok())
            .map_err(|_| NOT_CLOSED)
    }

    fn closed_tm_rc(&mut self, t: &Rc<Term>) -> Result<Rc<Term>, RelocationRefusal> {
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        self.reindexer
            .try_reindex_tm_rc(t, &mut |a| u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok())
            .map_err(|_| NOT_CLOSED)
    }

    /// A payload of the dependency prefix, scoped at its old position `p`
    /// there: an opened proof.
    fn dependency_tm_rc(&mut self, p: usize, t: &Rc<Term>) -> Result<Rc<Term>, RelocationRefusal> {
        let p2 = self.abs(p).ok_or(NO_COUNTERPART)?;
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        match self.reindexer.try_reindex_tm_rc(t, &mut |a| {
            u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok()
        }) {
            Ok(out) => Ok(out),
            Err(ReindexConstMiss::NoCounterpart) => Err(NO_COUNTERPART),
            Err(ReindexConstMiss::FreeVar) => t
                .reindex_global(&mut |r| Self::reference_map(old_base, new_base, *map, p, p2, r))
                .map(Rc::new)
                .ok_or(NO_COUNTERPART),
        }
    }

    fn move_proof(&mut self, p: usize, proof: &Rc<SealedProof>, dependency: bool)
        -> Result<Rc<SealedProof>, RelocationRefusal>
    {
        if let Some(moved) = crate::module_image::ImageProof::relocate_constants(proof, |a| self.abs(a)) {
            return moved.map_err(|_| NO_COUNTERPART);
        }
        let term = if dependency {
            self.dependency_tm_rc(p, proof.term())?
        } else {
            self.tm_rc(p, proof.term())?
        };
        Ok(if Rc::ptr_eq(&term, proof.term()) {
            Rc::clone(proof)
        } else {
            Rc::new(SealedProof::new(term))
        })
    }

    fn binding(&mut self, p: usize, b: &GlobalBinding) -> Result<GlobalBinding, RelocationRefusal> {
        let p2 = self.scope(p)?;
        let (old_base, new_base, map) = (self.old_base, self.new_base, &mut self.map);
        match self.reindexer.try_reindex_binding(b, &mut |a| {
            u32::try_from(Self::abs_map(old_base, new_base, *map, a as usize)?).ok()
        }) {
            Ok(out) => Ok(out),
            Err(ReindexConstMiss::NoCounterpart) => Err(NO_COUNTERPART),
            Err(ReindexConstMiss::FreeVar) => b
                .reindex_global(&mut |r| Self::reference_map(old_base, new_base, *map, p, p2, r))
                .ok_or(NO_COUNTERPART),
        }
    }

    fn event(&mut self, e: &DeltaEvent) -> Result<DeltaEvent, RelocationRefusal> {
        Ok(match e {
            DeltaEvent::Global { abs, registration, is_axiom, direct_dependencies } => DeltaEvent::Global {
                abs: self.own(*abs)?,
                registration: registration.clone(),
                is_axiom: *is_axiom,
                direct_dependencies: direct_dependencies.clone(),
            },
            DeltaEvent::GenDef { key, abs } => DeltaEvent::GenDef { key: *key, abs: self.own(*abs)? },
            DeltaEvent::GenTyCode { tag, inline, level } => DeltaEvent::GenTyCode {
                tag: *tag,
                inline: self.closed_ty_rc(inline)?,
                level: level.clone(),
            },
            DeltaEvent::GenTyCodeFn { tag, entry } => DeltaEvent::GenTyCodeFn {
                tag: *tag,
                entry: TyCodeFn {
                    template: self.closed_ty_rc(&entry.template)?,
                    stmt: self.closed_ty_rc(&entry.stmt)?,
                    ..entry.clone()
                },
            },
            DeltaEvent::GenSpineCodes { tag, codes } => {
                let mut moved = |parts: &[(Rc<Type>, heather_kernel::level::Level)]| {
                    parts
                        .iter()
                        .map(|(ty, l)| Ok((self.closed_ty_rc(ty)?, l.clone())))
                        .collect::<Result<Vec<_>, RelocationRefusal>>()
                };
                let ctors = moved(&codes.ctors)?;
                let nodes = moved(&codes.nodes)?;
                DeltaEvent::GenSpineCodes { tag: *tag, codes: SpineCodes { ctors, nodes } }
            }
            DeltaEvent::GenWfSlots { tag, slots } => DeltaEvent::GenWfSlots {
                tag: *tag,
                slots: WfSlots {
                    shape: self.closed_ty_rc(&slots.shape)?,
                    shape_decoded: self.closed_ty_rc(&slots.shape_decoded)?,
                    arity: self.closed_tm_rc(&slots.arity)?,
                    level: slots.level.clone(),
                },
            },
            DeltaEvent::Derived(info) => DeltaEvent::Derived(DerivedInst {
                abs: self.own(info.abs)?,
                ty: self.closed_ty(&info.ty)?,
                ..info.clone()
            }),
            DeltaEvent::Meta { module, name, slot, definition } => DeltaEvent::Meta {
                module: module.clone(),
                name: name.clone(),
                slot: *slot,
                definition: MetaDef {
                    term: self.tm_rc(definition.psi_len as usize, &definition.term)?,
                    stmt: self.ty_rc(definition.psi_len as usize, &definition.stmt)?,
                    psi_len: self.scope32(definition.psi_len)?,
                    order: definition.order.clone(),
                },
            },
            // Levels, tags, names and surface syntax: nothing positional.
            DeltaEvent::Name { .. }
            | DeltaEvent::GenFamLevels { .. }
            | DeltaEvent::Inductive { .. }
            | DeltaEvent::Class { .. }
            | DeltaEvent::Instance { .. }
            | DeltaEvent::UseInstance { .. }
            | DeltaEvent::Designation { .. }
            | DeltaEvent::Evidence(_)
            | DeltaEvent::Registered { .. }
            | DeltaEvent::Csimp(_)
            | DeltaEvent::Interface { .. }
            | DeltaEvent::Repr { .. }
            | DeltaEvent::Impl { .. }
            | DeltaEvent::Access { .. }
            | DeltaEvent::InternalAccess { .. } => e.clone(),
        })
    }
}

impl ModuleDelta {
    /// This delta over another dependency world: every Ψ position it holds
    /// moved through `to.map` (dependency positions) or with the module's
    /// base (its own). Refused when a referenced position has no
    /// counterpart, or a payload's scope is not one this file knows.
    ///
    /// The result is as untrusted as a decoded image, and is installed only
    /// through [`crate::Elaborator::replay_module_delta`].
    pub fn relocate(&self, to: RelocationTarget<'_>) -> Result<ModuleDelta, RelocationRefusal> {
        self.relocate_inner(to, None)
    }

    /// Like [`Self::relocate`], but when `lazy_map` is total over `0..old_base`
    /// (every dependency module exists in the destination world, e.g. moving a
    /// canonical module into the process world), keeps every [`SealedProof`]
    /// lazy via [`SealedProof::derived`] instead of eagerly decoding and
    /// reindexing hundreds of sealed proofs that are never opened.
    pub fn relocate_lazy_sealed(
        &self,
        to: RelocationTarget<'_>,
        lazy_map: std::sync::Arc<dyn Fn(usize) -> Option<usize> + Send + Sync>,
    ) -> Result<ModuleDelta, RelocationRefusal> {
        self.relocate_inner(to, Some(lazy_map))
    }

    fn relocate_inner(
        &self,
        to: RelocationTarget<'_>,
        lazy_sealed: Option<std::sync::Arc<dyn Fn(usize) -> Option<usize> + Send + Sync>>,
    ) -> Result<ModuleDelta, RelocationRefusal> {
        let old_base = self.dependency_psi.bindings.len();
        let new_base = to.dependency_psi.bindings.len();
        let mut m = Mover {
            old_base,
            new_base,
            map: to.map,
            reindexer: GlobalReindexer::new(),
        };
        let extension = self
            .extension
            .iter()
            .enumerate()
            .map(|(i, b)| m.binding(old_base + i, b))
            .collect::<Result<Vec<_>, _>>()?;
        // A sealed proof is its theorem's body, scoped like the binding.
        let mut relocate_proofs = |proofs: &[(usize, Rc<SealedProof>)]| -> Result<Vec<(usize, Rc<SealedProof>)>, RelocationRefusal> {
            if let Some(lazy_map) = &lazy_sealed {
                proofs
                    .iter()
                    .map(|(i, proof)| {
                        let i = *i;
                        let map = std::sync::Arc::clone(lazy_map);
                        let p = old_base + i;
                        let p2 = new_base + i;
                        let derived = SealedProof::derived(Rc::clone(proof), move |term| {
                            let abs = |a: usize| if a >= old_base { Some(a - old_base + new_base) } else { map(a) };
                            term.reindex_global(&mut |r| match r {
                                GlobalRef::Var(idx) => {
                                    let a = p.checked_sub(1)?.checked_sub(idx as usize)?;
                                    let a2 = abs(a)?;
                                    u32::try_from(p2.checked_sub(1)?.checked_sub(a2)?).ok().map(GlobalRef::Var)
                                }
                                GlobalRef::Const(a) => Some(GlobalRef::Const(u32::try_from(abs(a as usize)?).ok()?)),
                            })
                            .expect("total lazy_sealed map covers every dependency position")
                        });
                        Ok((i, Rc::new(derived)))
                    })
                    .collect()
            } else {
                proofs
                    .iter()
                    .map(|(i, proof)| Ok((*i, m.move_proof(old_base + i, proof, false)?)))
                    .collect()
            }
        };
        let sealed = relocate_proofs(&self.sealed)?;
        let export_proofs = relocate_proofs(&self.export_proofs)?;
        // A dependency's proof as it was opened, scoped at its theorem's
        // position like any sealed proof; the replay compares it, byte for
        // byte, with the proof now at the moved position.
        let opened_dependencies = self
            .opened_dependencies
            .iter()
            .map(|(a, proof)| {
                let target_a = m.abs(*a).ok_or(NO_COUNTERPART)?;
                Ok((target_a, m.move_proof(*a, proof, true)?))
            })
            .collect::<Result<Vec<_>, RelocationRefusal>>()?;
        let items = self
            .items
            .iter()
            .map(|slice| {
                let mut slice = slice.clone();
                slice.unsealed = slice
                    .unsealed
                    .iter()
                    .map(|a| m.abs(*a).ok_or(NO_COUNTERPART))
                    .collect::<Result<Vec<_>, _>>()?;
                slice.glued = slice
                    .glued
                    .iter()
                    .map(|a| m.abs(*a).ok_or(NO_COUNTERPART))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(slice)
            })
            .collect::<Result<Vec<_>, RelocationRefusal>>()?;
        let events = self.events.iter().map(|e| m.event(e)).collect::<Result<Vec<_>, _>>()?;
        Ok(ModuleDelta {
            module: self.module.clone(),
            dependencies: to.dependencies,
            dependency_psi: to.dependency_psi,
            extension,
            sealed,
            export_proofs,
            opened_dependencies,
            scope: self.scope.clone(),
            events,
            items,
            warnings: self.warnings.clone(),
            scope_at_entry: self.scope_at_entry.clone(),
        })
    }

    /// The same delta over another dependency prefix of the same length,
    /// unrewritten: for an image decoded against a placeholder prefix
    /// (`docs/infrastructure/module-dag-design.md` §4) when the world it is loaded into puts
    /// every module of its closure where its own canonical world did, so the
    /// move is the identity. The caller vouches for that; the replay
    /// rechecks every binding against the prefix it is given either way.
    /// `None` when the lengths differ.
    pub fn over_prefix(&self, dependency_psi: GlobalCtx) -> Option<ModuleDelta> {
        (dependency_psi.bindings.len() == self.dependency_psi.bindings.len()).then(|| ModuleDelta {
            dependency_psi,
            ..self.clone()
        })
    }

    /// Every dependency position (below the module's base) the delta refers
    /// to anywhere: bindings, sealed proofs, registry payloads, opened
    /// proofs. What a relocation must find a counterpart for, and the only
    /// part of the old world a later relocation needs to know about.
    pub fn dependency_references(&self) -> Result<BTreeSet<usize>, RelocationRefusal> {
        let old_base = self.dependency_psi.bindings.len();
        let mut col = GlobalPositionCollector::new();
        for (i, b) in self.extension.iter().enumerate() {
            col.collect_binding(old_base + i, b).map_err(|_| NO_COUNTERPART)?;
        }
        for (i, proof) in self.sealed.iter().chain(&self.export_proofs) {
            col.collect_tm_rc(old_base + *i, proof.term()).map_err(|_| NO_COUNTERPART)?;
        }
        for (a, proof) in &self.opened_dependencies {
            col.insert_position(*a);
            col.collect_tm_rc(*a, proof.term()).map_err(|_| NO_COUNTERPART)?;
        }
        for slice in &self.items {
            for &a in slice.unsealed.iter().chain(&slice.glued) {
                col.insert_position(a);
            }
        }
        for e in &self.events {
            collect_event_positions(&mut col, old_base, e)?;
        }
        Ok(col.into_positions_below(old_base))
    }

    /// The module's contribution a dependent observes through the
    /// elaborator's registries, as opposed to through names: everything but
    /// its `Name` and `Global` events, and its scope. See [`RegistryPart`].
    pub fn registry_part(&self) -> RegistryPart {
        RegistryPart {
            known: true,
            scope: self.scope.clone(),
            events: self
                .events
                .iter()
                .filter(|e| !matches!(e, DeltaEvent::Name { .. } | DeltaEvent::Global { .. }))
                .cloned()
                .collect(),
        }
    }
}

/// Content identities a [`RegistryPart`] projection is taken over, supplied
/// by the caller (the elaborator does not hash): a Ψ binding's, and a kernel
/// payload's at the Ψ length it is scoped at, both independent of where in Ψ
/// anything sits.
pub trait WorldHasher {
    fn binding(&mut self, abs: usize) -> Option<[u8; 32]>;
    fn ty(&mut self, scope: usize, t: &Type) -> Option<[u8; 32]>;
    fn tm(&mut self, scope: usize, t: &Term) -> Option<[u8; 32]>;
}

/// A module's registry contribution, kept beside the session so its
/// position-independent projection can be taken once the hashes of the
/// world under it are known.
#[derive(Clone)]
pub struct RegistryPart {
    /// False for a module whose contribution the caller could not see (one
    /// checked under `--only`, which keeps no delta): it has no projection.
    known: bool,
    scope: Scope,
    events: Vec<DeltaEvent>,
}

impl RegistryPart {
    /// A module whose registry contribution is not known: every digest that
    /// covers it is unavailable, so nothing is moved over it.
    pub fn unknown() -> Self {
        Self { known: false, scope: Scope::new(""), events: Vec::new() }
    }

    /// No registry events: a module of plain `fn`s and `theorem`s.
    pub fn is_inert(&self) -> bool {
        self.known && self.events.is_empty()
    }

    /// The bytes a registry digest is taken over: the scope and each event's
    /// interface encoding with its positions blanked, followed by the content
    /// hashes of what those positions named. Two modules with equal
    /// projections offer a dependent's elaboration the same registry entries,
    /// wherever in Ψ either sits. `None` when a hash is unavailable.
    pub fn projection(&self, h: &mut dyn WorldHasher) -> Option<Vec<u8>> {
        if !self.known {
            return None;
        }
        let mut out = crate::module_image::encode_interface_scope(&self.scope);
        let mut hashes = Vec::new();
        for e in &self.events {
            let blank = match e {
                DeltaEvent::GenDef { key, abs } => {
                    hashes.push(h.binding(*abs as usize)?);
                    DeltaEvent::GenDef { key: *key, abs: 0 }
                }
                DeltaEvent::GenTyCode { tag, inline, level } => {
                    hashes.push(h.ty(CLOSED, inline)?);
                    DeltaEvent::GenTyCode { tag: *tag, inline: Rc::new(Type::Nat), level: level.clone() }
                }
                DeltaEvent::GenTyCodeFn { tag, entry } => {
                    hashes.push(h.ty(CLOSED, &entry.template)?);
                    hashes.push(h.ty(CLOSED, &entry.stmt)?);
                    DeltaEvent::GenTyCodeFn {
                        tag: *tag,
                        entry: TyCodeFn { template: Rc::new(Type::Nat), stmt: Rc::new(Type::Nat), ..entry.clone() },
                    }
                }
                DeltaEvent::GenSpineCodes { tag, codes } => {
                    let blank = |parts: &[(Rc<Type>, heather_kernel::level::Level)]| {
                        parts.iter().map(|(_, l)| (Rc::new(Type::Nat), l.clone())).collect::<Vec<_>>()
                    };
                    for (ty, _) in codes.ctors.iter().chain(&codes.nodes) {
                        hashes.push(h.ty(CLOSED, ty)?);
                    }
                    DeltaEvent::GenSpineCodes {
                        tag: *tag,
                        codes: SpineCodes { ctors: blank(&codes.ctors), nodes: blank(&codes.nodes) },
                    }
                }
                DeltaEvent::GenWfSlots { tag, slots } => {
                    hashes.push(h.ty(CLOSED, &slots.shape)?);
                    hashes.push(h.ty(CLOSED, &slots.shape_decoded)?);
                    hashes.push(h.tm(CLOSED, &slots.arity)?);
                    DeltaEvent::GenWfSlots {
                        tag: *tag,
                        slots: WfSlots {
                            shape: Rc::new(Type::Nat),
                            shape_decoded: Rc::new(Type::Nat),
                            arity: Rc::new(Term::Var(LocalVar(0))),
                            level: slots.level.clone(),
                        },
                    }
                }
                DeltaEvent::Derived(info) => {
                    hashes.push(h.binding(info.abs as usize)?);
                    hashes.push(h.ty(CLOSED, &info.ty)?);
                    DeltaEvent::Derived(DerivedInst { abs: 0, ty: Type::Nat, ..info.clone() })
                }
                DeltaEvent::Meta { module, name, slot, definition } => {
                    let at = definition.psi_len as usize;
                    hashes.push(h.tm(at, &definition.term)?);
                    hashes.push(h.ty(at, &definition.stmt)?);
                    DeltaEvent::Meta {
                        module: module.clone(),
                        name: name.clone(),
                        slot: *slot,
                        definition: MetaDef {
                            term: Rc::new(Term::Var(LocalVar(0))),
                            stmt: Rc::new(Type::Nat),
                            psi_len: 0,
                            order: definition.order.clone(),
                        },
                    }
                }
                _ => e.clone(),
            };
            out.extend_from_slice(&crate::module_image::encode_events(std::slice::from_ref(&blank), true));
        }
        for hash in hashes {
            out.extend_from_slice(&hash);
        }
        Some(out)
    }
}

/// What a module's elaboration could observe of the world's names, for the
/// identifiers it might have looked up: [`NameWorld::observations`].
pub struct NameObservations {
    /// The names, their declaring modules and kinds, and each global's
    /// surface signature, in a canonical order.
    pub bytes: Vec<u8>,
    /// The Ψ positions of the observed globals, in the same order: their
    /// content hashes belong in the digest too, and the elaborator does not
    /// hash.
    pub globals: Vec<usize>,
}

/// The identifiers a source text could name: maximal runs of alphanumeric
/// characters, `_` and `'`. A superset of the names its elaboration looks up
/// by what it wrote, and the filter [`NameWorld::observations`]
/// applies to the last segment of each declared name.
pub fn source_identifiers(src: &str) -> BTreeSet<String> {
    identifier_runs(src).map(str::to_string).collect()
}

pub(crate) fn identifier_runs(src: &str) -> impl Iterator<Item = &str> {
    src.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
        .filter(|s| !s.is_empty())
}

/// The world's names as they stood at one moment, kept so that what a
/// module's elaboration could observe of them is computed over the world
/// *under* the module once the elaboration has said what it looked up
/// (`docs/infrastructure/module-interface-cutoff-design.md` §2).
pub struct NameWorld(crate::names::Names);

impl crate::Elaborator {
    /// The world's names now: a snapshot sharing every sealed table.
    pub fn name_world(&self) -> NameWorld {
        NameWorld(self.names.semantic_snapshot())
    }
}

impl NameWorld {
    /// Every name in the world whose last `::` segment `wanted` accepts,
    /// with what it resolves to: its declaring modules and kinds, and for a
    /// global its signature and Ψ position. An upstream edit that changes
    /// none of this for the names a module wrote or looked up did not change
    /// how that module's names resolve.
    pub fn observations(&self, wanted: &dyn Fn(&str) -> bool) -> NameObservations {
        let observed = self.0.observe(&|name| wanted(name.rsplit("::").next().unwrap_or(name)));
        self.observe_names(&observed, false)
    }

    /// Compare exactly the spellings a generator queried, including
    /// qualified lookups through a facade and previously absent names.
    pub(crate) fn generator_observations(&self, queries: &[String]) -> NameObservations {
        let mut wanted = std::collections::BTreeSet::new();
        for name in queries {
            let mut suffix = name.as_str();
            wanted.insert(suffix);
            while let Some((_, tail)) = suffix.split_once("::") {
                wanted.insert(tail);
                suffix = tail;
            }
        }
        let observed = wanted.into_iter().map(|name| {
            (name.to_owned(), self.0.observe_spelling(name))
        }).collect();
        self.observe_names(&observed, true)
    }

    fn observe_names(&self, observed: &BTreeMap<String, Vec<(String, String, u8)>>, generator: bool) -> NameObservations {
        let names = &self.0;
        let mut reached = BTreeMap::new();
        let mut bytes = Vec::new();
        let mut globals = Vec::new();
        let put = |bytes: &mut Vec<u8>, s: &str| {
            bytes.extend_from_slice(&(s.len() as u64).to_le_bytes());
            bytes.extend_from_slice(s.as_bytes());
        };
        for (name, entries) in observed {
            put(&mut bytes, name);
            bytes.extend_from_slice(&(entries.len() as u64).to_le_bytes());
            for (module, origin, kind) in entries {
                put(&mut bytes, module);
                put(&mut bytes, origin);
                bytes.push(*kind);
                if generator {
                    // A qualified lookup can lose its route through an
                    // import while the definition stays in the world.
                    let visible = reached.entry(module).or_insert_with(|| names.reaches(module));
                    bytes.push(u8::from(*visible));
                }
                if let Some(info) = names.global(&crate::names::qkey(origin, name)) {
                    bytes.push(1);
                    globals.push(info.abs as usize);
                    let signature = if generator {
                        crate::module_image::generator_signature(names.surface_lazy_in(origin, name))
                    } else {
                        crate::module_image::encode_interface_signature(&info.params, names.surface_lazy(name))
                    };
                    bytes.extend_from_slice(&(signature.len() as u64).to_le_bytes());
                    bytes.extend_from_slice(&signature);
                } else {
                    bytes.push(0);
                }
            }
        }
        NameObservations { bytes, globals }
    }
}

/// Relocated kernel and registry payloads of one [`crate::decl_record::DeclRecord`].
pub(crate) struct RelocatedDeclParts {
    pub(crate) extension: Vec<GlobalBinding>,
    pub(crate) sealed: Vec<(usize, Rc<SealedProof>)>,
    pub(crate) export_proofs: Vec<(usize, Rc<SealedProof>)>,
    pub(crate) opened_deps: Vec<(usize, Rc<SealedProof>)>,
    pub(crate) events: Vec<DeltaEvent>,
}

/// Collect every Ψ position referenced by a single [`DeltaEvent`] into `col`
/// without rebuilding or cloning any kernel payload (`GlobalPositionCollector`).
fn collect_event_positions<'a>(
    col: &mut GlobalPositionCollector<'a>,
    old_base: usize,
    e: &'a DeltaEvent,
) -> Result<(), RelocationRefusal> {
    match e {
        DeltaEvent::Global { abs, .. } | DeltaEvent::GenDef { abs, .. } => {
            if (*abs as usize) < old_base {
                return Err(RelocationRefusal("a registration names a position below the module"));
            }
        }
        DeltaEvent::GenTyCode { inline, .. } => {
            col.collect_closed_ty_rc(inline).map_err(|_| NOT_CLOSED)?;
        }
        DeltaEvent::GenTyCodeFn { entry, .. } => {
            col.collect_closed_ty_rc(&entry.template).map_err(|_| NOT_CLOSED)?;
            col.collect_closed_ty_rc(&entry.stmt).map_err(|_| NOT_CLOSED)?;
        }
        DeltaEvent::GenSpineCodes { codes, .. } => {
            for (ty, _) in codes.ctors.iter().chain(&codes.nodes) {
                col.collect_closed_ty_rc(ty).map_err(|_| NOT_CLOSED)?;
            }
        }
        DeltaEvent::GenWfSlots { slots, .. } => {
            col.collect_closed_ty_rc(&slots.shape).map_err(|_| NOT_CLOSED)?;
            col.collect_closed_ty_rc(&slots.shape_decoded).map_err(|_| NOT_CLOSED)?;
            col.collect_closed_tm_rc(&slots.arity).map_err(|_| NOT_CLOSED)?;
        }
        DeltaEvent::Derived(info) => {
            if (info.abs as usize) < old_base {
                return Err(RelocationRefusal("a registration names a position below the module"));
            }
            col.collect_closed_ty(&info.ty).map_err(|_| NOT_CLOSED)?;
        }
        DeltaEvent::Meta { definition, .. } => {
            let p = definition.psi_len as usize;
            if p < old_base {
                return Err(RelocationRefusal("a payload is scoped below the module"));
            }
            col.collect_tm_rc(p, &definition.term).map_err(|_| NO_COUNTERPART)?;
            col.collect_ty_rc(p, &definition.stmt).map_err(|_| NO_COUNTERPART)?;
        }
        DeltaEvent::Name { .. }
        | DeltaEvent::GenFamLevels { .. }
        | DeltaEvent::Inductive { .. }
        | DeltaEvent::Class { .. }
        | DeltaEvent::Instance { .. }
        | DeltaEvent::UseInstance { .. }
        | DeltaEvent::Designation { .. }
        | DeltaEvent::Evidence(_)
        | DeltaEvent::Registered { .. }
        | DeltaEvent::Csimp(_)
        | DeltaEvent::Interface { .. }
        | DeltaEvent::Repr { .. }
        | DeltaEvent::Impl { .. }
        | DeltaEvent::Access { .. }
        | DeltaEvent::InternalAccess { .. } => {}
    }
    Ok(())
}

/// Exhaustively collect every upstream Ψ position `< base_psi_len` referenced
/// by one declaration's bindings, sealed proofs, opened dependency proofs,
/// glued interface dependencies, or logical `DeltaEvent`s using the
/// zero-allocation [`GlobalPositionCollector`].
pub(crate) fn collect_decl_dep_positions(
    base_psi_len: usize,
    extension: &[GlobalBinding],
    sealed: &[(usize, Rc<SealedProof>)],
    export_proofs: &[(usize, Rc<SealedProof>)],
    opened_deps: &[(usize, Rc<SealedProof>)],
    glued_deps: &[usize],
    events: &[DeltaEvent],
) -> Vec<usize> {
    let mut col = GlobalPositionCollector::new();
    for &a in glued_deps {
        col.insert_position(a);
    }
    for (i, b) in extension.iter().enumerate() {
        let _ = col.collect_binding(base_psi_len + i, b);
    }
    // Recapture after an incremental hit needs only positions. Reuse
    // the validator's constant offsets. Scoped indices still require
    // the full traversal.
    for (a, _) in opened_deps {
        col.insert_position(*a);
    }
    let own = sealed.iter().chain(export_proofs).map(|(i, proof)| (base_psi_len + *i, proof));
    for (scope, proof) in own.chain(opened_deps.iter().map(|(a, proof)| (*a, proof))) {
        if !matches!(crate::module_image::ImageProof::relocate_constants(proof, |p| {
            col.insert_position(p);
            Some(p)
        }), Some(Ok(_))) {
            let _ = col.collect_tm_rc(scope, proof.term());
        }
    }
    for e in events {
        let _ = collect_event_positions(&mut col, base_psi_len, e);
    }
    col.into_positions_below(base_psi_len).into_iter().collect()
}

/// Relocate one [`crate::decl_record::DeclRecord`]'s bindings, sealed proofs,
/// opened dependency proofs, and events onto `new_base` using `map` for
/// upstream positions `< record.base_psi_len`.
pub(crate) fn relocate_decl_record_parts(
    record: &crate::decl_record::DeclRecord,
    new_base: usize,
    map: &mut dyn FnMut(usize) -> Option<usize>,
) -> Result<RelocatedDeclParts, RelocationRefusal> {
    let old_base = record.base_psi_len;
    let mut m = Mover {
        old_base,
        new_base,
        map,
        reindexer: GlobalReindexer::new(),
    };
    let extension = record
        .extension
        .iter()
        .enumerate()
        .map(|(i, b)| m.binding(old_base + i, b))
        .collect::<Result<Vec<_>, _>>()?;
    let mut own = |(i, proof): &(usize, Rc<SealedProof>)| {
        Ok((*i, m.move_proof(old_base + *i, proof, false)?))
    };
    let sealed = record.sealed.iter().map(&mut own).collect::<Result<Vec<_>, RelocationRefusal>>()?;
    let export_proofs = record.export_proofs.iter().map(own).collect::<Result<Vec<_>, RelocationRefusal>>()?;
    let opened_deps = record.opened_deps.iter().map(|(a, proof)| {
        let target = m.abs(*a).ok_or(NO_COUNTERPART)?;
        Ok((target, m.move_proof(*a, proof, true)?))
    }).collect::<Result<Vec<_>, RelocationRefusal>>()?;
    let events = record
        .events
        .iter()
        .map(|e| m.event(e))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(RelocatedDeclParts {
        extension,
        sealed,
        export_proofs,
        opened_deps,
        events,
    })
}
