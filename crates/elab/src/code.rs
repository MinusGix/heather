//! Quoting a kernel type into its **code** — the `Type → Term : Ty l`
//! direction of the Tarski universe (docs/language/surface-polymorphism.md §2.2).
//!
//! The kernel already has the other direction: `El^l ⌜T⌝ ⇝ T` is a reduction
//! (`crates/kernel/src/reduce.rs:77`), every code has a formation rule
//! (`typing.rs:731`) and a congruence (`conv.rs:632`). So this module is the
//! elaborator's half, needed in exactly two places: a written type argument
//! (`f<List<Nat>>(…)`) and a solved implicit one.
//!
//! It is **partial on purpose**. A former with no code — a universe above the
//! ones that have one, a `UPi` — returns `None` and becomes a diagnostic
//! rather than a wrong term. And it cannot be silently wrong in the other
//! direction either: a code that decodes to something else is a kernel
//! rejection when the declaration is re-checked, since the parameter's type
//! is `El A` and the argument's is whatever `⌜·⌝` actually said.

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::BuildHasherDefault;

use heather_kernel::rc::Rc;

use heather_kernel::term::{Term, Type};

type PtrMemo<V> = HashMap<usize, V, BuildHasherDefault<crate::layered::WordHasher>>;

/// Bounded per-thread cache of `code_of_rc` for shared `Rc<Type>` nodes.
///
/// `code_of` is a pure structural function of an immutable `Type` (depends on
/// no scope, registry, or Ψ). Holding the key `Rc<Type>` keeps its address
/// pinned for the entry's lifetime; clearing at `BOUND` bounds memory just
/// like `gendefs::INSTANCES`.
struct CodeCache {
    entries: PtrMemo<(Rc<Type>, Option<Rc<Term>>)>,
}

impl CodeCache {
    const BOUND: usize = 1 << 11;

    fn new() -> Self {
        Self { entries: PtrMemo::default() }
    }

    fn get(&self, key: usize) -> Option<Option<Rc<Term>>> {
        self.entries.get(&key).map(|(_, v)| v.as_ref().map(Rc::clone))
    }

    fn insert(&mut self, key: usize, ty: &Rc<Type>, out: &Option<Rc<Term>>) {
        if self.entries.len() >= Self::BOUND {
            self.entries.clear();
        }
        self.entries.insert(key, (Rc::clone(ty), out.as_ref().map(Rc::clone)));
    }
}

thread_local! {
    static CODE_CACHE: RefCell<CodeCache> = RefCell::new(CodeCache::new());
}

/// `⌜T⌝ : Ty l`, where `l` is `T`'s level. `None` for a type this universe
/// has no code for.
///
/// Every arm mirrors one line of `reduce.rs`'s `decode`, in the same order,
/// so the round trip `El ⌜T⌝ ⇝ T` is checkable by reading the two side by
/// side rather than by trusting a comment. `El` itself is the identity: the
/// code of a decoded code is the code.
///
/// Preserves DAG sharing across shared `Rc<Type>` children via per-call and
/// bounded per-thread memoization so repeated sub-types are quoted once and
/// downstream equality / hashing see a shared DAG instead of an expanded tree.
pub(crate) fn code_of(t: &Type) -> Option<Term> {
    let mut memo: Option<PtrMemo<Option<Rc<Term>>>> = None;
    code_of_inner(t, &mut memo)
}

/// [`code_of`] returning an `Rc<Term>` directly: for `Type::El { tm, .. }`
/// this reuses `Rc::clone(tm)` with zero cloning or allocation, preserving
/// pointer identity for downstream caches like `gendefs::Instances`.
pub(crate) fn code_of_to_rc(t: &Type) -> Option<Rc<Term>> {
    if let Type::El { tm, .. } = t {
        return Some(Rc::clone(tm));
    }
    let mut memo: Option<PtrMemo<Option<Rc<Term>>>> = None;
    code_of_inner(t, &mut memo).map(Rc::new)
}

/// [`code_of`] starting from a shared `&Rc<Type>`, hitting `CODE_CACHE` at
/// the root as well as on interior nodes and returning the cached `Rc<Term>`
/// directly so repeated quotes share one `Rc<Term>` address.
pub(crate) fn code_of_rc_root(t: &Rc<Type>) -> Option<Rc<Term>> {
    let mut memo: Option<PtrMemo<Option<Rc<Term>>>> = None;
    code_of_rc(t, &mut memo)
}

fn code_of_rc(t: &Rc<Type>, memo: &mut Option<PtrMemo<Option<Rc<Term>>>>) -> Option<Rc<Term>> {
    if let Type::El { tm, .. } = &**t {
        return Some(Rc::clone(tm));
    }
    let shared = Rc::strong_count(t) > 1;
    let key = Rc::as_ptr(t) as usize;
    if shared {
        if let Some(m) = memo.as_ref()
            && let Some(hit) = m.get(&key)
        {
            return hit.as_ref().map(Rc::clone);
        }
        if let Some(hit) = CODE_CACHE.with(|c| c.borrow().get(key)) {
            if let Some(m) = memo.as_mut() {
                m.insert(key, hit.as_ref().map(Rc::clone));
            }
            return hit;
        }
    }
    let out = code_of_inner(t, memo).map(Rc::new);
    if shared {
        memo.get_or_insert_with(PtrMemo::default)
            .insert(key, out.as_ref().map(Rc::clone));
        CODE_CACHE.with(|c| c.borrow_mut().insert(key, t, &out));
    }
    out
}

fn code_of_inner(t: &Type, memo: &mut Option<PtrMemo<Option<Rc<Term>>>>) -> Option<Term> {
    Some(match t {
        Type::Nat => Term::TmNat,
        Type::Ty(l) => Term::TmTy(l.clone()),
        Type::El { tm, .. } => (**tm).clone(),
        Type::Pi {
            dom_level,
            cod_level,
            dom,
            cod,
        } => Term::TmPi {
            dom_level: dom_level.clone(),
            cod_level: cod_level.clone(),
            dom: code_of_rc(dom, memo)?,
            cod: code_of_rc(cod, memo)?,
        },
        Type::Id {
            level,
            ty,
            lhs,
            rhs,
        } => Term::TmId {
            level: level.clone(),
            ty: code_of_rc(ty, memo)?,
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
        },
        Type::Sigma {
            fst_level,
            snd_level,
            fst,
            snd,
        } => Term::TmSigma {
            fst_level: fst_level.clone(),
            snd_level: snd_level.clone(),
            fst: code_of_rc(fst, memo)?,
            snd: code_of_rc(snd, memo)?,
        },
        Type::Unit { level } => Term::TmUnit {
            level: level.clone(),
        },
        Type::Empty { level } => Term::TmEmpty {
            level: level.clone(),
        },
        Type::Sum {
            lhs_level,
            rhs_level,
            lhs,
            rhs,
        } => Term::TmSum {
            lhs_level: lhs_level.clone(),
            rhs_level: rhs_level.clone(),
            lhs: code_of_rc(lhs, memo)?,
            rhs: code_of_rc(rhs, memo)?,
        },
        Type::W {
            shape_level,
            pos_level,
            shape,
            pos,
        } => Term::TmW {
            shape_level: shape_level.clone(),
            pos_level: pos_level.clone(),
            shape: code_of_rc(shape, memo)?,
            pos: code_of_rc(pos, memo)?,
        },
        Type::Vec { level, elem, len } => Term::TmVec {
            level: level.clone(),
            elem: code_of_rc(elem, memo)?,
            len: Rc::clone(len),
        },
        Type::Fin { len } => Term::TmFin {
            len: Rc::clone(len),
        },
        Type::Squash { level, ty } => Term::TmSquash {
            level: level.clone(),
            ty: code_of_rc(ty, memo)?,
        },
        // The index equation of a forded family
        // (`docs/archive/inductive-fording-lowering.md` §6.2): having a code is what
        // lets a forded family be a *field* of another declaration.
        Type::SEq {
            level,
            ty,
            lhs,
            rhs,
        } => Term::TmSEq {
            level: level.clone(),
            ty: code_of_rc(ty, memo)?,
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
        },
        Type::Wf {
            level,
            shape,
            arity,
        } => Term::TmWf {
            level: level.clone(),
            shape: code_of_rc(shape, memo)?,
            arity: Rc::clone(arity),
        },
        // The dependent tuple and the indexed fixed point
        // (docs/kernel/iwf-former-design.md §6): the family, index type and shapes
        // coded under the binders they already have; the arity, output and
        // child index and the index are terms and ride across.
        Type::DVec { level, len, fam } => Term::TmDVec {
            level: level.clone(),
            len: Rc::clone(len),
            fam: code_of_rc(fam, memo)?,
        },
        Type::IWf { sig, index } => Term::TmIWf {
            level: sig.level.clone(),
            idx_level: sig.idx_level.clone(),
            idx: code_of_rc(&sig.idx, memo)?,
            shape: code_of_rc(&sig.shape, memo)?,
            arity: Rc::clone(&sig.arity),
            out: Rc::clone(&sig.out),
            child: Rc::clone(&sig.child),
            index: Rc::clone(index),
        },
        // The coinductive former (docs/kernel/kernel-m-codes-design.md §1): the
        // index is part of the code, and the pieces are coded under the
        // binders they already have.
        Type::M { sig, index } => Term::TmM {
            level: sig.level.clone(),
            pos_level: sig.pos_level.clone(),
            idx_level: sig.idx_level.clone(),
            idx: code_of_rc(&sig.idx, memo)?,
            shape: code_of_rc(&sig.shape, memo)?,
            pos: code_of_rc(&sig.pos, memo)?,
            next: Rc::clone(&sig.next),
            index: Rc::clone(index),
        },
        // No code: `UPi` is layer m, and the box/context formers are not
        // types a type argument can be.
        _ => return None,
    })
}