//! K1 declaration checking. The checked prefix belongs to its arena and is never
//! serialized by expression snapshots. Fuel includes open-node rewrites
//! and canonical level traversal.
use super::*;
use ExprId as E;
use k1::LevelExpr as L;
#[path = "nominal.rs"]
mod nominal;
pub use nominal::*;
#[path = "scratch.rs"]
mod scratch;
#[path = "value.rs"]
mod value;
#[path = "judge.rs"]
mod judge;
#[path = "recheck.rs"]
mod recheck;
#[path = "calls.rs"]
mod calls;
#[path = "matching.rs"]
mod matching;
pub use matching::Pair;
#[path = "fast.rs"]
mod fast;
#[path = "facts.rs"]
mod facts;
#[path = "words.rs"]
mod words;
#[path = "vm.rs"]
mod vm;
#[path = "spell.rs"]
mod spell;
pub use spell::Speller;
pub use facts::{CheckedBlock, CheckedEntry};
pub(super) use {facts::{FactRef, FactScratch}, fast::Op, value::Rows, vm::VmDef, words::WordType};

#[derive(Clone, Copy, Debug)]
pub enum Decl {
    Axiom(E),
    Def(E, E),
    Theorem(E, E),
}
#[derive(Clone)]
pub(super) struct Entry {
    params: u16,
    opaque: bool,
    ty: E,
    body: Option<E>,
    fact: Option<FactRef>,
    steps: u64,
}

impl Arena {
    fn checker(&mut self, params: u16, fuel: Fuel) -> Checker<'_> {
        Checker {
            ctx: std::mem::take(&mut self.context),
            vm: value::Values::new(std::mem::take(&mut self.rows)),
            base: self.prefix.len(),
            db: self,
            params,
            count: crate::tally::Count::new(fuel.remaining()),
            f: fuel,
            trying: false,
            query: false,
            open: None,
        }
    }
    /// Publish only after checking both type and body. Only Def unfolds.
    pub fn add(&mut self, params: u16, decl: Decl, fuel: u64) -> Result<u32> {
        self.add_metered(params, decl, &mut Fuel::new(fuel))
    }

    pub(super) fn add_metered(&mut self, params: u16, decl: Decl, fuel: &mut Fuel) -> Result<u32> {
        let id = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        id.checked_add(1).ok_or(Error::Overflow)?;
        let ty = match decl {
            Decl::Axiom(t) | Decl::Def(t, _) | Decl::Theorem(t, _) => t,
        };
        self.validate_ids(&[ty])?;
        if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
            self.validate_ids(&[b])?;
        }
        if let Some(id) = self.try_take_over_simple(params, decl, fuel)? {
            return Ok(id);
        }
        let start_fuel = fuel.remaining();
        let mut sort_steps = 0u64;
        let opaque = matches!(decl, Decl::Theorem(..));
        let id = self.transaction_metered(params, fuel, |c| {
            assert!(c.open.is_none());
            let before_sort = c.f.remaining();
            c.sort_id(ty)?;
            sort_steps = before_sort - c.f.remaining();
            let mut body = None;
            if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
                c.check(b, ty)?;
                if matches!(decl, Decl::Def(..)) {
                    body = Some(b)
                }
            }
            c.db.prefix.push(Entry { params, opaque, ty, body, fact: None, steps: 0 })?;
            Ok(id)
        })?;
        self.recognize(id);
        if !self.no_fact_cache && self.doubts.is_none() {
            let total_steps = start_fuel - fuel.remaining();
            self.record_simple(id, params, decl, sort_steps, total_steps);
        }
        Ok(id)
    }

    /// Check type and body in a scratch transaction without publishing to `prefix`.
    pub(super) fn check_without_publishing(&mut self, params: u16, decl: Decl, fuel: &mut Fuel) -> Result<()> {
        let ty = match decl {
            Decl::Axiom(t) | Decl::Def(t, _) | Decl::Theorem(t, _) => t,
        };
        self.validate_ids(&[ty])?;
        if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
            self.validate_ids(&[b])?;
        }
        self.transaction_metered(params, fuel, |c| {
            assert!(c.open.is_none());
            c.sort_id(ty)?;
            if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
                c.check(b, ty)?;
            }
            Ok(())
        })
    }
    /// Check a theorem's proof body against an already-checked type `ty`
    /// without publishing to `prefix`.
    pub(super) fn check_theorem_body(&mut self, params: u16, ty: E, body: E, fuel: &mut Fuel) -> Result<()> {
        self.validate_ids(&[ty, body])?;
        self.transaction_metered(params, fuel, |c| {
            assert!(c.open.is_none());
            c.check(body, ty)
        })
    }
    /// Checked weak-head reduction. Export before releasing scratch nodes.
    pub fn whnf(&mut self, params: u16, e: E, fuel: u64) -> Result<k1::Expr> {
        self.whnf_in(params, &[], e, fuel)
    }

    /// As in k1, check each local domain in its outermost-first prefix.
    pub fn whnf_in(&mut self, params: u16, ctx: &[E], e: E, fuel: u64) -> Result<k1::Expr> {
        self.validate_ids(&[e])?;
        self.transaction(params, fuel, |c| {
            c.query = true;
            for &dom in ctx {
                c.db.validate_ids(&[dom])?;
                c.sort_id(dom)?;
                c.ctx.push(dom);
            }
            c.head(e)
        })
    }
    pub fn def_eq(&mut self, params: u16, a: E, b: E, fuel: u64) -> Result<bool> {
        self.validate_ids(&[a, b])?;
        self.transaction(params, fuel, |c| {
            c.same_closed(a, b)
        })
    }
    /// Checked weak-head reduction, leaving nothing behind. `ctx` has the types
    /// of the free variables, outermost first.
    pub fn evaluate(&mut self, params: u16, ctx: &[k1::Expr], e: &k1::Expr, fuel: &mut Fuel) -> Result<k1::Expr> {
        self.transaction_metered(params, fuel, |c| { c.enter(ctx)?; let e = c.db.import(e)?; c.head(e) })
    }
    /// Like `evaluate`, collapsing chained `Val::Plus` / `Succ` layers into a single `Nat` literal.
    pub fn evaluate_nat(&mut self, params: u16, ctx: &[k1::Expr], e: &k1::Expr, fuel: &mut Fuel) -> Result<k1::Expr> {
        self.transaction_metered(params, fuel, |c| { c.enter(ctx)?; let e = c.db.import(e)?; c.head_nat(e) })
    }
    /// Whether two terms have the same type and are equal.
    pub fn agree(&mut self, params: u16, ctx: &[k1::Expr], a: &k1::Expr, b: &k1::Expr, fuel: &mut Fuel) -> Result<bool> {
        self.transaction_metered(params, fuel, |c| {
            c.enter(ctx)?;
            let (a, b) = (c.db.import(a)?, c.db.import(b)?);
            c.same_closed(a, b)
        })
    }
    /// Checked weak-head reduction directly on arena IDs constructed by `build`
    /// and read back by `read` before the transaction rewinds scratch state.
    pub fn evaluate_with<S, R>(
        &mut self,
        params: u16,
        fuel: &mut Fuel,
        state: &mut S,
        build: impl FnOnce(&mut S, &mut Arena) -> Result<(Vec<E>, E)>,
        read: impl FnOnce(&mut S, &Arena, E) -> Result<R>,
    ) -> Result<R> {
        self.transaction_metered(params, fuel, |c| {
            let (ctx, e) = build(state, c.db)?;
            c.db.validate_ids(&[e])?;
            c.enter_ids(&ctx)?;
            c.sync()?;
            c.infer_value(e)?;
            let e = c.delay(e, c.vm.env())?;
            let head = c.force(e)?;
            let head = c.quote(head)?;
            read(state, c.db, head)
        })
    }
    /// Whether two terms built directly as arena IDs have the same type and are equal.
    pub fn agree_with<S>(
        &mut self,
        params: u16,
        fuel: &mut Fuel,
        state: &mut S,
        build: impl FnOnce(&mut S, &mut Arena) -> Result<(Vec<E>, E, E)>,
    ) -> Result<bool> {
        self.transaction_metered(params, fuel, |c| {
            let (ctx, a, b) = build(state, c.db)?;
            c.db.validate_ids(&[a, b])?;
            c.enter_ids(&ctx)?;
            c.same_closed(a, b)
        })
    }

    /// Infer the type of `e` without unfolding head aliases, leaving no scratch behind.
    pub fn infer_expr(&mut self, params: u16, e: &k1::Expr, fuel: u64) -> Result<k1::Expr> {
        self.transaction(params, fuel, |c| {
            let e = c.db.import(e)?;
            let ty = c.infer_value(e)?;
            let q = c.quote_delayed(ty)?;
            c.db.export(q)
        })
    }

    /// Check a `k1::Decl` against this prefix without publishing anything.
    pub fn check_expr_decl(&mut self, d: &k1::Decl, fuel: u64) -> Result<()> {
        match d {
            k1::Decl::Axiom { univ_params, ty } => self.transaction(*univ_params, fuel, |c| {
                let ty = c.db.import(ty)?;
                c.sort_id(ty)?;
                Ok(())
            }),
            k1::Decl::Def { univ_params, ty, body, .. } => self.transaction(*univ_params, fuel, |c| {
                let ty = c.db.import(ty)?;
                let body = c.db.import(body)?;
                c.sort_id(ty)?;
                c.check(body, ty)
            }),
            k1::Decl::IndBlock(b) => {
                if self.checkpoint.is_none() {
                    let cp = self.checkpoint();
                    let block = match import_k1_ind(self, b) {
                        Ok(block) => block,
                        Err(e) => {
                            let _ = self.rewind(cp);
                            return Err(e);
                        }
                    };
                    self.check_batch(cp, &[BatchDecl::Ind { block: &block, fuel }])
                        .map_err(|(_, e)| e)
                } else {
                    let mut copy = self.copy();
                    let block = import_k1_ind(&mut copy, b)?;
                    copy.add_ind(&block, fuel).map(drop)
                }
            }
            k1::Decl::CoInd(b) => {
                if self.checkpoint.is_none() {
                    let cp = self.checkpoint();
                    let block = match import_k1_coind(self, b) {
                        Ok(block) => block,
                        Err(e) => {
                            let _ = self.rewind(cp);
                            return Err(e);
                        }
                    };
                    self.check_batch(cp, &[BatchDecl::Coind { block: &block, fuel }])
                        .map_err(|(_, e)| e)
                } else {
                    let mut copy = self.copy();
                    let block = import_k1_coind(&mut copy, b)?;
                    copy.add_coind(&block, fuel).map(drop)
                }
            }
        }
    }

    /// Export a single committed slot directly into a `k1::Entry` without
    /// rebuilding a reference `Draft` prefix.
    pub fn export_entry(&self, id: u32) -> Result<k1::Entry> {
        let entry = self.prefix.get(id as usize).ok_or(Error::Unknown(id))?;
        let ty = self.export(entry.ty)?;
        let export_field = |f: &FieldDecl| -> Result<k1::FieldDecl> {
            Ok(match f {
                FieldDecl::Plain(e) => k1::FieldDecl::Plain(self.export(*e)?),
                FieldDecl::Rec { member, tele, indices } => k1::FieldDecl::Rec {
                    member: *member,
                    tele: tele.iter().map(|&e| self.export(e)).collect::<Result<_>>()?,
                    indices: indices.iter().map(|&e| self.export(e)).collect::<Result<_>>()?,
                },
            })
        };
        let kind = match self.kinds.get(&id) {
            None => match entry.body {
                Some(b) => k1::Kind::Def(self.export(b)?),
                None if entry.opaque => k1::Kind::Opaque,
                None => k1::Kind::Axiom,
            },
            Some(Kind::Ind) => k1::Kind::Ind,
            Some(&Kind::Struct { params, fields }) => k1::Kind::Struct { params, fields },
            Some(&Kind::StructProj { ctor, params, field }) => {
                k1::Kind::StructProj { ctor, params, field }
            }
            Some(Kind::CoInd) => k1::Kind::CoInd,
            Some(Kind::Ctor { rec, minor, fields }) => k1::Kind::Ctor {
                rec: *rec,
                minor: *minor,
                fields: fields.iter().map(export_field).collect::<Result<_>>()?,
            },
            Some(&Kind::Rec { first, params, prefix, indices }) => {
                k1::Kind::Rec { first, params, prefix, indices }
            }
            Some(&Kind::Corec { params, fields }) => k1::Kind::Corec { params, fields },
            Some(Kind::Proj { corec, target, field, shape }) => k1::Kind::Proj {
                corec: *corec,
                target: *target,
                field: *field,
                shape: export_field(shape)?,
            },
        };
        Ok(k1::Entry { univ_params: entry.params, ty, kind })
    }
}

/// One declaration in an atomic [`Arena::add_batch`] / [`Arena::check_batch`].
#[derive(Clone, Copy, Debug)]
pub enum BatchDecl<'a> {
    Term { params: u16, decl: Decl, fuel: u64 },
    Ind { block: &'a IndBlock, fuel: u64 },
    Coind { block: &'a CoIndDecl, fuel: u64 },
}

fn import_k1_fields(db: &mut Arena, fs: &[k1::FieldDecl]) -> Result<Vec<FieldDecl>> {
    fs.iter()
        .map(|f| {
            Ok(match f {
                k1::FieldDecl::Plain(t) => FieldDecl::Plain(db.import(t)?),
                k1::FieldDecl::Rec { member, tele, indices } => FieldDecl::Rec {
                    member: *member,
                    tele: tele.iter().map(|t| db.import(t)).collect::<Result<_>>()?,
                    indices: indices.iter().map(|t| db.import(t)).collect::<Result<_>>()?,
                },
            })
        })
        .collect()
}

fn import_k1_ind(db: &mut Arena, b: &k1::IndBlock) -> Result<IndBlock> {
    let params = b.params.iter().map(|t| db.import(t)).collect::<Result<_>>()?;
    let mut members = Vec::with_capacity(b.members.len());
    for m in &b.members {
        let indices = m.indices.iter().map(|t| db.import(t)).collect::<Result<_>>()?;
        let mut ctors = Vec::with_capacity(m.ctors.len());
        for c in &m.ctors {
            ctors.push(CtorDecl {
                fields: import_k1_fields(db, &c.fields)?,
                result_indices: c.result_indices.iter().map(|t| db.import(t)).collect::<Result<_>>()?,
            });
        }
        members.push(IndDecl { indices, sort: m.sort.clone(), ctors });
    }
    Ok(IndBlock { eta: b.eta, univ_params: b.univ_params, params, members })
}

fn import_k1_coind(db: &mut Arena, b: &k1::CoIndDecl) -> Result<CoIndDecl> {
    Ok(CoIndDecl {
        univ_params: b.univ_params,
        params: b.params.iter().map(|t| db.import(t)).collect::<Result<_>>()?,
        indices: b.indices.iter().map(|t| db.import(t)).collect::<Result<_>>()?,
        sort: b.sort.clone(),
        fields: import_k1_fields(db, &b.fields)?,
    })
}

struct Checker<'a> {
    db: &'a mut Arena,
    /// Declarations from here on are still being checked.
    base: usize,
    params: u16,
    f: Fuel,
    /// Inside an attempt to compare calls by their arguments.
    trying: bool,
    /// Evaluating or comparing terms in a caller's local context.
    query: bool,
    /// Set while someone asks how to fill holes, and never for a declaration.
    open: Option<matching::Open>,
    /// Set while someone asks which definitions this opens.
    count: Option<Box<crate::tally::Count>>,
    /// The telescope as terms. `vm` holds the same context as values.
    ctx: Vec<E>,
    vm: value::Values,
}
impl Checker<'_> {
    #[inline]
    fn count_opened(&mut self, id: u32) {
        if let Some(count) = &mut self.count { count.open(id, self.f.remaining()) }
    }
    fn enter(&mut self, ctx: &[k1::Expr]) -> Result<()> {
        self.query = true;
        for dom in ctx {
            let dom = self.db.import(dom)?;
            self.sort_id(dom)?;
            self.ctx.push(dom);
        }
        self.sync()
    }
    fn enter_ids(&mut self, ctx: &[E]) -> Result<()> {
        self.query = true;
        self.db.validate_ids(ctx)?;
        for &dom in ctx {
            self.sort_id(dom)?;
            self.ctx.push(dom);
        }
        self.sync()
    }
    fn head(&mut self, e: E) -> Result<k1::Expr> {
        self.sync()?;
        self.infer_value(e)?;
        let e = self.delay(e, self.vm.env())?;
        let head = self.force(e)?;
        let head = self.quote(head)?;
        self.db.export(head)
    }
    fn head_nat(&mut self, e: E) -> Result<k1::Expr> {
        self.sync()?;
        self.infer_value(e)?;
        let e = self.delay(e, self.vm.env())?;
        let head = self.force_nat(e)?;
        let head = self.quote(head)?;
        self.db.export(head)
    }
    fn same_closed(&mut self, a: E, b: E) -> Result<bool> {
        let ty = self.infer_value(a)?;
        self.check_value(b, ty)?;
        let (a, b) = (self.delay(a, self.vm.env())?, self.delay(b, self.vm.env())?);
        self.same_term(a, b, ty)
    }
    fn sort_id(&mut self, e: E) -> Result<LevelId> {
        self.sync()?;
        self.sort_of(e)
    }
    fn sort(&mut self, e: E) -> Result<L> {
        let id = self.sort_id(e)?;
        self.db.level_ref(id.0, &mut self.f).cloned()
    }
    fn universe(&mut self, l: L) -> Result<E> {
        let i = self.db.intern_level(&l)?;
        self.db.at_level(Sort, i)
    }
    fn level<'a>(db: &'a Arena, params: u16, i: u32, fuel: &mut Fuel) -> Result<&'a L> {
        fuel.tick()?;
        let l = db.level_ref(i, fuel)?;
        if l.offsets().iter().any(|&(p, _)| p >= params) {
            return Err(Error::Level);
        }
        Ok(l)
    }
    fn squashed_app(&mut self, f: E, x: E) -> Result<E> {
        let fx = self.db.make(App, &[f, x])?;
        self.db.make(Squash, &[fx])
    }
}

#[cfg(test)]
#[path = "nominal_tests.rs"]
mod nominal_tests;
