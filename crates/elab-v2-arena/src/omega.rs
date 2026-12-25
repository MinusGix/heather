//! Lazy reference prefix and transactional arithmetic installation.
use super::*;
use heather_k1_omega::NatArithLemmas;
use heather_k1_tactics::NatOrder;

/// `linarith` is about `Nat` after all.
pub(super) const NAT_LINARITH: &str = "linarith: a goal about Nat";
pub(super) const MISSING_ARITHMETIC: &str = "this Nat operation needs the arithmetic library. Add `import std::num;`";

#[derive(Default)]
pub(super) struct State {
    pub env: k::Draft,
    /// How many late imports `env` has.
    late: usize,
    pub omega: Option<NatArithLemmas>,
    pub decreases: Option<decreases::Support>,
    pub order: Option<Order>,
    /// What `ring` knows about the operations of `omega`.
    pub ring: std::sync::OnceLock<Vec<k::Expr>>,
    pub pending: Vec<k::Decl>,
    pub(super) use_order: bool,
    pub dispatching: bool,
    pub assumptions: std::cell::RefCell<heather_k1_tactics::live::Assumptions>,
    pub live: std::cell::RefCell<Option<heather_k1_tactics::live::CompiledTacticLib<k1_arena::Arena>>>,
}
#[derive(Clone)]
pub(super) struct Order {
    start: u32,
    pub laws: NatOrder,
    pub ops: [u32; 4],
}

impl From<k::Error> for Box<Error> {
    fn from(e: k::Error) -> Self {
        let message = match e {
            k::Error::Fuel => "tactic kernel: ran out of steps before deciding the goal".into(),
            _ => format!("tactic kernel: {e:?}"),
        };
        let mut error = Error::kernel(e, "tactic kernel");
        error.message = message;
        error
    }
}

impl State {
    /// The same declarations and lemmas, without what was built from them.
    fn copy(&self) -> Self {
        let Self { env, late, omega, decreases, order, ring, pending, use_order, dispatching, assumptions: _, live: _ } = self;
        Self { env: env.clone(), late: *late, omega: omega.clone(), decreases: *decreases, order: order.clone(), ring: ring.clone(),
            pending: pending.clone(), use_order: *use_order, dispatching: *dispatching, assumptions: Default::default(), live: Default::default() }
    }
}

impl Module {
    /// Give the tactics the declarations so far, which the first one to run
    /// would do otherwise.
    pub fn prepare_tactics(&mut self) {
        let mut state = self.tactics.take().unwrap_or_default();
        // Whatever is wrong will be found again by the first that needs it.
        let _ = self.sync_tactics_env(&mut state);
        self.tactics = Some(state);
    }

    /// Another module at the same point, between two declarations. It saves
    /// loading the imports and going over the declarations so far again.
    pub fn copy(&self) -> Self {
        Self {
            grind: self.grind.clone(),
            kept: Default::default(),
            registrations: self.registrations.clone(),
            producers: self.producers.clone(),
            late: self.late.clone(),
            derivations: self.derivations.clone(),
            generating: self.generating,
            tactics: self.tactics.as_ref().map(|state| Box::new(state.copy())),
            guesses: self.guesses.clone(),
            ways: self.ways.clone(),
            intern: self.intern,
            auto_intern: self.auto_intern,
            scratch: None,
            db: self.db.borrow().copy().into(),
            nat: self.nat,
            vars: self.vars,
            arities: self.arities.clone(),
            bars: self.bars.clone(),
            names: self.names.clone(),
            loops: self.loops.clone(),
            scope: self.scope.clone(),
            defaults: self.defaults.clone(),
            lends: self.lends.clone(),
            called: self.called.clone(),
            warnings: Default::default(),
            equations: self.equations.clone(),
            constructors: self.constructors.clone(),
            modes: self.modes.clone(),
            count: self.count,
            definitions: self.definitions.clone(),
            families: self.families.clone(),
            has_parents: self.has_parents,
            recursors: self.recursors.clone(),
            along_measures: self.along_measures,
            observations: self.observations.clone(),
            instances: self.instances.clone(),
            delta: self.delta.clone(),
            reads: self.reads.clone(),
            head_names: self.head_names.clone(),
            links: self.links.clone(),
            unlinked: self.unlinked.clone(),
            operator_classes: self.operator_classes.clone(),
            notations: self.notations.clone(),
            unknown: self.unknown.clone(),
            private: self.private.clone(),
            explaining: self.explaining,
            format_on_demand: self.format_on_demand,
            told_less: Default::default(),
            missing: self.missing.clone(),
            holes: None,
            record_info: false,
            info: Default::default(),
            stop: None,
            steps: self.steps,
            forward: self.forward.clone(),
            presumed: self.presumed.clone(),
            asked: self.asked.clone(),
            certain: self.certain.clone(),
            restate: self.restate,
            plan: self.plan,
            dry: self.dry,
            blamed: Default::default(),
            remarks: Default::default(),
            written: Default::default(),
        }
    }

    /// Import replay must preserve tactic dispatch, including inline calls
    /// which can select a different arithmetic signature for the whole root.
    pub fn uses_tactics(ast: &s::Ast<'_>, span: Span) -> bool {
        requested(ast, span).by
    }

    /// Order tactics temporarily override an installed omega signature.
    pub fn uses_order(ast: &s::Ast<'_>, span: Span) -> bool {
        requested(ast, span).order
    }

    pub(super) fn operations(&self) -> Option<[u32; 4]> {
        let state = self.tactics.as_ref()?;
        if !state.use_order && let Some(l) = &state.omega {
            return Some([l.add, l.mul, l.le, l.lt]);
        }
        state.order.as_ref().map(|o| o.ops)
    }

    pub(super) fn entry(&self, id: u32) -> k::Result<k::Decl> {
        if self.tactics.as_ref().and_then(|s| s.decreases).is_some_and(|d| d.acc == id) {
            return Ok(decreases::acc_decl());
        }
        if self.families.contains_key(&id) { return self.nominal_block(id) }
        let ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
        let univ_params = self.arity(id);
        Ok(if let Some(&Some(b)) = self.definitions.get(id as usize) {
            k::Decl::Def { univ_params, ty, body: self.db.borrow().export(b)?, reducible: true }
        } else {
            // Opaque theorem bodies are never needed for conversion.
            k::Decl::Axiom { univ_params, ty }
        })
    }

    fn stage(state: &mut State, new_omega: bool, new_acc: bool, new_order: bool) -> Result<()> {
        if new_omega {
            let (laws, block) = NatArithLemmas::install_with_decls(&mut state.env)?;
            state.pending.extend(block);
            state.omega = Some(laws);
        }
        if new_acc {
            let laws = state.omega.clone().unwrap();
            state.decreases = Some(decreases::install_support(state,&laws)?);
        }
        if new_order {
            let start = state.env.len() as u32;
            let (laws, block) = NatOrder::install_with_decls(&mut state.env)?;
            let z = k::Node::Zero.expr();
            let [add, mul, le, lt] = [laws.add(z.clone(),z.clone()), laws.mul(z.clone(),z.clone()),
                laws.le(z.clone(),z.clone()), laws.lt(z.clone(),z)]
                .map(|t| crate::tactics::constant(&t).ok_or(k::Error::Mismatch));
            state.pending.extend(block);
            state.order = Some(Order { start, laws, ops: [add?,mul?,le?,lt?] });
        }
        Ok(())
    }

    /// Reconstruct one deterministic generated installation.
    pub(super) fn load_support(&mut self, name: &str) -> Result<Vec<Checked>> {
        let mut state = self.tactics.take().unwrap_or_default();
        self.sync_tactics_env(&mut state)?;
        match name {
            "#omega/0" if state.omega.is_none() => Self::stage(&mut state, true, false, false)?,
            "#order/0" if state.order.is_none() => Self::stage(&mut state, false, false, true)?,
            "#acc/0" if state.decreases.is_none() && state.omega.is_some() =>
                Self::stage(&mut state, false, true, false)?,
            _ => return Err("unexpected installation".into()),
        }
        let mut batch = Vec::new();
        let first = self.count as u32;
        for d in state.pending.drain(..) {
            if let k::Decl::IndBlock(b) = d {
                let block = decreases::import_ind_block(self.db.get_mut(), &b)?;
                self.count = self.db.get_mut().add_ind(&block, GAS)?.end as usize;
                batch.push(Checked::Block(block));
            } else {
                let decl = term(self.db.get_mut(), &d)?;
                let id = self.db.get_mut().add(0, decl, GAS)?;
                self.count = id as usize + 1;
                if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
                batch.push(Checked::Term(CheckedTerm { decl, univ_params: 0 }));
            }
        }
        self.derivations.append(first, &mut batch.clone());
        self.along_measures = state.decreases.map(|d| d.rec);
        self.tactics = Some(state);
        Ok(batch)
    }

    /// A slot was filled after later ones. Copies of the prefix have to follow.
    pub(super) fn arrived_late(&mut self, slot: u32) {
        self.late.push(slot);
        if let Some(state) = &mut self.tactics {
            state.assumptions.take();
            state.live.take();
        }
    }

    /// Add a slot to a copy of the checked prefix. Returns the next slot.
    pub(super) fn mirror(&self, db: &mut k1_arena::Arena, id: u32) -> k::Result<u32> {
        if self.is_vacant(id) { db.leave(id + 1); return Ok(id + 1) }
        // Declarations before this one can have certificates.
        replay(db, &self.entry(id)?, CERTIFICATE_GAS)
    }

    /// A disposable copy of the checked prefix.
    pub(super) fn replica(&self) -> k::Result<k1_arena::Arena> {
        let mut db = k1_arena::Arena::new(self.intern);
        let mut id = 0;
        while id < self.count as u32 { id = self.mirror(&mut db, id)?; }
        Ok(db)
    }

    pub(super) fn sync_tactics_env(&self, state: &mut State) -> Result<()> {
        let _phase = trace::phase("copy for tactics");
        // The fast kernel has checked these and will check the finished proof. No
        // tactic opens code that comes with its proof.
        let native = self.names.imported("native::native", "Native");
        let signature = |id| -> k::Result<k::Decl> {
            Ok(k::Decl::Axiom { univ_params: self.arity(id), ty: self.db.borrow().export(self.db.borrow().decl_type(id)?)? })
        };
        let add = |id: u32, env: &mut k::Draft| -> Result<()> {
            let mut decl = self.entry(id)?;
            if let k::Decl::Def { univ_params, ty, .. } = &decl
                && let k::Node::Const(head, _) = **ty.spine().0 && Some(head) == native
            {
                decl = k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
            }
            match &decl {
                k::Decl::Def { .. } | k::Decl::Axiom { .. } => env.assume(id, decl)?,
                _ => {
                    let added = if (id as usize) < env.len() { env.fill(id, &decl, GAS) } else { env.add(&decl, GAS) };
                    match added {
                        Ok(_) => {}
                        // It takes too long to check again. Its names and their types are enough
                        // for every proof that doesn't compute with it.
                        Err(k::Error::Fuel | k::Error::Depth | k::Error::Overflow) => {
                            for id in self.block_entries(id) { env.assume(id, signature(id)?)?; }
                        }
                        Err(e) => return Err(e.into()),
                    }
                }
            }
            Ok(())
        };
        for &id in &self.late[state.late..] {
            if (id as usize) < state.env.len() && state.env.is_vacant(id) { add(id, &mut state.env)?; }
        }
        state.late = self.late.len();
        while state.env.len() < self.count {
            let id = state.env.len() as u32;
            // Producers distinguish their sealed theorems from axioms
            // when rebuilding a discarded view after rollback.
            if state.order.as_ref().is_some_and(|o| o.start == id) {
                NatOrder::install(&mut state.env)?;
            } else if state.omega.as_ref().is_some_and(|o| o.add == id) {
                NatArithLemmas::install(&mut state.env)?;
            } else if state.decreases.as_ref().is_some_and(|d| d.acc == id) {
                state.env.add(&decreases::acc_decl(), GAS)?;
            } else if self.is_vacant(id) {
                state.env.leave(id as usize + 1);
            } else {
                add(id, &mut state.env)?;
            }
        }
        Ok(())
    }

    /// Whether the source of a declaration already says that it needs tactics,
    /// and which. Otherwise it only starts over once it meets one.
    pub(super) fn begins_with_tactics(&self, ast: &s::Ast<'_>, root: s::DeclId) -> bool {
        if !matches!(ast[root].kind.item, Item::Theorem(..) | Item::Fn(..)) || self.operations().is_none() || decreases::measure_for(ast, root).is_some() { return false }
        let requested = requested(ast, ast[root].span);
        requested.copy && !requested.order
    }

    #[cold]
    pub(super) fn retry_tactics(&mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>) -> Result<()> {
        // A decreases declaration already synchronized and staged its own
        // arithmetic. Never start a second transaction on its failure.
        if decreases::measure_for(ast,root).is_some() { return Err(original) }
        // The proof was found and was too long. Finding it again won't help.
        if original.resource && original.message == LONG_CERTIFICATE { return Err(original) }
        // It starts again anyway, with what it asked for.
        if self.settled().is_err() { return Err(original) }
        let cold = self.operations().is_none() && original.message == MISSING_ARITHMETIC;
        // Only a function or a theorem can bring the arithmetic along.
        if cold && !matches!(ast[root].kind.item, Item::Theorem(..) | Item::Fn(..)) { return Err(original) }
        let Requested { copy, omega, order, .. } = requested(ast, ast[root].span);
        let span = ast[root].span;
        let within = |at: Span| at.start >= span.start && at.end <= span.end;
        let loops = ast.syntax.iter().any(|item| match *item {
            s::Surface::LoopMeasure(id, _) => within(ast[id].span),
            s::Surface::Index(id) => within(ast[id].span),
            _ => false,
        });
        let loops = loops || ast.stmts.iter().any(|s| matches!(s.kind, s::Stmt::While(..)) && within(s.span));
        // Install arithmetic so an unfinished proof can still show its goal.
        let hole = cold && ast.exprs.iter().any(|n| matches!(n.kind, X::Hole(Some(_)))
            && n.span.start >= span.start && n.span.end <= span.end);
        let asked = self.asked.replace(false);
        let (copy, omega) = (copy || loops || hole || asked, omega || loops || hole || asked);
        if !copy && original.message != hooks::SYNC { return Err(original) }
        // `linarith` has its own order of `Nat`, which `omega` can't read. In a
        // proof about another type both mean the usual one.
        if order && self.has_orders() {
            match self.with_tactics(ast, root, accept, scratch, omega, false) {
                Ok(true) => return Ok(()),
                Err(e) if e.resource => return Err(e),
                Err(e) if e.message != NAT_LINARITH && self.operations().is_some() => {
                    // Nothing says which of the two reasons is the better one.
                    // A proof with `omega` can only have meant the usual order.
                    return match self.with_tactics(ast, root, accept, scratch, omega, true) {
                        Ok(true) => Ok(()),
                        _ => Err(e),
                    }
                }
                _ => {}
            }
        }
        if self.with_tactics(ast, root, accept, scratch, omega, order)? { Ok(()) } else { Err(original) }
    }

    /// Elaborate with tactics. False if they could not be prepared, which says
    /// nothing about the declaration.
    fn with_tactics(&mut self, ast: &s::Ast<'_>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
        omega: bool, order: bool) -> Result<bool> {
        let mut state = self.tactics.take().unwrap_or_default();
        let new_omega = omega && state.omega.is_none();
        let new_order = order && state.order.is_none();
        state.use_order = order;
        state.dispatching = true;
        let prepared = (|| -> Result<()> {
            self.sync_tactics_env(&mut state)?;
            Self::stage(&mut state, new_omega, false, new_order)?;
            Ok(())
        })();
        self.tactics = Some(state);
        let result = match prepared {
            Ok(()) => self.item(ast, root, accept, scratch).map(|()| true),
            Err(_) => Ok(false),
        };
        let state = self.tactics.as_mut().unwrap();
        state.use_order = false;
        state.dispatching = false;
        if !matches!(result, Ok(true)) && (new_omega || new_order) {
            state.env.truncate(self.count);
            state.pending.clear();
            if new_omega { state.omega = None; state.ring = Default::default() }
            if new_order { state.order = None }
        }
        result
    }

    #[cold]
    /// Add a declaration after the helpers and loops it uses, or nothing.
    pub(super) fn publish(&mut self, params: u16, before: &[Decl], decl: &Checked, fuel: u64,
        accept: &mut dyn FnMut(Checked)) -> k::Result<std::ops::Range<u32>> {
        // A published arena prefix cannot be rewound. Preflight the entire
        // batch in a disposable arena before touching the checked prefix. Both
        // have the same limit. The order of the terms can differ and with it the
        // number of steps, so the second time may take twice as many.
        let part = GAS.max(fuel);
        let mut db = self.replica()?;
        let mut inputs = vec![];
        for d in self.tactics.iter().flat_map(|s| &s.pending) {
            replay(&mut db, d, part)?;
            inputs.push(if let k::Decl::IndBlock(b) = d {
                Checked::Block(decreases::import_ind_block(self.db.get_mut(),b).map_err(|_| k::Error::InvalidBlock)?)
            } else {
                Checked::Term(CheckedTerm { decl: term(self.db.get_mut(),d)?, univ_params: 0 })
            });
        }
        let helpers = inputs.len();
        inputs.extend(before.iter().map(|&decl| Checked::Term(CheckedTerm { decl, univ_params: params })));
        for input in &inputs[helpers..] { replay(&mut db, &self.reference_input(input,params)?, part)?; }
        replay(&mut db, &self.reference_input(decl,params)?, fuel)?;
        for input in &inputs {
            let (d, params) = match input {
                Checked::Block(b) => { self.db.get_mut().add_ind(b,2*GAS)?; continue }
                Checked::Term(t) => (t.decl, t.univ_params),
                _ => unreachable!(),
            };
            let id = self.db.get_mut().add(params, d, 2*part)?;
            if let Decl::Def(_, body) = d { self.unfolds(id, body); }
        }
        let range = match decl {
            Checked::Term(d) => {
                let id = self.db.get_mut().add(params, d.decl, 2*fuel)?;
                id..id+1
            }
            Checked::Block(b) => self.db.get_mut().add_ind(b,2*GAS)?,
            Checked::Coind(b) => self.db.get_mut().add_coind(b,2*GAS)?,
        };
        if let Some(s) = &mut self.tactics { s.pending.clear() }
        inputs.into_iter().for_each(accept);
        Ok(range)
    }
}

pub(super) fn term(db: &mut k1_arena::Arena, d: &k::Decl) -> k::Result<Decl> {
    Ok(match d {
        k::Decl::Axiom { ty,.. } => Decl::Axiom(db.import(ty)?),
        k::Decl::Def { ty,body,reducible,.. } => {
            let (t,b) = (db.import(ty)?,db.import(body)?);
            if *reducible { Decl::Def(t,b) } else { Decl::Theorem(t,b) }
        }
        _ => return Err(k::Error::InvalidBlock),
    })
}

/// Bring a declaration into the arena, with other slots for its constants.
pub(super) fn input(db: &mut k1_arena::Arena, d: &k::Decl, slot: &mut dyn FnMut(u32) -> k::Result<u32>) -> k::Result<Checked> {
    use k1_arena::{ExprId, check::{CtorDecl, FieldDecl, IndDecl}};
    type Slot<'a> = &'a mut dyn FnMut(u32) -> k::Result<u32>;
    fn list(db: &mut k1_arena::Arena, xs: &[k::Expr], slot: Slot<'_>) -> k::Result<Vec<ExprId>> {
        xs.iter().map(|x| db.import_at(x, slot)).collect()
    }
    fn fields(db: &mut k1_arena::Arena, fs: &[k::FieldDecl], slot: Slot<'_>) -> k::Result<Vec<FieldDecl>> {
        fs.iter().map(|f| Ok(match f {
            k::FieldDecl::Plain(t) => FieldDecl::Plain(db.import_at(t, slot)?),
            k::FieldDecl::Rec { member,tele,indices } => FieldDecl::Rec {
                member: *member, tele: list(db,tele,slot)?, indices: list(db,indices,slot)?,
            },
        })).collect()
    }
    Ok(match d {
        k::Decl::Axiom { univ_params, ty } => Checked::Term(CheckedTerm { decl: Decl::Axiom(db.import_at(ty, slot)?), univ_params: *univ_params }),
        k::Decl::Def { univ_params, ty, body, reducible } => {
            let (t, b) = (db.import_at(ty, slot)?, db.import_at(body, slot)?);
            Checked::Term(CheckedTerm { decl: if *reducible { Decl::Def(t, b) } else { Decl::Theorem(t, b) }, univ_params: *univ_params })
        }
        k::Decl::CoInd(b) => Checked::Coind(Box::new(CoIndDecl { univ_params: b.univ_params, params: list(db,&b.params,slot)?,
            indices: list(db,&b.indices,slot)?, sort: b.sort.clone(), fields: fields(db,&b.fields,slot)? })),
        k::Decl::IndBlock(b) => {
            let mut block = IndBlock { eta: b.eta, univ_params: b.univ_params, params: list(db,&b.params,slot)?, members: vec![] };
            for m in &b.members {
                let mut ctors = vec![];
                for c in &m.ctors {
                    ctors.push(CtorDecl { fields: fields(db,&c.fields,slot)?, result_indices: list(db,&c.result_indices,slot)? });
                }
                block.members.push(IndDecl { indices: list(db,&m.indices,slot)?, sort: m.sort.clone(), ctors });
            }
            Checked::Block(block)
        }
    })
}

pub(super) fn replay(db: &mut k1_arena::Arena, d: &k::Decl, fuel: u64) -> k::Result<u32> {
    Ok(match input(db, d, &mut Ok)? {
        Checked::Term(t) => db.add(t.univ_params,t.decl,fuel)? + 1,
        Checked::Coind(b) => db.add_coind(&b,GAS)?.end,
        Checked::Block(b) => db.add_ind(&b,GAS)?.end,
    })
}

/// What the tactics that a declaration mentions need.
#[derive(Default)]
pub(super) struct Requested {
    /// Whether there are any, besides those that only put goals up.
    by: bool,
    pub(super) omega: bool,
    order: bool,
    /// Whether one of them works on a copy of the checked prefix. That takes a while to make.
    copy: bool,
}

/// Which tactics a declaration has, with those in proofs inside it.
pub(super) fn requested(ast: &s::Ast<'_>, span: Span) -> Requested {
    let mut found = Requested::default();
    let exprs = ast.exprs_of(span);
    let mut need = |name: &str| {
        if matches!(name, "defer" | "apply") { return }
        found.by = true;
        found.copy |= !matches!(name, "read" | "rule" | "rules");
        match name {
            "omega" | "cutsat" | "le_unique" | "ring" | "abel" | "ground" => found.omega = true,
            "linarith_chain" | "linarith" => found.order = true,
            _ => {}
        }
    };
    exprs.iter().for_each(|n| {
        let mut i = match n.kind {
            X::By(i) => i,
            X::Call(f, _) => {
                if let X::Path(p) = &ast[f].kind
                    && p.len() == 1
                    && tactics::is_tactic(ast[p[0].kind])
                {
                    need(ast[p[0].kind]);
                }
                return;
            }
            _ => return,
        };
        if let X::Block(_,Some(b)) = ast[i].kind { i = b }
        if let X::Call(f,_) = ast[i].kind { i = f }
        if let X::Path(p) = &ast[i].kind && p.len()==1 {
            need(ast[p[0].kind]);
        } else {
            need("");
        }
    });
    if found.order && exprs.iter().any(|n| matches!(&n.kind, X::Path(p) if p.last().is_some_and(|n| ast[n.kind] == "iLe"))) {
        found.omega = true;
    }
    found
}

/// The terms that linear arithmetic can't read, as unknown numbers. Two of
/// them are the same number if they are convertible.
pub(super) struct Atoms<'a> {
    env: &'a k::Env,
    laws: &'a heather_k1_omega::NatArithLemmas,
    universes: u16,
    ctx: &'a [k::Expr],
    fuel: k::Fuel,
    /// Each reduced term, and how it was first written.
    found: Vec<(k::Expr, k::Expr)>,
}

/// How many definitions to go through to find arithmetic.
pub(super) const NAMES: usize = 8;

/// What a definition says for these arguments, or the arm of a match on a
/// constructor. That is one step, so a sum or product in it can be seen.
pub(super) fn unfolded(env: &k::Env, t: &k::Expr) -> k::Result<Option<k::Expr>> {
    let (head, args) = t.spine();
    let k::Node::Const(id, ls) = &**head else { return Ok(None) };
    let mut fuel = k::Fuel::new(GAS);
    match &env.decl(*id)?.kind {
        k::Kind::Def(body) => { let f = fuel.levels(body, ls)?; Ok(Some(applied(&mut fuel, f, &args)?)) }
        &k::Kind::Rec { first, params, prefix, indices: 0 } if let Some(value) = args.get(prefix) => {
            let (ctor, values) = value.spine();
            let k::Node::Const(ctor, _) = **ctor else { return Ok(None) };
            let k::Kind::Ctor { rec, minor, fields } = &env.decl(ctor)?.kind else { return Ok(None) };
            if rec != id { return Ok(None) }
            let mut with: Vec<k::Expr> = values[params..].to_vec();
            for (j, field) in fields.iter().enumerate() {
                let k::FieldDecl::Rec { member, tele, indices } = field else { continue };
                if !tele.is_empty() || !indices.is_empty() { return Ok(None) }
                with.push(k::Node::Const(first + u32::from(*member), ls.clone()).expr()
                    .apps(args[..prefix].iter().cloned()).app(values[params + j].clone()));
            }
            with.extend_from_slice(&args[prefix + 1..]);
            Ok(Some(applied(&mut fuel, args[*minor].clone(), &with)?))
        }
        _ => Ok(None),
    }
}

/// What a field of a known instance is, such as `toNat` of `Natural<u64>`. The
/// instance is only opened by its names, so that this takes a few steps.
pub(super) fn known_field(env: &k::Env, t: &k::Expr) -> k::Result<Option<k::Expr>> {
    let (head, args) = t.spine();
    let k::Node::Const(id, _) = &**head else { return Ok(None) };
    let k::Kind::StructProj { ctor, params, field } = env.decl(*id)?.kind else { return Ok(None) };
    let Some(mut value) = args.get(params).cloned() else { return Ok(None) };
    for _ in 0..=NAMES {
        let (made, parts) = value.spine();
        let k::Node::Const(made, _) = **made else { return Ok(None) };
        if made == ctor {
            let Some(x) = parts.get(params + field) else { return Ok(None) };
            return Ok(Some(applied(&mut k::Fuel::new(GAS), x.clone(), &args[params + 1..])?))
        }
        value = match unfolded(env, &value)? { Some(x) => x, None => return Ok(None) };
    }
    Ok(None)
}

/// `f` with arguments, each put in its place if `f` is a function that says where.
fn applied(fuel: &mut k::Fuel, mut f: k::Expr, args: &[k::Expr]) -> k::Result<k::Expr> {
    for (i, x) in args.iter().enumerate() {
        let k::Node::Lam(_, b) = &*f else { return Ok(f.apps(args[i..].iter().cloned())) };
        f = fuel.sub(b, x)?;
    }
    Ok(f)
}

/// Unknown `i` is `Const(FIRST - i)` until their number is known.
const FIRST: u32 = u32::MAX;

impl<'a> Atoms<'a> {
    pub fn new(env: &'a k::Env, laws: &'a heather_k1_omega::NatArithLemmas, universes: u16, ctx: &'a [k::Expr]) -> Self {
        Self { env, laws, universes, ctx, fuel: k::Fuel::new(GAS), found: vec![] }
    }

    pub fn relation(&mut self, t: &k::Expr) -> k::Result<k::Expr> {
        use k::Node::*;
        Ok(match &**t {
            Pi(p, never) => Pi(self.relation(p)?, never.clone()).expr(),
            Id(ty, a, b) => Id(ty.clone(), self.number(a)?, self.number(b)?).expr(),
            Empty(_) => t.clone(),
            App(f, b) if let App(f, a) = &**f && matches!(**f, Const(i, _) if i == self.laws.lt || i == self.laws.le) =>
                f.apps([self.number(a)?, self.number(b)?]),
            _ => return Err(k::Error::Mismatch),
        })
    }

    fn number(&mut self, t: &k::Expr) -> k::Result<k::Expr> {
        self.fuel.enter()?;
        let known = match self.linear(t)? {
            Some(x) => x,
            None if let Some(x) = self.by_name(t)? => x,
            None => {
                let reduced = self.env.whnf_in(self.universes, self.ctx, t, GAS)?;
                let reduced = predecessors(&reduced, self.env, &mut self.fuel)?;
                match if reduced == *t { None } else { self.linear(&reduced)? } {
                    Some(x) => x,
                    None => {
                        let i = self.found.iter().position(|(r, _)| *r == reduced).or_else(|| self.convertible(&reduced)).unwrap_or_else(|| {
                            self.found.push((reduced, t.clone()));
                            self.found.len() - 1
                        });
                        k::Node::Const(FIRST - i as u32, vec![]).expr()
                    }
                }
            }
        };
        self.fuel.leave();
        Ok(known)
    }

    /// The sum or product that a definition stands for. Reducing it further
    /// would take `1000 * n` apart a thousand times.
    fn by_name(&mut self, t: &k::Expr) -> k::Result<Option<k::Expr>> {
        let mut t = t.clone();
        for _ in 0..NAMES {
            let Some(next) = unfolded(self.env, &t)? else { return Ok(None) };
            t = next;
            if matches!(**t.spine().0, k::Node::Const(i, _) if i == self.laws.add || i == self.laws.mul) { return self.linear(&t) }
        }
        Ok(None)
    }

    /// A known term with equal arguments. Give up on a hard comparison.
    fn convertible(&self, t: &k::Expr) -> Option<usize> {
        let head = t.spine().0.clone();
        let close = |t: &k::Expr| self.ctx.iter().rev().fold(t.clone(), |b, a| k::Node::Lam(a.clone(), b).expr());
        self.found.iter().position(|(r, _)| *r.spine().0 == head
            && self.env.def_eq(self.universes, &close(r), &close(t), 100_000) == Ok(true))
    }

    fn linear(&mut self, t: &k::Expr) -> k::Result<Option<k::Expr>> {
        use k::Node::*;
        let constant = |x: &k::Expr| {
            let mut x = x;
            while let Succ(y) = &**x { x = y }
            matches!(**x, Zero | NatLit(_))
        };
        Ok(Some(match &**t {
            Zero | NatLit(_) => t.clone(),
            Succ(x) => Succ(self.number(x)?).expr(),
            App(f, b) if let App(f, a) = &**f && matches!(**f, Const(i, _) if i == self.laws.add
                || i == self.laws.mul && (constant(a) || constant(b))) => f.apps([self.number(a)?, self.number(b)?]),
            App(f, a) if let ElimNat(_, _, _, b) = &**f && heather_k1_omega::nat_sub(a.clone(), b.clone()) == *t =>
                heather_k1_omega::nat_sub(self.number(a)?, self.number(b)?),
            // An addition that reduction unfolded, and that is stuck on `n`.
            ElimNat(_, base, step, n) if matches!(&**step, Lam(_, x) if matches!(&**x, Lam(_, x)
                if matches!(&**x, Succ(x) if matches!(**x, Var(0))))) =>
                Const(self.laws.add, vec![]).expr().apps([self.number(n)?, self.number(base)?]),
            _ => return Ok(None),
        }))
    }

    /// The unknowns, the telescope of them and the hypotheses, and the goal.
    pub fn telescope(self, hyps: Vec<k::Expr>, goal: k::Expr) -> k::Result<(Vec<k::Expr>, Vec<k::Expr>, k::Expr)> {
        fn bind(t: &k::Expr, n: usize, depth: usize) -> k::Result<k::Expr> {
            if let k::Node::Const(id, _) = **t && let i = (FIRST - id) as usize && i < n {
                return Ok(k::Node::Var((depth + n - 1 - i) as u32).expr());
            }
            Ok(t.map(&mut (), |_, x, d| bind(x, n, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
        }
        let n = self.found.len();
        let mut telescope = vec![k::Node::Nat.expr(); n];
        for (i, h) in hyps.iter().enumerate() { telescope.push(bind(h, n, i)?); }
        let goal = bind(&goal, n, hyps.len())?;
        Ok((self.found.into_iter().map(|(_, t)| t).collect(), telescope, goal))
    }
}

// Translate the predecessor and truncated subtraction by what they compute.
// A declaration's name supplies no evidence of that.
pub(super) fn predecessors(t: &k::Expr, env: &k::Env, fuel: &mut k::Fuel) -> k::Result<k::Expr> {
    use k::Node::*;
    let is_pred = |f: &k::Expr| {
        let Const(id, ls) = &**f else { return false };
        let Ok(entry) = env.decl(*id) else { return false };
        if !ls.is_empty() || !matches!(&entry.kind, k::Kind::Def(body)
            if matches!(&**body, Lam(_, b) if matches!(**b, ElimNat(..)))) { return false }
        let sub = heather_k1_omega::nat_sub(Var(0).expr(), NatLit(1).expr());
        env.def_eq(0, f, &Lam(Nat.expr(), sub).expr(), 10_000).unwrap_or(false)
    };
    let is_sub = |f: &k::Expr| {
        let Const(id, ls) = &**f else { return false };
        let Ok(entry) = env.decl(*id) else { return false };
        if !ls.is_empty() || !matches!(&entry.kind, k::Kind::Def(body)
            if matches!(&**body, Lam(_, b) if matches!(&**b, Lam(_, b)
                if matches!(&**b, App(f, _) if matches!(**f, ElimNat(..)))))) { return false }
        let sub = heather_k1_omega::nat_sub(Var(1).expr(), Var(0).expr());
        env.def_eq(0, f, &Lam(Nat.expr(), Lam(Nat.expr(), sub).expr()).expr(), 10_000).unwrap_or(false)
    };
    fuel.tick()?;
    fuel.enter()?;
    let t = match &**t {
        App(f, y) if let App(f, x) = &**f && is_sub(f) =>
            heather_k1_omega::nat_sub(predecessors(x, env, fuel)?, predecessors(y, env, fuel)?),
        App(f, x) if is_pred(f) =>
            heather_k1_omega::nat_sub(predecessors(x, env, fuel)?, NatLit(1).expr()),
        // `x - 1`, as the elaborator writes it.
        ElimNat(_, base, step, x) if matches!(**base, Zero | NatLit(0))
            && matches!(&**step, Lam(_, b) if matches!(&**b, Lam(_, b) if matches!(**b, Var(1)))) =>
            heather_k1_omega::nat_sub(predecessors(x, env, fuel)?, NatLit(1).expr()),
        App(..) | Id(..) | Succ(_) | Pi(..) =>
            t.map(fuel, |f, x, _| predecessors(x, env, f), |_, l| Ok(l.clone()))?.expr(),
        _ => t.clone(),
    };
    fuel.leave();
    Ok(t)
}
