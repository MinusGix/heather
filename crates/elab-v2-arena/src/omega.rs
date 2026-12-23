//! Lazy reference prefix and transactional arithmetic installation.
use super::*;
use heather_k1_omega::NatArithLemmas;
use heather_k1_tactics::NatOrder;

pub(super) const MISSING_ARITHMETIC: &str = "this Nat operation needs the arithmetic library. Add `import std::num;`";

#[derive(Default)]
pub(super) struct State {
    pub env: k::Env,
    pub omega: Option<NatArithLemmas>,
    pub decreases: Option<decreases::Support>,
    pub order: Option<Order>,
    pub pending: Vec<k::Decl>,
    use_order: bool,
    pub dispatching: bool,
    pub assumptions: std::cell::RefCell<heather_k1_tactics::live::Assumptions>,
    pub live: std::cell::RefCell<Option<heather_k1_tactics::live::CompiledTacticLib<k1_arena::Arena>>>,
}
pub(super) struct Order {
    start: u32,
    pub laws: NatOrder,
    pub ops: [u32; 4],
    pub ring: std::sync::OnceLock<Vec<k::Expr>>,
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

impl Module {
    /// Import replay must preserve tactic dispatch, including inline calls
    /// which can select a different arithmetic signature for the whole root.
    pub fn uses_tactics(ast: &s::Ast<'_>, span: Span) -> bool {
        requested(ast, span, false).0
    }

    /// Order tactics temporarily override an installed omega signature.
    pub fn uses_order(ast: &s::Ast<'_>, span: Span) -> bool {
        requested(ast, span, false).2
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
            state.order = Some(Order { start, laws, ring: Default::default(), ops: [add?,mul?,le?,lt?] });
        }
        Ok(())
    }

    /// Reconstruct one deterministic generated installation at the compact
    /// offset. The segment loader checks this batch against the pinned rows.
    pub fn import_support(&mut self, name: &str) -> std::result::Result<Vec<Checked>, Error> {
        self.load_support(name).map_err(|e| *e)
    }

    fn load_support(&mut self, name: &str) -> Result<Vec<Checked>> {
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
        for d in state.pending.drain(..) {
            if let k::Decl::IndBlock(b) = d {
                let block = decreases::import_ind_block(self.db.get_mut(), &b)?;
                self.count = self.db.get_mut().add_ind(&block, GAS)?.end as usize;
                batch.push(Checked::Block(block));
            } else {
                let decl = term(self.db.get_mut(), &d)?;
                let id = self.db.get_mut().add(0, decl, GAS)?;
                self.count = id as usize + 1;
                if let Decl::Def(_, body) = decl {
                    self.definitions.resize(id as usize, None);
                    self.definitions.push(Some(body));
                }
                batch.push(Checked::Term(CheckedTerm { decl, univ_params: 0 }));
            }
        }
        self.derivations.pending.extend(batch.iter().cloned());
        self.tactics = Some(state);
        Ok(batch)
    }

    pub(super) fn sync_tactics_env(&self, state: &mut State) -> Result<()> {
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
            } else {
                let entry = self.entry(id)?;
                match state.env.add(&entry, GAS) {
                    // The fast kernel has checked this definition and checks
                    // the finished proof. Tactics can work without its body.
                    Err(k::Error::Fuel) => {
                        let (k::Decl::Def { univ_params, ty, .. } | k::Decl::Axiom { univ_params, ty }) = entry else { return Err(k::Error::Fuel.into()) };
                        if state.env.add(&k::Decl::Axiom { univ_params, ty }, GAS) == Err(k::Error::Fuel) {
                            // Even the claim takes this kernel too long. Leave
                            // the name out of reach of tactics.
                            state.env.add(&k::Decl::Axiom { univ_params, ty: k::Node::Nat.expr() }, GAS)?;
                        }
                    }
                    added => { added?; }
                }
            }
        }
        Ok(())
    }

    #[cold]
    pub(super) fn retry_tactics(&mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>) -> Result<()> {
        // A decreases declaration already synchronized and staged its own
        // arithmetic. Never start a second transaction on its failure.
        if matches!(ast[root].kind.item, Item::Namespace(..))
            || decreases::measure_for(ast,root).is_some() { return Err(original) }
        // The proof was found and was too long. Finding it again won't help.
        if original.resource && original.message == LONG_CERTIFICATE { return Err(original) }
        let cold = self.operations().is_none() && original.message == MISSING_ARITHMETIC;
        let (by, omega, order) = requested(ast, ast[root].span, cold);
        let span = ast[root].span;
        let loops = ast.syntax.iter().any(|item| matches!(*item, s::Surface::LoopMeasure(id,_)
            if ast[id].span.start >= span.start && ast[id].span.end <= span.end));
        // Install arithmetic so an unfinished proof can still show its goal.
        let hole = cold && ast.exprs.iter().any(|n| matches!(n.kind, X::Hole(Some(_)))
            && n.span.start >= span.start && n.span.end <= span.end);
        let (by,omega) = (by || loops || hole,omega || loops || hole);
        if !by && original.message != hooks::SYNC { return Err(original) }
        let mut state = self.tactics.take().unwrap_or_default();
        let new_omega = omega && state.omega.is_none();
        let new_acc = loops && state.decreases.is_none();
        let new_order = order && state.order.is_none();
        state.use_order = order;
        state.dispatching = true;
        let prepared = (|| -> Result<()> {
            self.sync_tactics_env(&mut state)?;
            Self::stage(&mut state, new_omega, new_acc, new_order)?;
            Ok(())
        })();
        self.tactics = Some(state);
        // Failing to prepare says nothing about the declaration.
        let result = match prepared {
            Ok(()) => self.item(ast, root, accept, scratch),
            Err(_) => Err(original),
        };
        let state = self.tactics.as_mut().unwrap();
        state.use_order = false;
        state.dispatching = false;
        if result.is_err() && (new_omega || new_order || new_acc) {
            state.env = k::Env::default();
            state.pending.clear();
            if new_omega { state.omega = None }
            if new_order { state.order = None }
            if new_acc { state.decreases = None }
        }
        result
    }

    #[cold]
    pub(super) fn publish(&mut self, params: u16, decl: &Checked, fuel: u64,
        accept: &mut dyn FnMut(Checked)) -> k::Result<std::ops::Range<u32>> {
        // A published arena prefix cannot be rewound. Preflight the entire
        // batch in a disposable arena before touching the checked prefix.
        let mut db = k1_arena::Arena::new(self.intern);
        let mut id = 0;
        while id < self.count as u32 {
            id = replay(&mut db, &self.entry(id)?)?;
        }
        let mut inputs = vec![];
        for d in &self.tactics.as_ref().unwrap().pending {
            replay(&mut db, d)?;
            inputs.push(if let k::Decl::IndBlock(b) = d {
                Checked::Block(decreases::import_ind_block(self.db.get_mut(),b).map_err(|_| k::Error::InvalidBlock)?)
            } else {
                Checked::Term(CheckedTerm { decl: term(self.db.get_mut(),d)?, univ_params: 0 })
            });
        }
        replay(&mut db, &self.reference_input(decl,params)?)?;
        for input in &inputs {
            let d = match input {
                Checked::Block(b) => { self.db.get_mut().add_ind(b,GAS)?; continue }
                Checked::Term(t) => t.decl,
                _ => unreachable!(),
            };
            let id = self.db.get_mut().add(0, d, GAS)?;
            if let Decl::Def(_, body) = d {
                self.definitions.resize(id as usize, None);
                self.definitions.push(Some(body));
            }
        }
        let range = match decl {
            Checked::Term(d) => {
                let id = self.db.get_mut().add(params, d.decl, fuel)?;
                id..id+1
            }
            Checked::Block(b) => self.db.get_mut().add_ind(b,GAS)?,
            Checked::Coind(b) => self.db.get_mut().add_coind(b,GAS)?,
        };
        self.tactics.as_mut().unwrap().pending.clear();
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

pub(super) fn replay(db: &mut k1_arena::Arena, d: &k::Decl) -> k::Result<u32> {
    use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};
    fn list(db: &mut k1_arena::Arena, xs: &[k::Expr]) -> k::Result<Vec<k1_arena::ExprId>> {
        xs.iter().map(|x| db.import(x)).collect()
    }
    fn fields(db: &mut k1_arena::Arena, fs: &[k::FieldDecl]) -> k::Result<Vec<FieldDecl>> {
        fs.iter().map(|f| Ok(match f {
            k::FieldDecl::Plain(t) => FieldDecl::Plain(db.import(t)?),
            k::FieldDecl::Rec { member,tele,indices } => FieldDecl::Rec {
                member: *member, tele: list(db,tele)?, indices: list(db,indices)?,
            },
        })).collect()
    }
    Ok(match d {
        k::Decl::Axiom { univ_params,.. } | k::Decl::Def { univ_params,.. } => {
            let t = term(db,d)?;
            // Declarations before this one can have certificates.
            db.add(*univ_params,t,CERTIFICATE_GAS)? + 1
        }
        k::Decl::CoInd(b) => {
            let block = CoIndDecl { univ_params: b.univ_params, params: list(db,&b.params)?,
                indices: list(db,&b.indices)?, sort: b.sort.clone(), fields: fields(db,&b.fields)? };
            db.add_coind(&block,GAS)?.end
        }
        k::Decl::IndBlock(b) => {
            let mut block = IndBlock { eta: b.eta, univ_params: b.univ_params, params: list(db,&b.params)?, members: vec![] };
            for m in &b.members {
                let mut ctors = vec![];
                for c in &m.ctors {
                    ctors.push(CtorDecl { fields: fields(db,&c.fields)?, result_indices: list(db,&c.result_indices)? });
                }
                block.members.push(IndDecl { indices: list(db,&m.indices)?, sort: m.sort.clone(), ctors });
            }
            db.add_ind(&block,GAS)?.end
        }
    })
}

impl Elab<'_, '_> {
    pub(super) fn nat_operation(&mut self, i: usize, a: Index, b: Index, d: usize) -> Result<(E,E)> {
        let ops = self.module.operations().ok_or(MISSING_ARITHMETIC)?;
        let x = self.check(a, E::NAT, d)?;
        let y = self.check(b, E::NAT, d)?;
        let op = self.a.put(Global(ops[i],0))?;
        let f = self.a.put(App(op,x))?;
        let ty = if i < 2 { E::NAT } else { self.a.put(Sort(0))? };
        Ok((self.a.put(App(f,y))?,ty))
    }
}
// Parser nodes are emitted in closing-token order. Inspect only this
// declaration, including nested proofs, before elaborating its signature.
pub(super) fn requested(ast: &s::Ast<'_>, span: Span, cold: bool) -> (bool,bool,bool) {
    let mut by = false;
    let mut rewrite = false;
    let mut requested = (false,false);
    let start = ast.exprs.partition_point(|n| n.span.end <= span.start);
    ast.exprs[start..].iter().take_while(|n| n.span.end <= span.end).for_each(|n| {
        let mut i = match n.kind {
            X::By(i) => i,
            X::Call(f, _) => {
                if let X::Path(p) = &ast[f].kind
                    && p.len() == 1
                    && tactics::is_tactic(ast[p[0].kind])
                {
                    let name = ast[p[0].kind];
                    if !matches!(name, "defer" | "apply") {
                        by = true;
                        match name {
                            "omega" | "cutsat" | "le_unique" | "ground" => requested.0 = true,
                            "rw_then" | "rewrite" => rewrite = true,
                            "calc" | "linarith_chain" | "linarith" | "ring" | "abel" => requested.1 = true,
                            _ => {}
                        }
                    }
                }
                return;
            }
            _ => return,
        };
        if let X::Block(_,Some(b)) = ast[i].kind { i = b }
        if let X::Call(f,_) = ast[i].kind { i = f }
        if let X::Path(p) = &ast[i].kind && p.len()==1 {
            let name = ast[p[0].kind];
            if !matches!(name, "defer" | "apply") {
                by = true;
                match name {
                    "omega" | "cutsat" | "le_unique" | "ground" => requested.0 = true,
                    "rw_then" | "rewrite" => rewrite = true,
                    "calc" | "linarith_chain" | "linarith" | "ring" | "abel" => requested.1 = true,
                    _ => {}
                }
            }
        } else {
            by = true;
        }
    });
    // Rewriting accepts either representation. Only bootstrap arithmetic
    // on a failed first pass when neither producer has supplied it.
    if cold && rewrite && !requested.0 { requested.1 = true }
    if requested.1 && ast.exprs[start..].iter().take_while(|n| n.span.end <= span.end)
        .any(|n| matches!(&n.kind, X::Path(p) if p.last().is_some_and(|n| ast[n.kind] == "iLe"))) {
        requested.0 = true;
    }
    if requested.0 && ast.exprs[start..].iter().take_while(|n| n.span.end <= span.end)
        .any(|n| matches!(&n.kind, X::Path(p) if p.last().is_some_and(|n| ast[n.kind] == "rSame"))) {
        requested.1 = true;
    }
    (by, requested.0, requested.1)
}

// Only translate a computational predecessor. In particular, a declaration
// called pred supplies no evidence that it computes truncated subtraction.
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
    fuel.tick()?;
    fuel.enter()?;
    let t = match &**t {
        App(f, x) if is_pred(f) =>
            heather_k1_omega::nat_sub(predecessors(x, env, fuel)?, NatLit(1).expr()),
        App(..) | Id(..) | Succ(_) | Pi(..) =>
            t.map(fuel, |f, x, _| predecessors(x, env, f), |_, l| Ok(l.clone()))?.expr(),
        _ => t.clone(),
    };
    fuel.leave();
    Ok(t)
}
