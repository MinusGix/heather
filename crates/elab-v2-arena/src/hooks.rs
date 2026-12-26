//! External producers only see solved K1 terms. No module or arena access.
use super::*;
use k::Expr;
use std::sync::Arc;

/// Context domains run outermost first, each relative to the previous
/// domains. Goal, arguments and result use de Bruijn indices in that context.
/// Returned proofs must be axiom-free. Native callbacks are
/// untrusted for proof validity but still run in process. Use TacRunner to
/// execute fuel-bounded Heather programs.
pub trait TacticProducer {
    fn name(&self) -> &str;
    fn produce(&self, _: &Expr, _: &[Expr], _: &[Expr]) -> std::result::Result<Expr, String> {
        Err("producer has no implementation".into())
    }
    fn run(&self, host: &mut tac_host::TacHost<'_>, args: &[Expr]) -> std::result::Result<Expr, String> {
        self.produce(host.goal(), host.domains(), args)
    }
}

pub(super) type Producers = HashMap<String, Arc<dyn TacticProducer + Send + Sync>>;
pub(super) const SYNC: &str = "producer needs a synchronized kernel context";

impl Module {
    /// Replace a previous registration under the same name.
    pub fn register_producer(&mut self, producer: impl TacticProducer + Send + Sync + 'static) {
        self.producers.insert(producer.name().into(), Arc::new(producer));
    }
}

impl Elab<'_, '_> {
    pub(super) fn produce(&mut self, producer: &dyn TacticProducer, args: &[s::Node<s::Arg>],
        goal: E, d: usize) -> Result<E>
    {
        if !self.module.tactics.as_ref().is_some_and(|s| s.dispatching) {
            return Err(SYNC.into());
        }
        self.resolve()?;
        let mut inputs = Vec::with_capacity(args.len());
        for arg in args {
            ensure(arg.kind.name.is_none(), "expected positional argument")?;
            inputs.push(self.rule(arg.kind.value, d)?.0);
        }
        let mut host = tac_host::TacHost {
            inputs: &inputs, goal: self.kernel_term(goal)?, domains: self.domains()?, module: self.module,
            levels: self.a.levels.tactic_params(), trail: vec![], checked: None, remaining: Some(64),
        };
        let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(||
            producer.run(&mut host, &inputs)))
            .map_err(|_| tactics::err("tactic producer panicked"))?.map_err(tactics::err)?;
        self.module.check_assumptions(&proof)?;
        let term = self.a.proof(self.module, &proof, &mut Default::default(), d)?;
        if host.checked.as_ref() != Some(&proof) {
            host.check(proof).map_err(|e| Error::kernel(e, "K1 rejected declaration"))?;
        }
        ensure(host.remaining.is_some(), "producer exhausted host fuel")?;
        // Keep the exact obligation in the declaration even inside a larger
        // proof. K1 checks this application before committing its checkpoint.
        let var = self.a.put(Var(0))?;
        let identity = self.a.put(Lam(goal, var))?;
        self.a.put(App(identity, term))
    }
}

use heather_k1_tactics::live::{CompiledTacticLib, Host, TacRunner};

impl Module {
    fn check_assumptions(&self, proof: &Expr) -> Result<()> {
        let batch = &self.derivations.pending;
        let state = self.tactics.as_ref().unwrap();
        let mut deps = state.assumptions.borrow_mut();
        let new = &batch[deps.blocks()..];
        if !deps.has_assumptions() && !new.iter().any(|(_, d)|
            matches!(d, Checked::Term(t) if matches!(t.decl, Decl::Axiom(_)))) {
            deps.clean_prefix(batch.len(), self.count)?;
            return Ok(())
        }
        for (slot, d) in new {
            deps.leave(*slot)?;
            deps.extend(&state.env, vec![self.reference_input(d, self.arity(*slot))?])?;
        }
        ensure(!deps.uses(proof), "producer proof must be axiom-free")
    }
}
use tac_host::{Mark, TacHost};

impl TacticProducer for TacRunner {
    fn name(&self) -> &str { self.name }
    fn run(&self, host: &mut TacHost<'_>, _: &[Expr]) -> std::result::Result<Expr, String> {
        let snap = host.snapshot(64, 4096).map_err(|e| format!("{e:?}"))?;
        let goal = &snap.view(snap.goal).ok_or("missing goal")?.term;
        let args = snap.args.iter().map(|&id| snap.view(id).map(|v| v.term.clone()))
            .collect::<Option<Vec<_>>>().ok_or("argument cut from snapshot")?;
        self.run(&mut Live(host, None), goal, &args)
    }
}

// Module-local checked replica. Never lend producers the publication arena.
struct Live<'a, 'b>(&'a mut TacHost<'b>, Option<u32>);
impl Host for Live<'_, '_> {
    type Mark = Mark;
    fn global(&self, name: &str) -> Option<u32> {
        if name == "$entry" { self.1 } else { self.0.global(name) }
    }
    fn context(&self) -> (&k::Draft, u16, &[Expr]) {
        (&self.0.module.tactics.as_ref().unwrap().env, self.0.levels, self.0.domains())
    }
    fn reduce(&mut self, term: &Expr, fuel: u64) -> k::Result<Expr> {
        self.0.request()?;
        let m = self.0.module;
        let state = m.tactics.as_ref().unwrap();
        // Provisional arithmetic can roll back and reuse global IDs.
        let mut temporary = None;
        let mut cached = state.live.borrow_mut();
        let slot = if state.pending.is_empty() { &mut *cached } else { &mut temporary };
        let lib = slot.get_or_insert_with(|| CompiledTacticLib::new(k1_arena::Arena::new(true)));
        let db = lib.sync(m.count, |db, id| m.mirror(db, id))?;
        for d in &state.pending { omega::replay(db, d, CERTIFICATE_GAS)?; }
        let cp = db.checkpoint();
        let result = (|| {
            let ctx = self.0.domains().iter().map(|d| db.import(d)).collect::<k::Result<Vec<_>>>()?;
            let e = db.import(term)?;
            db.whnf_in(self.0.levels, &ctx, e, fuel.min(GAS))
        })();
        db.rewind(cp)?;
        result
    }
    fn mark(&self) -> Mark { self.0.mark() }
    fn restore(&mut self, m: Mark) { self.0.restore(m) }
    fn assign(&mut self, i: u32, e: Expr) -> bool { self.0.assign(i, e) }
    fn get(&self, i: u32) -> Option<&Expr> { self.0.get(i) }
    fn quote(&mut self, e: Expr) -> k::Result<Expr> {
        // Checked WHNF infers the entire application before beta reduction.
        // Discard the result so even large proof values need no export.
        let check = k::Node::Lam(self.0.goal.clone(), k::Node::Zero.expr()).expr().app(e.clone());
        self.reduce(&check, GAS)?;
        self.0.checked = Some(e.clone());
        Ok(e)
    }
}

pub(super) struct Imported(pub registry::TacticEntry, pub u32);

impl TacticProducer for Imported {
    fn name(&self) -> &str { "$entry" }

    fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> std::result::Result<Expr, String> {
        use heather_k1_tactics::live::Procedure;
        use registry::TacticEntry::*;
        let procedure = match self.0 {
            BoolTaut => Procedure::BoolTaut,
            Program => Procedure::Program("$entry"),
            Lemma => Procedure::Apply("$entry"),
        };
        let goal = host.goal.clone();
        let mut locals = vec![];
        if self.0 == BoolTaut && args.is_empty() && let Some(id) = host.global("Bool") {
            for (i, t) in host.domains.iter().rev().enumerate() {
                if matches!(&**t, k::Node::Const(n, _) if *n == id) {
                    locals.push(k::Node::Var(i as u32).expr());
                }
            }
        }
        let runner = TacRunner { name: "$entry", procedure, steps: 8192, fuel: GAS };
        runner.run(&mut Live(host, Some(self.1)), &goal, if args.is_empty() { &locals } else { args })
    }
}
