//! External producers only see solved K1 terms. No module or arena access.
use super::*;
use k::Expr;
use std::sync::Arc;

/// Context domains run outermost first, each relative to the previous
/// domains. Goal, arguments and result use de Bruijn indices in that context.
/// Registered calls require an axiom-free prefix. Native callbacks are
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
            levels: self.a.levels.tactic_params(), trail: vec![], remaining: Some(64),
        };
        // The conversion prefix erases opaque bodies. Inspect the original
        // publications to exclude assumptions, including indirect dependencies.
        ensure(!self.module.derivations.pending.iter().any(|d|
            matches!(d, Checked::Term(t) if matches!(t.decl, Decl::Axiom(_)))),
            "producer requires an axiom-free prefix")?;
        let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(||
            producer.run(&mut host, &inputs)))
            .map_err(|_| tactics::err("tactic producer panicked"))?.map_err(tactics::err)?;
        let term = self.a.proof(self.module, &proof, &mut Default::default(), d)?;
        host.check(proof).map_err(|e| Error::kernel(e, "K1 rejected declaration"))?;
        ensure(host.remaining.is_some(), "producer exhausted host fuel")?;
        // Keep the exact obligation in the declaration even inside a larger
        // proof. K1 checks this application before committing its checkpoint.
        let var = self.a.put(Var(0))?;
        let identity = self.a.put(Lam(goal, var))?;
        self.a.put(App(identity, term))
    }
}

use heather_k1_tactics::live::{Host, TacRunner};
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

// Lazy disposable evaluator. Never lend producers the publication arena.
struct Live<'a, 'b>(&'a mut TacHost<'b>, Option<k1_arena::Arena>);
impl Host for Live<'_, '_> {
    type Mark = Mark;
    fn global(&self, name: &str) -> Option<u32> { self.0.global(name) }
    fn context(&self) -> (&k::Env, u16, &[Expr]) {
        (&self.0.module.tactics.as_ref().unwrap().env, self.0.levels, self.0.domains())
    }
    fn reduce(&mut self, term: &Expr, fuel: u64) -> k::Result<Expr> {
        self.0.request()?;
        if self.1.is_none() {
            let mut db = k1_arena::Arena::new(true);
            let m = self.0.module;
            let mut id = 0;
            while id < m.count as u32 {
                id = omega::replay(&mut db, &m.entry(id)?)?;
            }
            for d in &m.tactics.as_ref().unwrap().pending { omega::replay(&mut db, d)?; }
            self.1 = Some(db);
        }
        let db = self.1.as_mut().unwrap();
        let ctx = self.0.domains().iter().map(|d| db.import(d)).collect::<k::Result<Vec<_>>>()?;
        let e = db.import(term)?;
        db.whnf_in(self.0.levels, &ctx, e, fuel.min(GAS))
    }
    fn mark(&self) -> Mark { self.0.mark() }
    fn restore(&mut self, m: Mark) { self.0.restore(m) }
    fn assign(&mut self, i: u32, e: Expr) -> bool { self.0.assign(i, e) }
    fn get(&self, i: u32) -> Option<&Expr> { self.0.get(i) }
    fn quote(&mut self, e: Expr) -> k::Result<Expr> { self.0.quote(e) }
}
