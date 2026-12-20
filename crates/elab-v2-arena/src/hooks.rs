//! External producers only see solved K1 terms. No module or arena access.
use super::*;
use k::Expr;
use std::sync::Arc;

/// Context domains run outermost first, each relative to the previous
/// domains. Goal, arguments and result use de Bruijn indices in that context.
pub trait TacticProducer {
    fn name(&self) -> &str;
    fn produce(&self, goal: &Expr, ctx: &[Expr], args: &[Expr])
        -> std::result::Result<Expr, String>;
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
        let proof = producer.produce(&self.kernel_term(goal)?, &self.domains()?, &inputs)
            .map_err(tactics::err)?;
        let term = self.a.proof(self.module, &proof, &mut Default::default(), d)?;
        // Keep the exact obligation in the declaration even inside a larger
        // proof. K1 checks this application before committing its checkpoint.
        let var = self.a.put(Var(0))?;
        let identity = self.a.put(Lam(goal, var))?;
        self.a.put(App(identity, term))
    }
}
