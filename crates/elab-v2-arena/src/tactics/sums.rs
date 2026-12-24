//! `abel` for a type with an `AddCommMonoid` instance, such as multisets: both
//! sides are the same sum, in another order. The equation can be about `=` or
//! about the `≈` of the type.
use super::*;
use crate::solve::Node as S;
use heather_k1_tactics::{AlgebraLemmas, RelationLemmas};

/// The theorem says what `x + 0` is, and which classes its type needs.
const LAW: (&str, &str) = ("std::algebra::ring::classes", "AddCommMonoid::add_zero");

/// An instance with its class.
type Typed = (Local, Local);

impl crate::Module {
    /// What `abel` takes from the library, for a driver that loads on demand.
    pub fn sum_names() -> impl Iterator<Item = String> { std::iter::once(format!("{}::{}", LAW.0, LAW.1)) }
}

impl Elab<'_, '_> {
    /// The type of the two sides of an equation, with its `Setoid`, its
    /// `AddCommMonoid` and the law above, if the equation is along its `≈`.
    pub(super) fn sums_of(&mut self, goal: Local) -> Result<Option<(Local, [Typed; 2], Local)>> {
        if self.module.library(LAW.0, LAW.1).is_none() { return Ok(None) }
        // `Nat` has its own `abel`, which needs no class.
        if matches!(self.a.get(goal), S::Id(ty, ..) if matches!(self.a.get(ty), S::Nat)) { return Ok(None) }
        let Some((relation, ..)) = self.sides(goal)? else { return Ok(None) };
        let Some(carrier) = self.related_type(relation)? else { return Ok(None) };
        let mark = self.a.mark();
        let (mut law, mut ty) = self.law_at(LAW, carrier)?;
        let mut found = vec![];
        for _ in 0..2 {
            let S::Pi(class, rest) = self.a.get(ty) else { return Err(err("sum laws arity")) };
            let instance = match self.algebra_instance(class) {
                Ok(instance) => instance,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => { self.a.rollback(mark); return Ok(None) }
            };
            found.push((instance, self.a.zonk(class)?));
            law = self.a.put(S::App(law, instance))?;
            let rest = self.a.sub(rest, instance)?;
            ty = self.a.whnf(self.module, rest, 0)?;
        }
        let [setoid, monoid] = found[..] else { unreachable!() };
        let own = self.class_field(setoid, "same")?.0;
        if self.same(own, relation)? { return Ok(Some((carrier, [setoid, monoid], law))) }
        self.a.rollback(mark);
        Ok(None)
    }

    pub(super) fn sum_proof(&mut self, expected: Local) -> Result<Option<E>> {
        let expected = self.a.beta(expected)?;
        if self.a.unsolved(expected)? > 0 { return Err(err("tactic needs a fully resolved goal and rules")) }
        let Some((carrier, [setoid, monoid], add_zero)) = self.sums_of(expected)? else { return Ok(None) };
        let goal = self.kernel_term(expected)?;
        let (ty, add_zero) = (self.kernel_term(carrier)?, self.kernel_term(add_zero)?);
        // `x + y` on multisets is `Multiset::add(x, y)`, the function that the instance
        // names. With that name in the proof a kernel compares, and doesn't compute.
        let mut named = |name| -> Result<E> {
            let x = self.class_field(monoid, name)?.0;
            let x = self.opened(x, 0)?;
            self.kernel_term(x)
        };
        let (add, zero) = (named("add")?, named("zero")?);
        let mut field = |class, name| -> Result<E> {
            let x = self.class_field(class, name)?.0;
            self.kernel_term(x)
        };
        let laws = AlgebraLemmas {
            add, zero,
            add_assoc: field(monoid, "add_assoc")?, add_comm: field(monoid, "add_comm")?,
            add_zero, group: None, product: None,
        };
        // An equation with `=` needs no laws to change a part of a sum.
        let along = match &*goal {
            App(f, _) if let App(relation, _) = &**f => Some(RelationLemmas {
                ty, relation: relation.clone(),
                refl: field(setoid, "refl")?, sym: field(setoid, "symm")?, trans: field(setoid, "trans")?,
                add: field(monoid, "add_congr")?, neg: None, mul: None,
            }),
            _ => None,
        };
        let ctx = self.domains()?;
        let simp = Simp::in_context(&self.state().env, self.a.levels.tactic_params(), &ctx);
        let proof = simp.with_names(&goal, |s, g| match &along { Some(r) => s.abel_along(g, &laws, r), None => s.abel(g, &laws) });
        match proof {
            Ok(proof) => Ok(Some(proof)),
            Err(k::Error::Mismatch) => Err(err("abel failed: the two sides don't add up the same things")),
            Err(e) => Err(e.into()),
        }
    }
}
