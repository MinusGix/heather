//! Keep calls folded in arithmetic proofs. Opening `f(x) = x + x`
//! at every layer can leave the small kernel with a tree of additions to
//! compare, even when the tactic works on a graph.
use super::*;

impl Ground<'_, '_, '_> {
    fn repeated_call(&self, t: Local) -> Option<Local> {
        let N::App(f, arg) = self.el.a.get(t) else { return None };
        let N::Global(id, _) = self.el.a.get(f) else { return None };
        if !self.listed.contains(&id) { return None }
        matches!(self.el.a.get(arg), N::App(g, _) if g == f).then_some(f)
    }

    fn on_numbers(&mut self, f: Local) -> Result<bool> {
        let Some(ty) = self.type_of(f)? else { return Ok(false) };
        Ok(matches!(self.el.a.get(ty), N::Pi(x, y) if x == Local::NAT && y == Local::NAT))
    }

    /// Try the calculation on arbitrary numbers in place of long expressions.
    /// For example (double(u) + 1) % 2 = 1 holds for every u.
    fn on_any_numbers(&mut self, s: &State, args: &[Local]) -> Result<Option<Local>> {
        let (mut claim, mut binders, mut inputs) = (s.goal, vec![], vec![]);
        for &arg in args {
            let x = self.variable(Local::NAT)?;
            let next = self.swapped(claim, arg, x)?;
            if next == claim { continue }
            claim = next;
            binders.push((x, Local::NAT));
            inputs.push(arg);
        }
        if inputs.is_empty() { return Ok(None) }
        let Some(proof) = self.evident(s, claim)? else { return Ok(None) };
        let proof = self.binding(&binders, proof)?;
        self.el.a.apply(proof, &inputs).map(Some)
    }

    /// In a quotient or remainder, first keep one call of each summand.
    /// If that does not suffice, try another layer (two doubles for % 4).
    /// The whole search shares the one allowance from `quick`.
    fn repeated_digits(&mut self, s: &State, n: Local) -> Result<Option<Local>> {
        let mut todo = vec![n];
        let mut seen = self.walks.start();
        let mut args = vec![];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            if let Some((Known::Plus | Known::Times, a, b)) = self.binary_number_call(x) {
                todo.extend([b, a]);
            } else if let Some(f) = self.repeated_call(x) && self.on_numbers(f)? && let N::App(_, arg) = self.el.a.get(x) {
                args.push(arg);
            }
        }
        if args.is_empty() { return Ok(None) }
        loop {
            if let Some(proof) = self.on_any_numbers(s, &args)? { return Ok(Some(proof)) }
            let mut deeper = false;
            for x in &mut args {
                if self.repeated_call(*x).is_some() && let N::App(_, arg) = self.el.a.get(*x) {
                    *x = arg;
                    deeper = true;
                }
            }
            if !deeper { return Ok(None) }
        }
    }

    pub(super) fn repeated_arithmetic(&mut self, s: &State) -> Result<Option<Local>> {
        if let N::Id(_, a, b) = self.el.a.get(s.goal) {
            for x in [a, b] {
                if let Some((Known::Over | Known::Rest, n, _)) = self.binary_number_call(x) {
                    return self.repeated_digits(s, n)
                }
            }
            return Ok(None)
        }
        let Some((k @ (Known::Le | Known::Lt), mut a, mut b)) = self.binary_number_call(s.goal) else { return Ok(None) };
        // For instance, u < u + 2 needs no information about u.
        if self.repeated_call(a).is_some() && self.occurs(b, a)? {
            return self.on_any_numbers(s, &[a])
        }
        let Some(f) = self.repeated_call(b) else { return Ok(None) };
        if !self.on_numbers(f)? { return Ok(None) }
        let nat = Local::NAT;
        let both = self.repeated_call(a) == Some(f);
        let mut args = vec![];
        while let N::App(g, y) = self.el.a.get(b) && g == f {
            self.el.a.tick(0)?;
            if both {
                let N::App(g, x) = self.el.a.get(a) else { break };
                if g != f { break }
                a = x;
            }
            b = y;
            args.push((a, b));
        }
        let base = self.operation(k, &[a, b])?;
        let first = if let Some(f) = s.facts.iter().find(|f| f.prop == base) {
            Some(f.proof)
        } else if s.facts.is_empty() {
            self.linear(s, base, vec![], false)?
        } else { self.arithmetic(s, base)? };
        let Some(mut proof) = first else { return Ok(None) };

        // Prove x ≤ y → f(x) ≤ f(y) once, or x ≤ y → x ≤ f(y)
        // when only the right side grows. Strict order needs its own proof.
        // Only the base uses the context. The step gets just its hypothesis.
        let x = self.variable(nat)?;
        let y = self.variable(nat)?;
        let prop = self.operation(k, &[x, y])?;
        let h = self.variable(prop)?;
        let left = if both { self.el.a.put(N::App(f, x))? } else { x };
        let right = self.el.a.put(N::App(f, y))?;
        let claim = self.operation(k, &[left, right])?;
        let (left, right) = (self.value(left)?, self.value(right)?);
        let goal = self.operation(k, &[left, right])?;
        let Some(step) = self.linear(s, goal, vec![Fact { prop, proof: h }], false)? else { return Ok(None) };
        // Give the step its folded type. Every application now meets the
        // next at exactly the same two calls, with no reduction required.
        let binders = [(x, nat), (y, nat), (h, prop)];
        let step_ty = self.bind_as(&binders, claim, N::Pi)?;
        let step = self.binding(&binders, step)?;
        let rule = self.variable(step_ty)?;
        for (l, r) in args.into_iter().rev() {
            proof = self.el.a.apply(rule, &[l, r, proof])?;
        }
        let many = self.lambda(step_ty, rule, proof)?;
        self.el.a.put(N::App(many, step)).map(Some)
    }
}
