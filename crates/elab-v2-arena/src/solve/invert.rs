use super::*;

// Fresh holes applied to their creation context have the identity
// permutation. Allocate a map only when an argument actually moves.
#[derive(Default)]
pub(crate) struct Inverse {
    pub(crate) len: u32,
    pub(crate) moved: Option<HashMap<u32, u32>>,
}
impl Inverse {
    pub(crate) fn push(&mut self, index: u32) -> bool {
        if index != self.len || self.moved.is_some() {
            let map = self.moved.get_or_insert_with(|| (0..self.len).map(|i| (i, i)).collect());
            if map.insert(index, self.len).is_some() { return false }
        }
        self.len += 1;
        true
    }
    pub(crate) fn lookup(&self, index: u32) -> Option<u32> {
        match &self.moved {
            Some(map) => map.get(&index).copied(),
            None => (index < self.len).then_some(index),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Op<'a> {
    Shift(u32),
    Sub(ExprId),
    /// Lower the variables past so many that don't occur.
    Drop(u32),
    Prefix(&'a [ExprId]),
    /// Several arguments at once, the last one for the innermost variable.
    Apply(&'a [ExprId]),
    Invert(&'a Inverse),
    Abstract(&'a [Option<u32>]),
    /// Out of a context with so many entries into one with so many. Some of the
    /// entries, by position, stand for something else there.
    Move(u32, u32, &'a HashMap<usize, ExprId>),
    Zonk,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    pub(crate) fn occurs_in_abstracted_domain_rolls_back() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let sort = a.put(Sort(0))?;
        let nat = a.put(Nat)?;
        let zero = a.put(Zero)?;
        let ty = a.fresh(&[], sort)?;
        let arrow = a.put(Pi(ty, nat))?;
        let f = a.fresh(&[], arrow)?;
        let g = a.fresh(&[], ty)?;
        let fg = a.put(App(f, g))?;
        let domain = a.put(Id(nat, fg, zero))?;
        a.unify(ty, domain)?;
        let x = a.put(Var(0))?;
        let fx = a.put(App(f, x))?;
        let before = a.nodes.len();
        assert_eq!(a.unify(fx, zero), Err("occurs check".into()));
        assert_eq!(before, a.nodes.len());
        assert_eq!(a.zonk(f)?, f);
        assert_eq!(a.zonk(ty)?, domain);
        assert_eq!(a.zonk(fx)?, fx);
        Ok(())
    }

    // Each step of a long computation applies a function whose body has the
    // result so far. Renumbering that result again each time is quadratic.
    #[test]
    pub(crate) fn arguments_go_past_a_big_term_once() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let zero = a.put(Zero)?;
        let mut big = |v: u32| {
            let f = a.put(Var(v))?;
            (0..90).try_fold(zero, |x, _| a.put(App(f, x)))
        };
        let (high, by_one, by_two) = (big(70)?, big(69)?, big(68)?);
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        for (args, lowered) in [(vec![zero], by_one), (vec![zero, zero], by_two)] {
            let mut spent = vec![];
            for head in [x, y] {
                let body = a.put(App(head, high))?;
                let before = a.levels.steps();
                let out = a.instantiate(body, &args)?;
                spent.push(a.levels.steps() - before);
                assert!(matches!(a.get(out), App(_, x) if x == lowered));
                // A body that hasn't been seen.
                let again = a.put(Succ(body))?;
                let before = a.levels.steps();
                a.instantiate(again, &args)?;
                spent.push(a.levels.steps() - before);
            }
            assert!(spent[0] > 90 && spent[1..].iter().all(|&n| n < 10), "{spent:?}");
        }
        Ok(())
    }

    #[test]
    pub(crate) fn reflexive_flex_spines_with_distinct_ids() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let ty = a.put(Pi(nat, nat))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Zero)?;
        assert_eq!(x, a.put(Zero)?);
        // Only a filled hole gives the same term another ID.
        let y = a.fresh(&[], nat)?;
        a.unify(y, x)?;
        let lhs = a.put(App(f, x))?;
        let rhs = a.put(App(f, y))?;
        assert_ne!(lhs, rhs);
        a.unify(lhs, rhs)?;
        assert_eq!(a.zonk(f)?, f);
        Ok(())
    }

    #[test]
    pub(crate) fn same_head_distinct_spines_wake_on_assignment() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let sort = a.put(Sort(0))?;
        let ty = a.put(Pi(sort, sort))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        let fx = a.put(App(f, x))?;
        let fy = a.put(App(f, y))?;
        a.constrain(fx, fy)?;
        assert_eq!(a.finish(), Err("blocked conversion".into()));
        let identity = a.put(Lam(sort, x))?;
        assert_eq!(a.unify(f, identity), Err("type mismatch".into()));
        let nat = a.put(Nat)?;
        let constant = a.put(Lam(sort, nat))?;
        a.unify(f, constant)?;
        a.finish()
    }

    #[test]
    pub(crate) fn wake_failure_and_backtracking_restore_watches() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let ty = a.put(Pi(n, n))?;
        let f = a.fresh(&[], ty)?;
        let z = a.put(Zero)?;
        let one = a.put(Lit(1))?;
        let fz = a.put(App(f, z))?;
        let wrong = a.put(Lam(n, one))?;
        let right = a.put(Lam(n, z))?;
        a.constrain(fz, z)?;
        assert_eq!(a.finish(), Err("blocked conversion".into()));
        let mark = a.mark();
        a.unify(f, right)?;
        a.finish()?;
        a.rollback(mark);
        assert_eq!(a.unify(f, wrong), Err("type mismatch".into()));
        assert_eq!(a.zonk(f)?, f);
        a.unify(f, right)?;
        a.finish()
    }

    #[test]
    pub(crate) fn permutation_alias_and_saturation() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let unary = a.put(Pi(n, n))?;
        let binary = a.put(Pi(n, unary))?;
        let m = a.fresh(&[], binary)?;
        let alias = a.fresh(&[], binary)?;
        a.unify(alias, m)?;
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        let mx = a.put(App(m, x))?;
        let mxy = a.put(App(mx, y))?;
        a.unify(mxy, x)?;
        let zero = a.put(Zero)?;
        let partial = a.put(App(alias, zero))?;
        let p = a.zonk(partial)?;
        assert!(matches!(a.get(p), Lam(..)));
        let one = a.put(Succ(zero))?;
        let full = a.put(App(partial, one))?;
        assert_eq!(a.zonk(full)?, zero);
        a.finish()
    }

    #[test]
    pub(crate) fn what_is_done_aside_leaves_no_trace() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let (m, zero) = (a.fresh(&[], n)?, a.put(Zero)?);
        let term = a.put(Succ(m))?;
        a.unify(m, zero)?;
        a.decided.insert((m, zero), None);
        a.abandoned.insert((term, zero));
        a.parts.push((3, heather_syntax_v2::SymId(0)));
        a.levels.fuel = 5;
        a.next_ask = 4;
        let state = |a: &Arena| (a.nodes.len(), a.normal.clone(), a.decided.clone(), a.abandoned.clone(), a.parts.clone(), a.levels.fuel, a.next_ask, a.levels.steps());
        let before = state(&a);
        let outer = a.aside();
        // More than the five steps that are left.
        let mut x = a.zonk(term)?;
        for _ in 0..10 { x = a.put(Succ(x))?; a.tick(0)?; }
        assert!(!a.alike(x, term)?);
        a.end_aside(outer);
        assert_eq!(state(&a), before);
        // The hole is still filled.
        let filled = a.zonk(term)?;
        assert_eq!(a.get(filled), Succ(zero));
        Ok(())
    }
    #[test]
    pub(crate) fn rollback_and_id_reuse() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let z = a.put(Zero)?;
        let one = a.put(Succ(z))?;
        let left = a.put(Id(n, m, z))?;
        let right = a.put(Id(n, z, one))?;
        assert!(a.unify(left, right).is_err());
        assert_eq!(a.zonk(m)?, m);
        let mark = a.mark();
        let alias = a.fresh(&[], n)?;
        a.unify(alias, m)?;
        a.unify(m, z)?;
        assert_eq!(a.zonk(alias)?, z);
        a.rollback(mark);
        assert_eq!(a.fresh(&[], n)?, alias);
        a.unify(m, one)?;
        assert_eq!(a.zonk(m)?, one);
        assert!(a.finish().is_err());
        Ok(())
    }

    #[test]
    pub(crate) fn alias_after_first_domain_rolls_back() -> Result<()> {
        let mut module = Module::default();
        let ast = heather_syntax_v2::parse_file("fn Endo -> Sort { Nat -> Nat }");
        module.extend_with(&ast, drop)?;
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let endo = a.put(Global(0, 0))?;
        let ty = a.put(Pi(nat, endo))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(1))?;
        let y = a.put(Var(0))?;
        let fx = a.put(App(f, x))?;
        let fxy = a.put(App(fx, y))?;
        let lhs = a.put(Id(nat, fxy, x))?;
        let rhs = a.put(Id(nat, y, y))?;
        let before = a.nodes.len();
        assert_eq!(a.attempt(&module, lhs, rhs, false), Err("type mismatch".into()));
        assert_eq!(a.nodes.len(), before);
        assert_eq!(a.zonk(f)?, f);
        a.attempt(&module, fxy, x, false)?;
        let result = a.whnf(&module, fxy, 0)?;
        assert_eq!(a.get(result), Var(1));
        Ok(())
    }

    #[test]
    pub(crate) fn pattern_spine_charges_each_argument() -> Result<()> {
        let module = Module::default();
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let v = a.put(Var(4095))?;
        let mut spine = a.put(App(m, v))?;
        for i in 0..4096 {
            let x = a.put(Var(i))?;
            spine = a.put(App(spine, x))?;
        }
        // The duplicate is the last argument visited, next to the head.
        a.levels.fuel = 4096;
        assert_eq!(a.assign(&module, spine, v), Err("fuel".into()));
        a.levels.fuel = 4097;
        assert!(!a.assign(&module, spine, v)?);
        assert_eq!(a.levels.fuel, 0);
        assert_eq!(a.zonk(m)?, m);
        Ok(())
    }

    #[test]
    pub(crate) fn rejects_cycles_escape_and_nonpatterns() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let alias = a.fresh(&[], n)?;
        a.unify(alias, m)?;
        let bad = a.put(Succ(alias))?;
        assert_eq!(a.unify(m, bad), Err("occurs check".into()));
        let v = a.put(Var(0))?;
        assert_eq!(a.unify(m, v), Err("scope escape".into()));
        let applied = a.fresh(&[(None, n), (None, n)], n)?;
        let repeated = a.sub(applied, v)?;
        assert!(a.unify(repeated, v).is_err());
        Ok(())
    }
}

#[cfg(test)]
mod scaling {
    use super::*;

    pub(crate) fn prefixes(n: usize, kind: u8) -> Result<(usize, usize)> {
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let f = a.put(Global(0, 0))?;
        let arg = a.put(Lit(8))?;
        let m = a.fresh(&[], nat)?;
        let other = a.fresh(&[], nat)?;
        let v = a.put(Var(0))?;
        let identity = a.put(Lam(nat, v))?;
        let mut p = match kind {
            0 | 3 => f,
            1 => {
                a.unify(m, f)?;
                m
            }
            2 => {
                // m := other 7, other := λx y. f
                let seven = a.put(Lit(7))?;
                let partial = a.put(App(other, seven))?;
                a.unify(m, partial)?;
                let inner = a.put(Lam(nat, f))?;
                let outer = a.put(Lam(nat, inner))?;
                a.unify(other, outer)?;
                m
            }
            _ => unreachable!(),
        };
        if kind == 3 {
            a.unify(m, identity)?
        }
        let mut inputs = Vec::new();
        for _ in 0..n {
            p = a.put(App(p, arg))?;
            inputs.push(if kind == 3 { a.put(App(m, p))? } else { p });
        }
        let before = a.levels.fuel;
        let mut previous = None;
        for (i, &x) in inputs.iter().enumerate().rev() {
            let z = a.zonk(x)?;
            if let Some(parent) = previous {
                assert_eq!(a.get(parent), App(z, arg))
            }
            if i == 0 {
                if kind == 2 {
                    assert_eq!(z, f)
                } else {
                    assert_eq!(a.get(z), App(f, arg))
                }
            }
            previous = Some(z);
        }
        Ok((before - a.levels.fuel, a.nodes.len() + a.normal.len()))
    }
    #[test]
    pub(crate) fn copies_are_equal_without_unfolding() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let count = |a: &mut Arena, n| {
            let nat = a.put(Nat)?;
            let motive = a.put(Lam(nat, nat))?;
            let zero = a.put(Zero)?;
            let ih = a.put(Var(0))?;
            let step = a.put(Lam(nat, ih))?;
            let step = a.put(Lam(nat, step))?;
            a.put(ElimNat(motive, zero, step, n))
        };
        // Evaluating either would take a million steps. A filled hole makes
        // the second a copy with another ID.
        let (nat, n) = (a.put(Nat)?, a.put(Lit(1_000_000))?);
        let hole = a.fresh(&[], nat)?;
        a.unify(hole, n)?;
        let (x, y) = (count(&mut a, n)?, count(&mut a, hole)?);
        assert_eq!(x, count(&mut a, n)?);
        assert_ne!(x, y);
        a.levels.fuel = 100;
        a.unify(x, y)?;
        // Terms written differently are still evaluated.
        let (three, four) = (a.put(Lit(3))?, a.put(Lit(4))?);
        let (x, y) = (count(&mut a, three)?, count(&mut a, four)?);
        a.levels.fuel = 1000;
        a.unify(x, y)
    }
    /// A term with 60 nodes and 2^60 paths to its variable.
    #[test]
    pub(crate) fn rewrites_visit_a_shared_part_once() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let f = a.put(Global(0, 0))?;
        let build = |a: &mut Arena, leaf| (0..60).try_fold(leaf, |x, _| {
            let half = a.put(App(f, x))?;
            a.put(App(half, x))
        });
        let (v0, v1, nat) = (a.put(Var(0))?, a.put(Var(1))?, a.put(Nat)?);
        let (x, up, at) = (build(&mut a, v0)?, build(&mut a, v1)?, build(&mut a, nat)?);
        let before = a.levels.fuel;
        assert_eq!(a.shift(x, 1)?, up);
        assert_eq!(a.sub(x, nat)?, at);
        // Under a binder, the shift of what is put in depends on the depth.
        let inner = a.put(Lam(nat, up))?;
        assert_eq!(a.sub(inner, v0)?, inner);
        assert!(before - a.levels.fuel < 10_000);
        Ok(())
    }
    #[test]
    pub(crate) fn descending_shared_spines_are_linear() -> Result<()> {
        for kind in 0..4 {
            let (work, space) = prefixes(10000, kind)?;
            let (twice, larger) = prefixes(20000, kind)?;
            assert!(
                work < 100_000 && twice * 10 <= work * 22,
                "kind {kind}: {work}/{twice}"
            );
            assert!(larger * 10 <= space * 22);
        }
        Ok(())
    }
    #[test]
    pub(crate) fn bare_aliases_do_not_capture_arguments() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let ty = a.put(Pi(n, n))?;
        let chain = (0..=200)
            .map(|_| a.fresh(&[], ty))
            .collect::<Result<Vec<_>>>()?;
        for pair in chain.windows(2) {
            a.unify(pair[0], pair[1])?
        }
        let v = a.put(Var(0))?;
        let lam = a.put(Lam(n, v))?;
        a.unify(chain[200], lam)?;
        a.levels.fuel = 1000;
        for i in [7, 8] {
            let arg = a.put(Lit(i))?;
            let app = a.put(App(chain[0], arg))?;
            assert_eq!(a.zonk(app)?, arg);
            for &m in &chain {
                assert_eq!(a.zonk(m)?, lam)
            }
        }
        a.finish()
    }
}

/// What `?f(?x)` is depends on `?x`, so the other side isn't computed before
/// `?x` is known.
#[test]
pub(crate) fn a_hole_that_must_wait_does_not_compute_the_other_side() -> Result<()> {
    let mut module = Module::default();
    module.extend_with(&heather_syntax_v2::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }"), drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(crate::GAS as usize);
    let nat = a.put(Nat)?;
    let function = a.put(Pi(nat, nat))?;
    let (f, x) = (a.fresh(&[], function)?, a.fresh(&[], nat)?);
    let left = a.put(App(f, x))?;
    let (down, many) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let right = a.put(App(down, many))?;
    let before = a.levels.steps();
    a.attempt(&module, left, right, true)?;
    let steps = a.levels.steps() - before;
    assert!(steps < 100, "{steps} steps");
    // Once `?f` is known, the two are compared.
    let zero = a.put(Zero)?;
    let nothing = a.put(Lam(nat, zero))?;
    a.attempt(&module, f, nothing, true)?;
    assert!(a.levels.steps() - before > 200);
    assert!(a.waiting.iter().all(|w| !w.active));
    Ok(())
}

/// `(λ x. down(x))(200)` is a call too, and a hole takes it without computing it.
#[test]
pub(crate) fn a_hole_takes_the_call_that_a_lambda_gives() -> Result<()> {
    let mut module = Module::default();
    module.extend_with(&heather_syntax_v2::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }"), drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(crate::GAS as usize);
    let (nat, x) = (a.put(Nat)?, a.put(Var(0))?);
    let hole = a.fresh(&[], nat)?;
    let (down, many) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let (inner, call) = (a.put(App(down, x))?, a.put(App(down, many))?);
    let function = a.put(Lam(nat, inner))?;
    let right = a.put(App(function, many))?;
    let before = a.levels.steps();
    a.attempt(&module, hole, right, true)?;
    let steps = a.levels.steps() - before;
    assert!(steps < 100, "{steps} steps");
    assert_eq!(a.zonk(hole)?, call);
    Ok(())
}

/// Finding out what keeps a term from reducing computes it, which can take long.
#[test]
pub(crate) fn a_term_without_holes_is_not_searched_for_one() {
    let mut a = Arena::default();
    a.reset();
    let (n, x) = (a.put(Nat).unwrap(), a.put(Var(0)).unwrap());
    let motive = a.put(Lam(n, n)).unwrap();
    let id = a.put(Lam(n, x)).unwrap();
    let step = a.put(Lam(n, id)).unwrap();
    // Each of these waits for the one inside it, and the last for a variable.
    let stuck = (0..50).fold(x, |inner, _| {
        let inner = a.put(App(id, inner)).unwrap();
        a.put(ElimNat(motive, x, step, inner)).unwrap()
    });
    let before = a.levels.steps();
    assert_eq!(a.blocker(&Module::default(), stuck, 0), Ok(None));
    assert_eq!(a.levels.steps(), before);
}
