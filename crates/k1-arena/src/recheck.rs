//! With [Arena::doubts], the kernel works every remembered type out again where it
//! is used in another context, and stops if the two differ. Only tests ask for
//! that. It takes the time that remembering saves, and has no say in what the
//! kernel accepts.
use super::*;
use value::T;

impl Checker<'_> {
    /// `t` was remembered for the open term `e`. Infer its type once in each
    /// context, as if nothing had been remembered from another one.
    pub(super) fn recheck(&mut self, e: E, t: T) {
        let place = (e, self.vm.env());
        if self.db.node(e).loose_bvars == 0 || !self.vm.rechecked.insert(place) { return }
        // None of this may count, or note anything about holes.
        let limits = std::mem::replace(&mut self.f, Fuel::new(1 << 32));
        let (count, open, trying) = (self.count.take(), self.open.take(), std::mem::take(&mut self.trying));
        let again = self.infer_node(self.db.node(e)).and_then(|t| self.spell(t));
        assert_eq!(again, self.spell(t), "a remembered type is another one here");
        (self.f, self.count, self.open, self.trying) = (limits, count, open, trying);
        if let Some(n) = &mut self.db.doubts { *n += 1; }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const FUEL: u64 = 100_000;

    fn mentions(db: &Arena, e: E, i: u32) -> bool {
        let n = db.node(e);
        if n.tag == Var { return n.operands[0] == i }
        n.children().enumerate().any(|(at, x)| mentions(db, x, i + n.tag.binds(at)))
    }

    /// The key is right only if no variable farther in is mentioned.
    #[test]
    fn the_innermost_variable_that_a_term_mentions() {
        for (vars, exact) in [([0, 1, 2, 3, 5, 9], true), ([2, 61, 62, 63, 64, 200], false)] {
            let mut db = Arena::new(true);
            let mut all: Vec<E> = vars.into_iter().map(|i| db.var(i).unwrap()).collect();
            all.push(db.make(Nat, &[]).unwrap());
            for i in 0..2000 {
                let [x, y] = [i * 7, i * i + 3].map(|at| all[at % all.len()]);
                all.push(db.make([App, Lam, Pi, Lam, Sigma][i % 5], &[x, y]).unwrap());
            }
            let mut open = 0;
            for e in all {
                let n = db.node(e);
                let Some(first) = (0..n.loose_bvars).find(|&i| mentions(&db, e, i)) else { assert_eq!(n.loose_bvars, 0); continue };
                assert!(if exact { n.innermost() == first } else { n.innermost() <= first }, "{e:?}: {} for {first}", n.innermost());
                open += 1;
            }
            assert!(open > 500, "{open} open terms");
        }
        // One far outside is still there below more binders than there are bits.
        let mut db = Arena::new(true);
        let (nat, mut e) = (db.make(Nat, &[]).unwrap(), db.var(200).unwrap());
        for left in (0..200).rev() {
            e = db.make(Lam, &[nat, e]).unwrap();
            assert!(db.node(e).innermost() <= left, "{left}");
        }
    }

    /// `f(0)` is one term, whatever `f` is. Its type is that of the `f` in scope,
    /// and is known again below a binder that it doesn't mention.
    #[test]
    fn a_type_belongs_to_a_variable_and_not_to_its_place() {
        let mut db = Arena::new(true);
        db.doubts = Some(0);
        let [nat, zero] = [Nat, Zero].map(|tag| db.make(tag, &[]).unwrap());
        let [v0, v1, v2] = [0, 1, 2].map(|i| db.var(i).unwrap());
        // f: Nat → n = n, and f: Nat → 0 = 0, after n.
        let own = db.make(Id, &[nat, v1, v1]).unwrap();
        let other = db.make(Id, &[nat, zero, zero]).unwrap();
        let [first, second] = [own, other].map(|t| db.make(Pi, &[nat, t]).unwrap());
        let [near, far] = [v0, v1].map(|f| db.make(App, &[f, zero]).unwrap());
        // The types where they are read: `n` is one variable farther out each time.
        let shown = [v1, v2].map(|n| db.make(Id, &[nat, n, n]).unwrap());
        db.transaction(0, FUEL, |c| {
            c.enter_local(nat)?;
            c.enter_local(first)?;
            let t = c.infer_value(near)?;
            assert_eq!(c.quote_delayed(t)?, shown[0]);
            for inner in [nat, own, nat] {
                c.enter_local(inner)?;
                let t = c.infer_value(far)?;
                assert_eq!(c.quote_delayed(t)?, shown[1]);
                c.vm.ctx.pop();
            }
            // The first was worked out and the other two were remembered.
            assert_eq!(c.vm.rechecked.len(), 2);
            c.vm.ctx.pop();
            c.enter_local(second)?;
            let t = c.infer_value(near)?;
            assert_eq!(c.quote_delayed(t)?, other);
            c.enter_local(nat)?;
            let t = c.infer_value(far)?;
            assert_eq!(c.quote_delayed(t)?, other);
            Ok(())
        }).unwrap();
    }

    /// What a type is about can lie outside of what the term mentions.
    #[test]
    fn a_type_can_mention_more_than_its_term() {
        let mut db = Arena::new(true);
        db.doubts = Some(0);
        let [nat, zero] = [Nat, Zero].map(|tag| db.make(tag, &[]).unwrap());
        let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| db.var(i).unwrap());
        // n: Nat, p: Nat → Nat × (n = n), and then `p(0).1` below more binders.
        let same = db.make(Id, &[nat, v2, v2]).unwrap();
        let pair = db.make(Sigma, &[nat, same]).unwrap();
        let dom = db.make(Pi, &[nat, pair]).unwrap();
        let part = |db: &mut Arena, p| { let x = db.make(App, &[p, zero]).unwrap(); db.make(Snd, &[x]).unwrap() };
        let [near, far] = [v0, v1].map(|p| part(&mut db, p));
        let shown = [v1, v2].map(|n| db.make(Id, &[nat, n, n]).unwrap());
        // `n = n` is no type for a variable in place of `n`.
        let wrong = db.make(Id, &[nat, v3, v3]).unwrap();
        db.transaction(0, FUEL, |c| {
            c.enter_local(nat)?;
            for _ in 0..2 {
                c.enter_local(dom)?;
                let t = c.infer_value(near)?;
                assert_eq!(c.quote_delayed(t)?, shown[0]);
                for _ in 0..2 {
                    c.enter_local(nat)?;
                    let t = c.infer_value(far)?;
                    assert_eq!(c.quote_delayed(t)?, shown[1]);
                    let own = c.delay(shown[1], c.vm.env())?;
                    assert_eq!(c.check_value(far, own), Ok(()));
                    c.vm.ctx.pop();
                }
                c.vm.ctx.pop();
            }
            // One more `n` in between: the same terms are about the inner one now.
            c.enter_local(nat)?;
            c.enter_local(dom)?;
            c.enter_local(nat)?;
            let t = c.infer_value(far)?;
            assert_eq!(c.quote_delayed(t)?, shown[1]);
            let outer = c.delay(wrong, c.vm.env())?;
            assert_eq!(c.check_value(far, outer), Err(Error::Mismatch));
            Ok(())
        }).unwrap();
    }
    /// `λ z. (λ p. p.fst, λ q. q.fst)`: `p` and `q` have different types, and the two
    /// bodies are one term. If the kernel thinks that it mentions only `z`, its type is
    /// wrong in the second. That is refused here by luck, and noticed with doubts.
    fn two_pairs(mistaken: bool, doubts: Option<u64>) -> Result<()> {
        let mut db = Arena::new(true);
        let level = db.intern_level(&L::zero())?;
        let (nat, unit, x) = (db.make(Nat, &[])?, db.at_level(Unit, level)?, db.var(0)?);
        let fst = db.make(Fst, &[x])?;
        let [first, second] = [nat, unit].map(|a| {
            let both = db.make(Sigma, &[a, nat]).unwrap();
            [db.make(Pi, &[both, a]).unwrap(), db.make(Lam, &[both, fst]).unwrap()]
        });
        let ty = db.make(Sigma, &[first[0], second[0]])?;
        let pair = db.make(Pair, &[ty, first[1], second[1]])?;
        let (ty, f) = (db.make(Pi, &[nat, ty])?, db.make(Lam, &[nat, pair])?);
        if mistaken { db.nodes[fst.0 as usize].free = 2; }
        db.doubts = doubts;
        db.transaction(0, FUEL, |c| c.check(f, ty))
    }

    #[test]
    fn a_wrong_memory_does_harm() {
        assert_eq!([two_pairs(false, None), two_pairs(false, Some(0))], [Ok(()), Ok(())]);
        assert_eq!(two_pairs(true, None), Err(Error::Mismatch));
    }

    #[test]
    #[should_panic(expected = "a remembered type is another one here")]
    fn a_wrong_memory_is_noticed() { let _ = two_pairs(true, Some(0)); }
}
