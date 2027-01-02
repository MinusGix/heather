//! With [Arena::doubts], the kernel works out again what it remembers, where that
//! is used in another context, and stops if the two differ. Only tests ask for
//! that. It takes the time that remembering saves, and has no say in what the
//! kernel accepts.
use super::*;
use value::{Src, T, V, Val};

/// The most steps for one call that is computed again.
const AGAIN: u64 = 1 << 28;

impl Checker<'_> {
    /// `t` was remembered for the open term `e`. Infer its type once in each
    /// context, as if nothing had been remembered from another one. That goes for
    /// calls too: with a wrong one on both sides, a wrong type could look right.
    pub(super) fn recheck(&mut self, e: E, t: T) {
        let place = (e, self.vm.env());
        if self.db.node(e).loose_bvars == 0 || !self.vm.rechecked.insert(place) { return }
        // None of this may count, or note anything about holes.
        let limits = std::mem::replace(&mut self.f, Fuel::new(1 << 32));
        let (count, open, trying) = (self.count.take(), self.open.take(), std::mem::take(&mut self.trying));
        // This can be inside of another recheck, which then goes on in its own way.
        let whole = std::mem::replace(&mut self.vm.whole, true);
        if !whole {
            std::mem::swap(&mut self.vm.open, &mut self.vm.whole_open);
            std::mem::swap(&mut self.vm.spelled, &mut self.vm.whole_spelled);
            self.vm.spelled_truncated = false;
        }
        let again = self.infer_node(self.db.node(e)).and_then(|t| self.spell(t));
        self.vm.whole = whole;
        if !whole {
            if self.vm.spelled_truncated {
                self.vm.spelled.clear();
                self.vm.spelled_truncated = false;
            }
            std::mem::swap(&mut self.vm.open, &mut self.vm.whole_open);
            std::mem::swap(&mut self.vm.spelled, &mut self.vm.whole_spelled);
        }
        assert_eq!(again, self.spell(t), "a remembered type is another one here");
        (self.f, self.count, self.open, self.trying) = (limits, count, open, trying);
        if let Some(n) = &mut self.db.doubts { n.types += 1; }
    }

    /// Look again at each call that was found in another environment. With the values
    /// of its variables put in, it has to be the same term in both: two sides that hold
    /// the same call count as equal, also if nobody ever computes it. If somebody did,
    /// compute it once more in the other environment. The calls inside of it go by
    /// their whole environment meanwhile, so none is taken over from another one.
    pub(super) fn recheck_calls(&mut self) {
        let reused = std::mem::take(&mut self.vm.reused);
        if reused.is_empty() { return }
        let limits = std::mem::replace(&mut self.f, Fuel::new(0));
        let (count, open) = (self.count.take(), self.open.take());
        // A number that was given deep inside another term can be one for that place alone.
        std::mem::swap(&mut self.vm.open, &mut self.vm.whole_open);
        std::mem::swap(&mut self.vm.spelled, &mut self.vm.whole_spelled);
        self.vm.spelled_truncated = false;
        self.vm.whole = true;
        let prev_recheck = std::mem::replace(&mut self.vm.in_vm_recheck, true);
        let mut done = Doubts::default();
        let mut same = HashSet::default();
        let mut same_vals = HashSet::default();
        for (t, e, first, env) in reused {
            self.f = Fuel::new(AGAIN);
            let known = self.vm.known(t);
            let again = self.delay(e, env).and_then(|here| {
                let there = self.delay(e, first)?;
                let written = self.spell(there)? == self.spell(here)?;
                let Some(v) = known.filter(|_| written) else { return Ok(written) };
                let w = self.force(here)?;
                self.same_result(v, w, &mut same, &mut same_vals)
            });
            if self.vm.spelled_truncated {
                self.vm.spelled.clear();
                self.vm.spelled_truncated = false;
            }
            match again {
                Err(Error::Fuel | Error::Depth | Error::Overflow) => done.unfinished += 1,
                again => assert_eq!(again, Ok(true), "a remembered call is another one here"),
            }
            if known.is_some() { done.computed += 1 }
            done.calls += 1;
        }
        self.vm.in_vm_recheck = prev_recheck;
        self.vm.whole = false;
        std::mem::swap(&mut self.vm.open, &mut self.vm.whole_open);
        std::mem::swap(&mut self.vm.spelled, &mut self.vm.whole_spelled);
        (self.f, self.count, self.open) = (limits, count, open);
        if let Some(n) = &mut self.db.doubts { n.calls += done.calls; n.computed += done.computed; n.unfinished += done.unfinished; }
    }

    /// Whether two values are the same, part by part. Nothing here needs a type.
    pub(super) fn same_result(&mut self, v: V, w: V, same: &mut HashSet<(T, T)>, same_vals: &mut HashSet<(V, V)>) -> Result<bool> {
        enum Work {
            Val(V, V),
            Part(T, T),
            DoneVal(V, V),
            DonePart(T, T),
        }
        let prev_recheck = std::mem::replace(&mut self.vm.in_vm_recheck, true);
        let res = (|| -> Result<bool> {
            let mut work = vec![Work::Val(v, w)];
            while let Some(item) = work.pop() {
                match item {
                    Work::DoneVal(a, b) => { same_vals.insert((a, b)); }
                    Work::DonePart(a, b) => { same.insert((a, b)); }
                    Work::Part(x, y) => {
                        if self.alike(x, y)? || same.contains(&(x, y)) { continue; }
                        // The VM and the interpreter can leave the same call or
                        // Nat recursion suspended in different environments.
                        // Compare the arguments before computing it. An open
                        // product can otherwise leave one comparison per
                        // predecessor of a 64-bit multiplier.
                        // Still inspect every computed result and every call being
                        // checked against its full environment.
                        if !self.vm.whole && self.vm.known(x).is_none() && self.vm.known(y).is_none() {
                            let pending = match (self.vm.thunk_src(x), self.vm.thunk_src(y)) {
                                (Src::Term(a, _), Src::Term(b, _)) => a == b && self.db.node(a).tag == App,
                                (Src::Node(ElimNat, _), Src::Node(ElimNat, _)) => true,
                                _ => false,
                            };
                            if pending && self.unlike(x, y, false)?.is_none() {
                                same.insert((x, y));
                                continue;
                            }
                        }
                        let (a, b) = (self.force(x)?, self.force(y)?);
                        work.push(Work::DonePart(x, y));
                        work.push(Work::Val(a, b));
                    }
                    Work::Val(a, b) => {
                        self.f.tick()?;
                        if a == b || same_vals.contains(&(a, b)) { continue; }
                        work.push(Work::DoneVal(a, b));
                        match (self.vm.val(a), self.vm.val(b)) {
                            (Val::Bind { tag, dom, body, env }, Val::Bind { tag: t, dom: d, body: bb, env: n }) if tag == t => {
                                let x = self.vm.fresh(dom)?;
                                let (l, r) = (self.close(body, env, x)?, self.close(bb, n, x)?);
                                work.push(Work::Part(l, r));
                                work.push(Work::Part(dom, d));
                            }
                            (Val::App { .. }, Val::App { .. }) => {
                                let ((f, xs), (g, ys)) = (self.vm.spine(a), self.vm.spine(b));
                                if xs.len() != ys.len() { return Ok(false); }
                                for (&x, &y) in xs.iter().zip(&ys).rev() {
                                    work.push(Work::Part(x, y));
                                }
                                work.push(Work::Val(f, g));
                            }
                            (Val::Node(s, xs), Val::Node(t, ys)) if s == t => {
                                for (&x, &y) in xs[..s.arity()].iter().zip(&ys[..s.arity()]).rev() {
                                    work.push(Work::Part(x, y));
                                }
                            }
                            (Val::Plus(n, x), Val::Plus(m, y)) if n == m => {
                                work.push(Work::Part(x, y));
                            }
                            (x, y) if x == y => {}
                            // One can be written in another way since, such as a word.
                            _ => {
                                let (x, y) = (self.vm.settled(a)?, self.vm.settled(b)?);
                                if !self.same_type(x, y)? { return Ok(false); }
                            }
                        }
                    }
                }
            }
            Ok(true)
        })();
        self.vm.in_vm_recheck = prev_recheck;
        res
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
        db.doubts = Some(Doubts::default());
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
        db.doubts = Some(Doubts::default());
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
    fn two_pairs(mistaken: bool, doubts: Option<Doubts>) -> Result<()> {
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
        assert_eq!([two_pairs(false, None), two_pairs(false, Some(Doubts::default()))], [Ok(()), Ok(())]);
        assert_eq!(two_pairs(true, None), Err(Error::Mismatch));
    }

    #[test]
    #[should_panic(expected = "a remembered type is another one here")]
    fn a_wrong_memory_is_noticed() { let _ = two_pairs(true, Some(Doubts::default())); }
    /// `g = λ z. λ x. (λ n. n + 1)(x) + 1`, and a proof by `Refl` that `g(0)(1) = g(0)(other)`.
    /// If the kernel thinks that the call inside mentions only `z`, it takes the
    /// value that it had for the first `x`.
    fn two_calls(other: u64, mistaken: bool, doubts: Option<Doubts>) -> Result<Option<Doubts>> {
        let mut db = Arena::new(true);
        let (nat, x) = (db.make(Nat, &[])?, db.var(0)?);
        let next = db.make(Succ, &[x])?;
        let next = db.make(Lam, &[nat, next])?;
        let call = db.make(App, &[next, x])?;
        let g = db.make(Succ, &[call])?;
        let g = db.make(Lam, &[nat, g])?;
        let g = db.make(Lam, &[nat, g])?;
        let mut at = |x| {
            let (z, x) = (db.literal(0)?, db.literal(x)?);
            let f = db.make(App, &[g, z])?;
            db.make(App, &[f, x])
        };
        let (l, r) = (at(1)?, at(other)?);
        let (ty, proof) = (db.make(Id, &[nat, l, r])?, db.make(Refl, &[nat, l])?);
        if mistaken { db.nodes[call.0 as usize].free = 2; }
        db.doubts = doubts;
        db.transaction(0, FUEL, |c| c.check(proof, ty))?;
        Ok(db.doubts)
    }

    #[test]
    fn a_wrong_call_would_prove_a_false_equation() {
        assert_eq!(two_calls(1, false, None), Ok(None));
        assert_eq!(two_calls(2, false, None), Err(Error::Mismatch));
        assert_eq!(two_calls(2, true, None), Ok(None));
    }

    #[test]
    #[should_panic(expected = "a remembered call is another one here")]
    fn a_wrong_call_is_noticed() { let _ = two_calls(2, true, Some(Doubts::default())); }

    /// `(λ i. f(c) + 1)(0) = (λ i. f(c) + 1)(1)` for a variable `c`: the call is the same below
    /// each `i`. It is computed again for the second, which gives the same.
    #[test]
    fn a_call_is_known_below_a_variable_that_it_does_not_mention() {
        let mut db = Arena::new(true);
        let nat = db.make(Nat, &[]).unwrap();
        let [x, y] = [0, 1].map(|i| db.var(i).unwrap());
        let next = db.make(Succ, &[x]).unwrap();
        let next = db.make(Lam, &[nat, next]).unwrap();
        let call = db.make(App, &[next, y]).unwrap();
        let g = db.make(Succ, &[call]).unwrap();
        let g = db.make(Lam, &[nat, g]).unwrap();
        let [l, r] = [0, 1].map(|i| { let i = db.literal(i).unwrap(); db.make(App, &[g, i]).unwrap() });
        let same = db.make(Id, &[nat, l, r]).unwrap();
        let ty = db.make(Pi, &[nat, same]).unwrap();
        let proof = db.make(Refl, &[nat, l]).unwrap();
        let proof = db.make(Lam, &[nat, proof]).unwrap();
        db.doubts = Some(Doubts::default());
        db.transaction(0, FUEL, |c| c.check(proof, ty)).unwrap();
        let doubts = db.doubts.unwrap();
        assert!(doubts.calls >= 1 && doubts.unfinished == 0, "{doubts:?}");
    }

    /// The verifier can receive the same delayed application with differently
    /// written arguments. For an open product, forcing both copies can leave
    /// one comparison per predecessor of the multiplier.
    #[test]
    fn a_delayed_product_is_compared_at_its_arguments() -> Result<()> {
        use k1::Node as K;
        let nat = || K::Nat.expr();
        let var = |i| K::Var(i).expr();
        let lam = |body| K::Lam(nat(), body).expr();
        let mul = |n| {
            let plus = K::ElimNat(lam(nat()), var(0), lam(lam(K::Succ(var(0)).expr())), var(2)).expr();
            [lam(nat()), K::Zero.expr(), lam(lam(plus)), K::NatLit(n).expr()]
        };
        let app = |x| K::Const(0, vec![]).expr().app(x);
        let ty = K::Pi(nat(), nat()).expr();
        let id = lam(var(0)).app(var(0));
        let other = K::Succ(var(0)).expr();
        for (n, arg, equal) in [(u64::MAX, id.clone(), true), (2, id, true), (2, other.clone(), false), (0, other, true)] {
            let args = mul(n);
            let [m, z, s, k] = args.clone();
            let body = lam(K::ElimNat(m, z, s, k).expr());
            let mut db = Arena::new(true);
            let (t, b) = (db.import(&ty)?, db.import(&body)?);
            db.add(0, Decl::Def(t, b), FUEL)?;
            let (domain, call, argument) = (db.import(&nat())?, db.import(&app(var(0)))?, db.import(&arg)?);
            let parts = args.iter().map(|a| db.import(a)).collect::<Result<Vec<_>>>()?;
            for opened in [false, true] {
                let same = db.transaction(0, FUEL, |c| {
                    let x = c.enter_local(domain)?;
                    let env = c.vm.env();
                    let y = c.delay(argument, env)?;
                    let mut delayed = |arg| {
                        if !opened { return c.close(call, env, arg) }
                        let xs = parts.iter().map(|&e| c.close(e, env, arg)).collect::<Result<Vec<_>>>()?;
                        c.vm.node(ElimNat, &xs)
                    };
                    let (a, b) = (delayed(x)?, delayed(y)?);
                    let left = c.vm.value(Val::Plus(value::Num::Small(1), a))?;
                    let right = c.vm.value(Val::Plus(value::Num::Small(1), b))?;
                    let compare = |c: &mut Checker<'_>| c.same_result(left, right, &mut HashSet::default(), &mut HashSet::default());
                    let same = compare(c)?;
                    if n == u64::MAX {
                        // With actual results present we must notice a wrong one,
                        // even though the arguments still agree.
                        let zero = c.vm.value(Val::Lit(value::ZERO))?;
                        let one = c.vm.value(Val::Lit(value::Num::Small(1)))?;
                        c.vm.replace(a, zero);
                        c.vm.replace(b, one);
                        assert!(!compare(c)?);
                    }
                    Ok(same)
                })?;
                assert_eq!(same, equal, "multiplier {n}, opened {opened}");
            }

            let mut small = k1::Env::default();
            small.add(&k1::Decl::Def { univ_params: 0, ty: ty.clone(), body, reducible: true }, FUEL)?;
            let left = app(var(0));
            let eq = K::Id(nat(), left.clone(), app(arg)).expr();
            let ty = K::Pi(nat(), eq).expr();
            let body = lam(K::Refl(nat(), left).expr());
            let proof = k1::Decl::Def { univ_params: 0, ty, body, reducible: false };
            assert_eq!(small.add(&proof, FUEL).err(), (!equal).then_some(k1::Error::Mismatch));
        }
        Ok(())
    }
}
