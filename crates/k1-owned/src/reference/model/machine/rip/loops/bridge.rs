//! Project a reachable transaction fold onto the snapshot semantics.
//! The conclusion contains witnesses for time and the entire final payload.
//! P is the very same step-closed predicate used by the RIP proof.
use super::*;

mod frame;
use frame::Separation;

fn bind(ctx: &[Expr], body: Expr, ty: bool) -> Expr {
    ctx.iter().rev().fold(body, |b, t| {
        if ty { pi(t.clone(), b) } else { lam(t.clone(), b) }
    })
}

fn define(book: &mut Book, ctx: &[Expr], ty: Expr, body: Expr) -> Check<Expr> {
    book.define(Some(bind(ctx, ty, true)), bind(ctx, body, false))
}

// Abstract closed constants under an arbitrary binder spine. This keeps
// conversion in the induction from expanding the little-endian operations.
// The resulting term is checked again at its concrete specialization.
fn abstract_over(term: &Expr, params: &[Expr], depth: u32) -> heather_k1::Result<Expr> {
    if let Const(id, _) = &**term {
        for (i, p) in params.iter().rev().enumerate() {
            if matches!(&**p, Const(other, _) if id == other) {
                return Ok(v(depth + i as u32));
            }
        }
        return Ok(term.clone());
    }
    Ok(term.map(&mut (), |_, e, n| abstract_over(e, params, depth+n),
        |_, l| Ok(l.clone()))?.expr())
}

fn pred() -> Expr {
    pi(Nat.expr(), predicate())
}
fn answer() -> Expr {
    Sigma(Nat.expr(), mem()).expr()
}
fn pair(x: Expr, m: Expr) -> Expr {
    Pair(answer(), x, m).expr()
}
fn fst(x: Expr) -> Expr { Fst(x).expr() }
fn snd(x: Expr) -> Expr { Snd(x).expr() }
fn succ(x: Expr) -> Expr { Succ(x).expr() }
fn unit() -> Expr { Unit(L::zero()).expr() }


// P t payload h : P t (RET, payload)
fn terminal(book: &mut Book, end: usize) -> Check<(Expr, Expr)> {
    let halt = |s| Pair(cpu(), lit(end as u64), s).expr();
    let view = |s: Expr| pair(get(fst(s.clone()), AX), snd(s));
    // P expected time payload
    let last = Sigma(
        v(3).apps([v(1), halt(v(0))]),
        eq(answer(), view(v(1)), v(3)),
    ).expr();
    let result = Sigma(Nat.expr(), Sigma(payload(), last).expr()).expr();
    let obs = book.define(None, lam(pred(), lam(answer(), result)))?;
    let ctx = [pred(), Nat.expr(), payload(), v(2).apps([v(1), halt(v(0))])];
    let out = view(v(1));
    let goal = obs.apps([v(3), out.clone()]);
    let proof = Pair(
        Sigma(v(3).apps([v(2), halt(v(1))]), eq(answer(), up(&out, 1), up(&out, 1))).expr(),
        v(0), Refl(answer(), out.clone()).expr(),
    ).expr();
    let rest = Sigma(payload(), Sigma(
        v(4).apps([v(3), halt(v(0))]),
        eq(answer(), view(v(1)), up(&out, 2)),
    ).expr()).expr();
    let body = Pair(goal.clone(), v(2), Pair(rest, v(1), proof).expr()).expr();
    Ok((obs, define(book, &ctx, goal, body)?))
}

struct Projection<'a> {
    trace: &'a Trace<'a>,
    source: Snapshot,
    obs: Expr,
    done: Expr,
    sep: Option<Separation>,
}

impl Trace<'_> {
    pub(super) fn bridge(&self, book: &mut Book, ctx: &[Expr], path: Expr, source: Snapshot) -> Check<Expr> {
        let (obs, done) = terminal(book, self.code.end)?;
        let sep = if MUTABLE.contains(&self.code.k) {
            Some(Separation::new(book, self.code)?)
        } else { None };
        let p = Projection { trace: self, source, obs, done, sep };
        let lemma = p.induct(book).map_err(|e| format!("projection: {e}"))?;
        p.apply(book, ctx, path, lemma)
    }
}

impl Projection<'_> {
    fn code(&self) -> &Program<'_> { self.trace.code }

    fn fold(&self, n: Expr, s: Expr, t: Expr) -> Expr {
        let c = self.code();
        self.trace.fold.apps([c.read.clone(), c.write.clone(), n, s, t])
    }

    fn expected(&self, m: Expr, n: Expr, s: Expr) -> Expr {
        let run = self.source.run.apps([m.clone(), n, fst(s.clone())]);
        if self.sep.is_some() {
            run.app(snd(s))
        } else if self.code().search() {
            pair(add(get(fst(s), self.trace.counter.cursor), run), m)
        } else {
            pair(run, m)
        }
    }

    // n is the number of trips after this one. Generalize the initial
    // memory, registers, elapsed time, and the domain of untouched words.
    fn state(&self, r: u32) -> Expr {
        if self.sep.is_some() { v(r) } else { Pair(payload(), v(r), v(r+1)).expr() }
    }

    fn context(&self, n: Expr) -> Vec<Expr> {
        let mut ctx = vec![pred(), mem(), if self.sep.is_some() { payload() } else { tuple_type(N) }, Nat.expr()];
        if let Some(sep) = &self.sep {
            ctx.extend(sep.args(up(&n, 4)));
        } else if self.code().search() {
            let ctr = &self.trace.counter;
            ctx.push(equal(
                ctr.end(get(v(1), ctr.cursor), succ(up(&n, 4))),
                get(v(1), ctr.limit),
            ));
        }
        let d = ctx.len() as u32 - 4;
        ctx.push(self.fold(up(&n, ctx.len()), self.state(d + 1), v(d)).app(v(d + 3)));
        ctx
    }

    fn invariant(&self, n: Expr) -> Expr {
        let ctx = self.context(n.clone());
        let d = ctx.len() as u32;
        let out = self.expected(v(d-2), succ(up(&n, ctx.len())), self.state(d-3));
        bind(&ctx, self.obs.apps([v(d-1), out]), true)
    }

    fn induct(&self, book: &mut Book) -> Check<Expr> {
        let arm = fun(lam(self.invariant(v(0)), self.trip(true)?));
        let proof = ElimNat(fun(self.invariant(v(0))), self.trip(false)?, arm, v(0)).expr();
        let ty = pi(Nat.expr(), self.invariant(v(0)));
        let body = fun(proof);
        let Some(sep) = &self.sep else { return book.define(Some(ty), body); };
        let c = self.code();
        let params = [c.read.clone(), c.write.clone(), sep.law.clone()];
        let law = book.env.infer(0, &sep.law, 1_000_000).map_err(|e| format!("{e:?}"))?;
        let abstracted = |e, n| abstract_over(e, &params[..n], 0).map_err(|e| format!("{e:?}"));
        let ctx = [reader(), writer(), abstracted(&law, 2)?];
        let general = define(book, &ctx, abstracted(&ty, 3)?, abstracted(&body, 3)?)?;
        book.define(Some(ty), general.apps(params))
    }

    fn trip(&self, more: bool) -> Check<Expr> {
        let n = if more { succ(v(1)) } else { lit(0) };
        let ctx = self.context(n);
        let d = ctx.len() as u32;
        let c = self.code();
        let f = Frame::open(self.state(d-3));
        let mut next = f.clone();
        if self.sep.is_none() { next.m = v(d-2); }
        let rw = [c.read.clone(), c.write.clone()];
        for j in c.head()..c.stop {
            if self.sep.is_some() {
                let ins = c.edges[j].3;
                next.r = execute(ins, next.r, |a| c.read.apps([v(d-2), a]))?;
                if stores(ins) {
                    next.m = c.write.apps([next.m, next.r[ADDR].clone(), next.r[DATA].clone()]);
                }
            } else {
                c.update(&mut next, j, rw.clone())?;
            }
        }
        let t = plus(v(d-4), c.stop - c.head());
        let body = if c.search() {
            self.search(more, next, t)?
        } else {
            let h = match &self.sep {
                Some(sep) => sep.rewrite(self, more, &f, t.clone())?,
                None => v(0),
            };
            if more {
                let mut args = vec![v(d-1), v(d-2), if self.sep.is_some() { next.pack() } else { tuple(&next.r) }, t];
                if let Some(sep) = &self.sep { args.extend(sep.advance(&next)); }
                v(d).apps(args).app(h)
            } else {
                self.finish(v(d-1), next, t, h)?
            }
        };
        Ok(bind(&ctx, body, false))
    }

    fn finish(&self, p: Expr, mut f: Frame, t: Expr, h: Expr) -> Check<Expr> {
        let c = self.code();
        for j in c.exit() {
            c.update(&mut f, j, [c.read.clone(), c.write.clone()])?;
        }
        Ok(self.done.apps([p, plus(t, c.exit().len()), f.pack(), h]))
    }


    // Search returns the absolute cursor. The snapshot counts successful
    // comparisons, so use (i+1)+r = i+(r+1) on the continuation edge.
    fn search(&self, more: bool, checked: Frame, t: Expr) -> Check<Expr> {
        let c = self.code();
        let ctr = &self.trace.counter;
        let i = checked.r[ctr.cursor].clone();
        let n = if more { succ(v(7)) } else { lit(0) };
        let mut next = checked.clone();
        for j in c.start..c.head() {
            c.update(&mut next, j, [c.read.clone(), c.write.clone()])?;
        }
        let elapsed = plus(t.clone(), 3);
        let early = self.finish(v(5), checked.clone(), t.clone(), v(0))?;
        let stop = c.answer(plus(t, c.exit().len()), {
            let mut f = checked.clone();
            for j in c.exit() { c.update(&mut f, j, [c.read.clone(), c.write.clone()])?; }
            f.pack()
        });
        let keep = if more {
            self.fold(v(7), next.pack(), elapsed.clone())
        } else {
            c.answer(succ(elapsed.clone()), next.pack())
        };
        let rest = self.source.run.apps([v(4), n.clone(), tuple(&next.r)]);
        let obs = |x| self.obs.apps([v(5), pair(x, v(4))]);
        let later = if more {
            let distance = ctr.trip(i.clone(), n, v(1)).0;
            let ih = v(6).apps([v(5), v(4), tuple(&next.r), elapsed, distance, v(0)]);
            transport(add(succ(i.clone()), rest.clone()), ctr.advance.apps([i.clone(), rest.clone()]),
                self.obs.apps([v(6), pair(v(0), v(5))]), ih)
        } else {
            let done = self.done.apps([v(5), succ(elapsed), next.pack(), v(0)]);
            if c.k == FindZero {
                // On exhaustion RET leaves AX at the original length.
                let x = succ(i.clone());
                transport(x.clone(), v(1), pi(self.obs.apps([v(6), pair(v(0), v(5))]),
                    up(&obs(x.clone()), 2)), lam(obs(x), v(0))).app(done)
            } else { done }
        };
        let test = checked.r[TAKEN].clone();
        let z = if c.k == FindZero { compare(v(0), lit(0), true) } else { v(0) };
        let pre = c.select(z, up(&keep, 1), up(&stop, 1)).app(v(6));
        let out = add(up(&i, 1), choose(v(0), succ(up(&rest, 1)), lit(0)));
        let motive = fun(pi(pre, self.obs.apps([v(7), pair(up(&out, 1), v(6))])));
        let branch = |e: &Expr| heather_k1::Fuel::new(1_000_000).shift(e, 1, 1).unwrap();
        let base = lam(stop.app(v(5)), branch(&early));
        let arm = fun(lam(up(&motive, 1).app(v(0)), up(&lam(keep.app(v(5)), branch(&later)), 2)));
        Ok(ElimNat(motive, base, arm, test).expr().app(v(0)))
    }

    // Generalize the swap count independently of the entry registers.
    // Zero swaps consumes just RET. The positive branch uses the same
    // projection as the forward stores.
    fn reverse_projection(&self, f: &Frame, t: Expr, lemma: Expr, h: Expr, fuel: Expr) -> Check<Expr> {
        let c = self.code();
        let sep = self.sep.as_ref().unwrap();
        let s = f.pack();
        let zero = c.answer(succ(t.clone()), s.clone());
        let step = self.fold(v(1), up(&s, 3), up(&t, 3));
        let result = ElimNat(fun(c.observation()), up(&zero, 1), fun(lam(c.observation(), step)), v(0)).expr();
        let pre = up(&result, 1).app(v(10));
        let out = self.expected(v(6), v(0), up(&s, 1));
        let post = self.obs.apps([v(9), out]);
        let safe = sep.initial(v(0), &f.lift(1));
        let motive = fun(pi(safe, pi(pre, up(&post, 2))));
        let terminal = self.done.apps([v(8), succ(t.clone()), s.clone()]);
        let base = lam(unit(), up(&terminal, 1));
        let mut args = vec![v(1), v(10), v(7), up(&s, 2), t];
        args.extend(sep.start(v(7)));
        let arm = fun(lam(up(&motive, 1).app(v(0)), lemma.apps(args)));
        let proof = ElimNat(motive, base, arm, fuel).expr();
        Ok(up(&proof, 1).apps([v(0), up(&h, 1)]))
    }

    fn apply(&self, book: &mut Book, ctx: &[Expr], path: Expr, lemma: Expr) -> Check<Expr> {
        let c = self.code();
        let n = succ(v(6));
        let mut f = c.initial(succ(v(5))).lift(1);
        let last = match c.k { FindZero => 13, MemcmpU64 => 24, _ => c.start };
        for j in 0..last {
            c.update(&mut f, j, [c.read.clone(), c.write.clone()])?;
        }
        let t = lit(last as u64);
        let mut ctx = ctx.to_vec();
        let mut args = vec![v(6), v(8), v(5), if self.sep.is_some() { f.pack() } else { tuple(&f.r) }, t.clone()];
        let h = path.apps((0..9).rev().map(v));
        let mut extra = 0;
        let mut fuel = n.clone();
        if let Some(sep) = &self.sep {
            if c.k == ReverseInplace { fuel = abi::half(n.clone()); }
            if !matches!(c.k, FillU64 | ZeroU64) {
                ctx.push(sep.initial(fuel.clone(), &f));
                extra = 1;
            }
            args.extend(sep.start(v(5)));
        } else if c.search() {
            args.push(self.trace.counter.initial.app(n.clone()));
        }
        let proof = if c.k == ReverseInplace {
            self.reverse_projection(&f, t, lemma, h, fuel.clone())?
        } else {
            let apply = lemma.apps(args);
            if extra == 1 {
                up(&apply, 1).apps([v(0), up(&h, 1)])
            } else if self.sep.is_some() {
                apply.apps([Triv(L::zero()).expr(), h])
            } else {
                apply.app(h)
            }
        };
        let params = match c.k {
            ReverseInplace => vec![v(5), v(4), n],
            CopySlice => vec![v(5), v(3), v(4), n, v(2), v(1)],
            _ if self.sep.is_some() => vec![v(5), v(4), v(3), n, v(2), v(1)],
            _ => vec![v(5), v(4), v(3), n],
        };
        let spec = self.source.spec.apps(params.clone());
        let path = self.source.proof.apps(params);
        let run = self.source.run.apps([v(5), fuel, tuple(&f.r)]);
        let (ty, x, result, motive) = if self.sep.is_some() {
            (answer(), run.app(v(5)), spec, v(1))
        } else {
            (Nat.expr(), run, pair(spec, v(5)), pair(v(1), v(7)))
        };
        let goal = self.obs.apps([v(8), result]);
        let family = lam(ty.clone(), lam(eq(ty, up(&x, 1), v(0)), self.obs.apps([v(10), motive])));
        let proof = if c.search() {
            transport(add(lit(0), x.clone()), self.trace.counter.initial.app(x),
                self.obs.apps([v(9), pair(v(0), v(6))]), proof)
        } else { proof };
        let body = J(up(&family, extra), proof, up(&path, extra)).expr();
        if let Some(rev) = &self.source.reverse {
            let (ty, proof) = self.views(rev, body);
            return define(book, &ctx, ty, proof);
        }
        define(book, &ctx, up(&goal, extra), body)
    }

    // One existential output sequence witnesses both equalities with
    // root 4 and the reached memory, including the two-store ordering.
    fn views(&self, rev: &swap::Reverse, body: Expr) -> (Expr, Expr) {
        let n = succ(v(7));
        let count = abi::half(n.clone());
        let right = minus(indexed(v(5), n.clone()), 8);
        let input = rev.gather.apps([v(6), count.clone(), v(5), right.clone()]);
        let output = rev.swap.app(input.clone());
        let center = self.code().read.apps([v(6), indexed(v(5), count)]);
        let laws = |ps: Expr, d| {
            let law = |i: usize| {
                let flat = |xs| rev.views.flatten[i].apps([up(&center, d), xs, nil()]);
                eq(list(), c(4).app(flat(up(&input, d))), flat(ps.clone()))
            };
            Sigma(law(0), up(&law(1), 1)).expr()
        };
        let result = |ps: Expr, d: usize| {
            let m = rev.commit.apps([ps, up(&v(5), d), up(&right, d), up(&v(6), d)]);
            self.obs.apps([up(&v(9), d), pair(up(&n, d), m)])
        };
        let rest = Sigma(laws(v(0), 1), result(v(1), 2)).expr();
        let goal = Sigma(reverse::pairs(), rest).expr();
        let ty = Sigma(laws(output.clone(), 0), up(&result(output.clone(), 0), 1)).expr();
        let proof = rev.views.proof.apps([center, input]);
        (goal.clone(), Pair(goal, output, Pair(ty, proof, body).expr()).expr())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cap_bridge_rejects_floor_on_either_side() {
        // Both programs have identical lengths, ABI and control flow.
        // Start from a valid cap snapshot, then change just the source
        // expression in the conclusion or just the fetched CMOV.
        for change_source in [true, false] {
            let (env, root, prefix) = source(CapInplace);
            let mut book = Book { env, decls: wire::decode(&prefix).unwrap() };
            let (read, write) = bytes::memory(&mut book).unwrap();
            let (entry, body, exit) = encoding(CapInplace);
            let setup = book.define(None, fused(entry).unwrap()).unwrap();
            let block = book.define(None, fused(body).unwrap()).unwrap();
            let mut snapshot = maps::prove(
                &mut book, CapInplace, block, setup, read.clone(), write.clone(),
            ).unwrap();
            let code = if change_source {
                let Some(Decl::Def { body: spec, .. }) = book.decls.last() else { panic!() };
                let open = abstract_over(spec, &[root], 0).unwrap();
                let changed = heather_k1::Fuel::new(1_000_000)
                    .sub(&open, &transform(FloorInplace)).unwrap();
                snapshot.spec = book.define(None, changed).unwrap();
                body
            } else {
                encoding(FloorInplace).1
            };
            let blocks = [entry, code, exit];
            let raw = blocks.into_iter().flat_map(str::split_whitespace)
                .flat_map(digits).collect::<Vec<_>>();
            let mut image = nil();
            for chunk in raw.rchunks(16) {
                let prefix = chunk.iter().rev().fold(image, |xs, &x| cons(x, xs));
                image = book.define(None, prefix).unwrap();
            }
            let err = rip::prove(
                &mut book, CapInplace, image, blocks, read, write, Some(snapshot),
            ).unwrap_err();
            assert!(err.contains("bridge:") && err.contains("Mismatch"), "{err}");
            assert_eq!(err.contains("projection:"), !change_source, "{err}");
        }
    }
}
