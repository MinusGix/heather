//! Exact reachability from entry to RET. The specification folds straight
//! line register and byte transactions. Only the proof uses instruction
//! fetch, relative branches, and the predicate closed under CPU steps.
use super::*;
mod bridge;
use counter::{Counter, transport};
use std::ops::Range;

pub(super) struct Program<'a> {
    pub edges: &'a [(usize, Expr, Expr, &'a str)],
    pub schemes: &'a [Expr],
    pub start: usize,
    pub stop: usize,
    pub end: usize,
    pub k: Kernel,
    pub read: Expr,
    pub write: Expr,
    pub advance: Expr,
}

fn plus(mut x: Expr, n: usize) -> Expr {
    for _ in 0..n {
        x = Succ(x).expr();
    }
    x
}

#[derive(Clone)]
struct Frame {
    r: File,
    m: Expr,
}
impl Frame {
    fn open(s: Expr) -> Self {
        Self {
            r: std::array::from_fn(|i| get(Fst(s.clone()).expr(), i)),
            m: Snd(s).expr(),
        }
    }
    fn lift(&self, n: usize) -> Self {
        Self {
            r: self.r.clone().map(|x| up(&x, n)),
            m: up(&self.m, n),
        }
    }
    fn pack(&self) -> Expr {
        Pair(payload(), tuple(&self.r), self.m.clone()).expr()
    }
    fn at(&self, pc: Expr) -> Expr {
        Pair(cpu(), pc, self.pack()).expr()
    }
}

struct Path {
    frame: Frame,
    t: Expr,
    proof: Expr,
}

// The ambient binders are read, write, fetch, one equality per instruction, P,
// closure. Depth is the de Bruijn index of closure.
impl Program<'_> {
    fn pc(&self, j: usize) -> Expr {
        lit(self.edges[j].0 as u64)
    }
    fn search(&self) -> bool {
        matches!(self.k, FindZero | MemcmpU64)
    }
    fn head(&self) -> usize {
        self.start + if self.search() { 3 } else { 0 }
    }
    fn done(&self) -> Range<usize> {
        if self.k == FindZero {
            self.stop + 3..self.stop + 4
        } else {
            self.exit()
        }
    }
    fn exit(&self) -> Range<usize> {
        self.stop
            ..self.stop
                + if matches!(self.k, CopySlice | DotProduct | FindZero) {
                    2
                } else {
                    1
                }
    }
    fn update(&self, f: &mut Frame, j: usize, [read, write]: [Expr; 2]) -> Check<()> {
        let ins = self.edges[j].3;
        f.r = execute(ins, f.r.clone(), |a| read.apps([f.m.clone(), a]))?;
        if stores(ins) {
            f.m = write.apps([f.m.clone(), f.r[ADDR].clone(), f.r[DATA].clone()]);
        }
        Ok(())
    }
    fn memory(&self, d: u32) -> [Expr; 2] {
        let f = d + 2 + self.edges.len() as u32;
        [v(f + 2), v(f + 1)]
    }
    fn walk(&self, d: u32, range: Range<usize>, mut path: Path) -> Check<Path> {
        for j in range {
            let pos = self.pc(j);
            let next = v(d).apps([path.t.clone(), path.frame.at(pos.clone()), path.proof]);
            path.t = Succ(path.t).expr();
            path.proof = self.advance.apps([
                v(d + 2 + self.edges.len() as u32),
                pos,
                self.schemes[j].apps(self.memory(d)),
                v(d + 1 + (self.edges.len() - j) as u32),
                tuple(&path.frame.r),
                path.frame.m.clone(),
                v(d + 1).app(path.t.clone()),
                next,
            ]);
            self.update(&mut path.frame, j, self.memory(d))?;
        }
        Ok(path)
    }

    // Independent of RIP: compose the data effects, then iterate them.
    fn block(&self, book: &mut Book, range: Range<usize>) -> Check<Expr> {
        let mut f = Frame::open(v(0));
        for j in range {
            self.update(&mut f, j, [v(2), v(1)])?;
        }
        book.define(None, abstract_memory(lam(payload(), f.pack())))
    }
    // Keep the final observation under the case split. This avoids
    // projecting all 17 registers through a stuck data comparison.
    fn answer(&self, t: Expr, s: Expr) -> Expr {
        let halt = Pair(cpu(), lit(self.end as u64), up(&s, 1)).expr();
        lam(pi(Nat.expr(), predicate()), v(0).apps([up(&t, 1), halt]))
    }
    fn observation(&self) -> Expr {
        pi(pi(Nat.expr(), predicate()), Sort(L::zero()).expr())
    }
    fn select(&self, z: Expr, keep: Expr, stop: Expr) -> Expr {
        let (no, yes) = if self.k == FindZero {
            (keep, stop)
        } else {
            (stop, keep)
        };
        ElimNat(
            fun(self.observation()),
            no,
            fun(lam(self.observation(), up(&yes, 2))),
            z,
        )
        .expr()
    }
    fn scan_fold(&self, book: &mut Book) -> Check<Expr> {
        let data = self.block(book, self.head()..self.stop)?;
        let step = self.block(book, self.start..self.head())?;
        let early = self.block(book, self.exit())?;
        let runner = pi(payload(), pi(Nat.expr(), self.observation()));
        let round = |more: bool| {
            let i = if more { 5 } else { 3 };
            let apply = |b: &Expr, s: Expr| b.apps([v(i + 1), v(i), s]);
            let checked = apply(&data, v(1));
            let z = get(Fst(checked.clone()).expr(), ZF);
            let t = plus(v(0), self.stop - self.head());
            let stop = self.answer(
                plus(t.clone(), self.exit().len()),
                apply(&early, checked.clone()),
            );
            let advanced = apply(&step, checked);
            let t = plus(t, 3);
            let keep = if more {
                v(2).apps([advanced, t])
            } else {
                self.answer(Succ(t).expr(), advanced)
            };
            lam(payload(), fun(self.select(z, keep, stop)))
        };
        let arm = fun(lam(runner.clone(), round(true)));
        book.define(
            None,
            abstract_memory(fun(ElimNat(fun(runner), round(false), arm, v(0)).expr())),
        )
    }
    fn fold(&self, book: &mut Book) -> Check<Expr> {
        if self.search() {
            return self.scan_fold(book);
        }
        let body = self.block(book, self.start..self.stop)?;
        let exit = self.block(book, self.exit())?;
        let runner = pi(payload(), pi(Nat.expr(), self.observation()));
        let bind = |x| lam(payload(), fun(x));
        let s = |i| body.apps([v(i + 1), v(i), v(1)]);
        let t = plus(v(0), self.stop - self.start);
        // RET completes the last trip. Later trips carry elapsed time.
        let base = bind(self.answer(
            plus(t.clone(), self.exit().len()),
            exit.apps([v(4), v(3), s(3)]),
        ));
        let arm = fun(lam(runner.clone(), bind(v(2).apps([s(5), t]))));
        book.define(
            None,
            abstract_memory(fun(ElimNat(fun(runner), base, arm, v(0)).expr())),
        )
    }
    fn post(&self, d: u32, out: Expr) -> Expr {
        out.app(v(d + 1))
    }
    fn initial(&self, n: Expr) -> Frame {
        // memory p q a b
        let mut r: File = std::array::from_fn(|_| lit(0));
        r[DI] = v(3);
        r[SI] = n.clone();
        r[DX] = v(1);
        r[CX] = v(0);
        match self.k {
            AxpyInplace => {
                r[DI] = v(1);
                r[SI] = v(3);
                r[DX] = n.clone();
                r[CX] = v(2);
                r[R8] = n;
            }
            DotProduct | CopySlice | MemcmpU64 => {
                r[DX] = v(2);
                r[CX] = n;
            }
            _ => {}
        }
        Frame { r, m: v(4) }
    }

    pub fn positive(&self, book: &mut Book, step: Expr, fetch: Expr, snapshot: Option<Snapshot>) -> Check<Expr> {
        let counter = Counter::new(book, self.k)?;
        let fold = self.fold(book)?;
        let trace = Trace {
            code: self,
            counter,
            fold,
        };
        let mut inputs = vec![self.read.clone(), self.write.clone(), fetch.clone()];
        let mut ctx = vec![reader(), writer(), pi(Nat.expr(), handler())];
        for (i, (pc, _, proof, _)) in self.edges.iter().enumerate() {
            ctx.push(eq(
                handler(),
                v(i as u32).app(lit(*pc as u64)),
                self.schemes[i].apps([v(i as u32 + 2), v(i as u32 + 1)]),
            ));
            inputs.push(proof.clone());
        }
        let closed = pi(
            Nat.expr(),
            pi(
                cpu(),
                pi(
                    v(2).apps([v(1), v(0)]),
                    v(3).apps([
                        Succ(v(2)).expr(),
                        step.clone().apps([v(self.edges.len() as u32 + 4), v(1)]),
                    ]),
                ),
            ),
        );
        ctx.extend([pi(Nat.expr(), predicate()), closed]);
        let close = |types: &[Expr], mut ty: Expr, mut proof: Expr| {
            for arg in types.iter().rev() {
                ty = pi(arg.clone(), ty);
                proof = lam(arg.clone(), proof);
            }
            (ty, proof)
        };
        // Keep ElimNat in scope. Abstracting it over the fetch
        // equalities and applying it again would duplicate the full
        // binder spine and exceed K1's depth limit on long prologues.
        let ih = up(&trace.induction()?, 7);
        // n-1, memory, p, q, a, b, initial proof
        ctx.extend([
            Nat.expr(),
            mem(),
            Nat.expr(),
            Nat.expr(),
            Nat.expr(),
            Nat.expr(),
        ]);
        let f = self.initial(Succ(v(5)).expr());
        ctx.push(v(7).apps([lit(0), f.at(lit(0))]));
        let (ty, target, body) = trace.entry(ih, f.lift(1))?;
        let mut tail = ctx[self.edges.len() + 3..].to_vec();
        tail[1] = pi(
            Nat.expr(),
            pi(
                cpu(),
                pi(
                    v(2).apps([v(1), v(0)]),
                    v(3).apps([Succ(v(2)).expr(), step.apps([fetch, v(1)])]),
                ),
            ),
        );
        let target = close(&tail, target, lit(0)).0;
        let (ty, body) = close(&ctx, ty, body);
        let theorem = book
            .define(Some(ty), body)
            .map_err(|e| format!("{:?} entry and loop: {e}", self.k))?;
        let path = book.define(Some(target), theorem.apps(inputs))?;
        let source = trace.bridge(book, &tail, path.clone(), snapshot.ok_or("missing snapshot")?)
            .map_err(|e| format!("{:?} bridge: {e}", self.k))?;
        book.both(path, source)
    }
}

struct Trace<'a> {
    code: &'a Program<'a>,
    counter: Counter,
    fold: Expr,
}
impl Trace<'_> {
    // Generalize the whole register file, memory, and elapsed time.
    // The only constraint on incoming data is the distance to the limit.
    fn args(&self, d: u32, n: Expr) -> [Expr; 4] {
        let f = Frame::open(v(1));
        let distance = equal(
            self.counter
                .end(f.r[self.counter.cursor].clone(), Succ(up(&n, 2)).expr()),
            f.r[self.counter.limit].clone(),
        );
        let pre = v(d + 4).apps([v(1), Frame::open(v(2)).at(self.code.pc(self.code.head()))]);
        [payload(), Nat.expr(), distance, pre]
    }
    fn invariant(&self, d: u32, n: Expr) -> Expr {
        let out = self
            .fold
            .apps(self.code.memory(d + 4))
            .apps([up(&n, 4), v(3), v(2)]);
        self.args(d, n)
            .into_iter()
            .rev()
            .fold(self.code.post(d + 4, out), |b, arg| pi(arg, b))
    }
    fn induction(&self) -> Check<Expr> {
        let base = self.trip(false)?;
        let arm = fun(lam(self.invariant(1, v(0)), self.trip(true)?));
        Ok(fun(ElimNat(
            fun(self.invariant(2, v(0))),
            up(&base, 1),
            up(&arm, 1),
            v(0),
        )
        .expr()))
    }
    fn trip(&self, more: bool) -> Check<Expr> {
        let c = self.code;
        let d = if more { 6 } else { 4 };
        let n = if more { Succ(v(5)).expr() } else { lit(0) };
        let frame = Frame::open(v(3));
        let (distance, flag) = self
            .counter
            .trip(frame.r[self.counter.cursor].clone(), n, v(1));
        let path = Path {
            frame,
            t: v(2),
            proof: v(0),
        };
        let result = if c.search() {
            let checked = c.walk(d, c.head()..c.stop, path)?;
            self.split(d, more, checked, distance, flag)?
        } else {
            let path = c.walk(d, c.start..c.stop, path)?;
            self.finish(d, more, path, distance, flag)?
        };
        let n = if more { Succ(v(1)).expr() } else { lit(0) };
        Ok(self
            .args(d - 4, n)
            .into_iter()
            .rev()
            .fold(result, |b, arg| lam(arg, b)))
    }
    fn finish(
        &self,
        d: u32,
        more: bool,
        mut path: Path,
        distance: Expr,
        flag: Expr,
    ) -> Check<Expr> {
        let c = self.code;
        let pc = choose(v(0), c.pc(c.done().start), c.pc(c.head()));
        let at = Pair(cpu(), pc, up(&path.frame.pack(), 1)).expr();
        let goal = v(d + 2).apps([up(&path.t, 1), at]);
        path.proof = transport(path.frame.r[ZF].clone(), flag, goal, path.proof);
        if more {
            Ok(v(d - 2).apps([path.frame.pack(), path.t, distance, path.proof]))
        } else {
            Ok(c.walk(d, c.done(), path)?.proof)
        }
    }

    // Split on the actual ZF after loading the current element(s).
    // Each case receives reachability at its own branch destination.
    fn split(&self, d: u32, more: bool, path: Path, distance: Expr, flag: Expr) -> Check<Expr> {
        let c = self.code;
        let state = |pc| v(d + 1).apps([path.t.clone(), path.frame.at(pc)]);
        let resume = || Path {
            frame: path.frame.lift(1),
            t: up(&path.t, 1),
            proof: v(0),
        };
        let early = c.walk(d + 1, c.exit(), resume())?;
        let stop = c.answer(early.t, early.frame.pack());
        let exit = lam(state(c.pc(c.stop)), early.proof);
        let advanced = c.walk(d + 1, c.start..c.head(), resume())?;
        let s = advanced.frame.pack();
        let t = advanced.t.clone();
        let keep = if more {
            self.fold.apps(c.memory(d + 1)).apps([v(6), s, t])
        } else {
            c.answer(Succ(t).expr(), s)
        };
        let proof = self.finish(d + 1, more, advanced, up(&distance, 1), up(&flag, 1))?;
        let cont = lam(state(c.pc(c.start)), proof);
        let (no, yes, a, b) = if c.k == FindZero {
            (cont, exit, c.stop, c.start)
        } else {
            (exit, cont, c.start, c.stop)
        };
        let pc = choose(v(0), c.pc(a), c.pc(b));
        let pre = v(d + 2).apps([up(&path.t, 1), path.frame.lift(1).at(pc)]);
        let post = c.post(d + 1, c.select(v(0), keep, stop));
        let motive = fun(pi(pre, up(&post, 1)));
        let arm = fun(lam(up(&motive, 1).app(v(0)), up(&yes, 2)));
        Ok(ElimNat(motive, no, arm, path.frame.r[ZF].clone())
            .expr()
            .app(path.proof))
    }
    // SHR computes the number of swaps. Split on this value, keeping
    // its equality with the actual CX for the indexed end pointer.
    fn reverse(&self, ih: Expr, path: Path) -> Check<(Expr, Expr, Expr)> {
        let c = self.code;
        let h = path.frame.r[CX].clone();
        let s = path.frame.pack();
        let t = path.t.clone();
        let result = |memory: [Expr; 2], x, lift| {
            let (s, t) = (up(&s, lift), up(&t, lift));
            let zero = c.answer(Succ(t.clone()).expr(), s.clone());
            let next = up(&self.fold.apps(memory), 2).apps([v(1), up(&s, 2), up(&t, 2)]);
            ElimNat(
                fun(c.observation()),
                zero,
                fun(lam(c.observation(), next)),
                x,
            )
            .expr()
        };
        let out = result(c.memory(7), h.clone(), 0);
        let actual = result([c.read.clone(), c.write.clone()], h.clone(), 0);
        let exit = c.stop + 1;
        let pc = choose(compare(v(0), lit(0), true), c.pc(exit), c.pc(c.start));
        let pre = v(9).apps([up(&t, 1), path.frame.lift(1).at(pc)]);
        let post = c.post(8, result(c.memory(8), v(0), 1));
        let pred = |pc| v(8).apps([t.clone(), path.frame.at(pc)]);
        let motive = fun(pi(equal(v(0), up(&h, 1)), pi(up(&pre, 1), up(&post, 2))));
        let zero = c.walk(
            9,
            exit..exit + 1,
            Path {
                frame: path.frame.lift(2),
                t: up(&t, 2),
                proof: v(0),
            },
        )?;
        let base = lam(
            equal(lit(0), h.clone()),
            lam(up(&pred(c.pc(exit)), 1), zero.proof),
        );
        // predecessor, recursive proof, equality, incoming path
        let n = Succ(v(3)).expr();
        let end = indexed(v(8), n.clone());
        let distance = transport(
            n,
            v(1),
            equal(up(&end, 1), indexed(v(9), v(0))),
            Refl(Nat.expr(), end).expr(),
        );
        let enter = up(&ih, 4).apps([v(3), up(&s, 4), up(&t, 4), distance, v(0)]);
        let arm = fun(lam(
            up(&motive, 1).app(v(0)),
            lam(
                equal(Succ(v(1)).expr(), up(&h, 2)),
                lam(up(&pred(c.pc(c.start)), 3), enter),
            ),
        ));
        let proof = ElimNat(motive, base, arm, h.clone())
            .expr()
            .apps([Refl(Nat.expr(), h).expr(), path.proof]);
        Ok((c.post(7, out), c.post(7, actual), proof))
    }
    fn entry(&self, ih: Expr, frame: Frame) -> Check<(Expr, Expr, Expr)> {
        let c = self.code;
        let last = match c.k {
            FindZero => 13,
            MemcmpU64 => 24,
            _ => c.start,
        };
        let mut path = c.walk(
            7,
            0..last,
            Path {
                frame,
                t: lit(0),
                proof: v(0),
            },
        )?;
        let n = Succ(v(6)).expr();
        if c.k == ReverseInplace {
            return self.reverse(ih, path);
        }
        if c.k == MemcmpU64 {
            let pc = choose(v(0), c.pc(c.head()), c.pc(last));
            let goal = v(9).apps([up(&path.t, 1), path.frame.lift(1).at(pc)]);
            path.proof = transport(
                path.frame.r[ZF].clone(),
                self.counter.test.apps([n.clone(), lit(0)]),
                goal,
                path.proof,
            );
        }
        let distance = if self.counter.cursor == DI {
            Refl(Nat.expr(), indexed(v(4), n)).expr()
        } else {
            self.counter.initial.app(n)
        };
        let s = path.frame.pack();
        let post = c.post(
            7,
            self.fold
                .apps(c.memory(7))
                .apps([v(6), s.clone(), path.t.clone()]),
        );
        let target = c.post(
            7,
            self.fold.apps([
                c.read.clone(),
                c.write.clone(),
                v(6),
                s.clone(),
                path.t.clone(),
            ]),
        );
        Ok((
            post,
            target,
            ih.apps([v(6), s, path.t, distance, path.proof]),
        ))
    }
}
