//! A domain D describes the word addresses still untouched by stores.
//! The caller supplies only address inequalities. No memory agreement is
//! required at entry: every word there agrees by reflexivity.
use super::*;

fn domain() -> Expr { pi(Nat.expr(), Sort(L::zero()).expr()) }
fn all() -> Expr { fun(unit()) }
fn both(a: Expr, b: Expr) -> Expr { Sigma(a, up(&b, 1)).expr() }

// Compare each byte of a load with each byte of a store. Replacing
// this matrix by zero in the masked load removes all eight updates.
fn disjoint(book: &mut Book, c: &Program<'_>) -> Check<(Expr, Expr)> {
    let flags = tuple_type(64);
    let mut bits = Vec::new();
    for i in 0..8 {
        for j in 0..8 {
            bits.push(compare(add(v(0), lit(i)), add(v(1), lit(j)), true));
        }
    }
    let mask = book.define(None, fun(fun(tuple(&bits))))?;
    let zero = book.define(None, tuple(&vec![lit(0); 64]))?;
    let apart = book.define(None, fun(fun(eq(flags.clone(), mask.apps([v(1), v(0)]), zero))))?;
    let div = bytes::division(book)?;
    // m value load flags
    let mut word = lit(0);
    for i in (0..8).rev() {
        let mut byte = v(3).app(add(v(1), lit(i)));
        let mut w = v(2);
        for j in 0..8 {
            let qr = div.app(w);
            byte = choose(component(v(0), i as usize * 8 + j, 64), snd(qr.clone()), byte);
            w = fst(qr);
        }
        word = if i == 7 { byte } else { add(byte, product(lit(256), word)) };
    }
    let masked = book.define(None, lam(mem(), fun(fun(lam(flags.clone(), word)))))?;
    // m store value load separation
    let ctx = [mem(), Nat.expr(), Nat.expr(), Nat.expr(), apart.apps([v(2), v(0)])];
    let before = c.read.apps([c.write.apps([v(4), v(3), v(2)]), v(1)]);
    let after = c.read.apps([v(4), v(1)]);
    let family = lam(flags.clone(), lam(
        eq(flags, mask.apps([v(4), v(2)]), v(0)),
        equal(up(&before, 2), masked.apps([v(6), v(4), v(3), v(1)])),
    ));
    let body = J(family, Refl(Nat.expr(), before.clone()).expr(), v(0)).expr();
    let law = define(book, &ctx, equal(before, after), body)?;
    Ok((apart, law))
}

pub(super) struct Separation {
    k: Kernel,
    read: Expr,
    write: Expr,
    apart: Expr,
    pub(super) law: Expr,
    safe: Expr,
}

impl Separation {
    pub fn new(book: &mut Book, c: &Program<'_>) -> Check<Self> {
        let (apart, law) = disjoint(book, c).map_err(|e| format!("disjoint: {e}"))?;
        let mut sep = Self { k: c.k, read: c.read.clone(), write: c.write.clone(), apart, law, safe: lit(0) };
        // fuel, pred, ih, D, x, y, i. Only cursors and addresses are
        // threaded through the separation premise, never loaded values.
        let ctx = [domain(), Nat.expr(), Nat.expr(), Nat.expr()];
        if matches!(c.k, FillU64 | ZeroU64) {
            sep.safe = book.define(None, fun(bind(&ctx, unit(), false)))?;
            return Ok(sep);
        }
        let ty = bind(&ctx, Sort(L::zero()).expr(), true);
        let (x, y, i) = (v(2), v(1), v(0));
        let (loads, stores, next) = sep.addresses(x, y, i);
        let mut d = v(3);
        for addr in stores { d = sep.remove(d, addr); }
        let mut step = v(4).app(d).apps(next);
        for addr in loads.into_iter().rev() { step = both(v(3).app(addr), step); }
        let arm = fun(lam(ty.clone(), bind(&ctx, step, false)));
        let base = bind(&ctx, unit(), false);
        sep.safe = book.define(None, fun(ElimNat(fun(ty), base, arm, v(0)).expr()))?;
        Ok(sep)
    }

    fn addresses(&self, x: Expr, y: Expr, i: Expr) -> (Vec<Expr>, Vec<Expr>, [Expr; 3]) {
        match self.k {
            CopySlice | AxpyInplace => {
                let dst = indexed(y.clone(), i.clone());
                let mut loads = vec![indexed(x.clone(), i.clone())];
                if self.k == AxpyInplace { loads.push(dst.clone()); }
                (loads, vec![dst], [x, y, succ(i)])
            }
            ReverseInplace => {
                let right = minus(y.clone(), 8);
                (vec![y, x.clone()], vec![x.clone(), add(right.clone(), lit(8))], [add(x, lit(8)), right, lit(0)])
            }
            _ => {
                let loads = if matches!(self.k, FillU64 | ZeroU64) { vec![] } else { vec![x.clone()] };
                (loads, vec![x.clone()], [add(x, lit(8)), lit(0), lit(0)])
            }
        }
    }
    fn cursors(&self, r: &File) -> [Expr; 3] {
        match self.k {
            CopySlice => [r[DX].clone(), r[DI].clone(), r[AX].clone()],
            AxpyInplace => [r[R9].clone(), r[CX].clone(), r[DX].clone()],
            ReverseInplace => [r[DI].clone(), r[DX].clone(), lit(0)],
            _ => [r[DI].clone(), lit(0), lit(0)],
        }
    }
    fn remove(&self, d: Expr, a: Expr) -> Expr {
        fun(both(up(&d, 1).app(v(0)), self.apart.apps([up(&a, 1), v(0)])))
    }
    pub fn initial(&self, n: Expr, f: &Frame) -> Expr {
        self.safe.apps([n, all()]).apps(self.cursors(&f.r))
    }
    pub fn start(&self, m: Expr) -> Vec<Expr> {
        vec![all(), fun(lam(unit(), Refl(Nat.expr(), self.read.apps([up(&m, 2), v(1)])).expr()))]
    }
    pub fn args(&self, n: Expr) -> Vec<Expr> {
        // P m s t D agreement safety
        let agree = fun_type(v(0), self.read.clone(), snd(v(2)), v(3));
        let safe = self.safe.apps([succ(up(&n, 2)), v(1)]).apps(self.cursors(&Frame::open(v(3)).r));
        vec![domain(), agree, safe]
    }
    pub fn advance(&self, next: &Frame) -> Vec<Expr> {
        // P m s t D agreement safety h
        let mut d = v(3);
        let mut agree = v(2);
        let mut m = snd(v(5));
        let mut writes = vec![(ADDR, DATA)];
        if self.k == ReverseInplace { writes.insert(0, (PREV_ADDR, PREV_DATA)); }
        for (a, w) in writes {
            let addr = next.r[a].clone();
            let value = next.r[w].clone();
            d = self.remove(d, addr.clone());
            let updated = self.write.apps([m.clone(), addr.clone(), value.clone()]);
            let preserved = self.law.apps([up(&m, 2), up(&addr, 2), up(&value, 2), v(1), snd(v(0))]);
            let path = trans(self.read.apps([up(&updated, 2), v(1)]), self.read.apps([up(&m, 2), v(1)]),
                preserved, up(&agree, 2).apps([v(1), fst(v(0))]));
            agree = fun(lam(up(&d, 1).app(v(0)), path));
            m = updated;
        }
        let [x, y, i] = self.cursors(&next.r);
        let tail = self.addresses(x, y, i).0.iter().fold(v(1), |s, _| snd(s));
        vec![d, agree, tail]
    }

    pub fn rewrite(&self, p: &Projection<'_>, more: bool, f: &Frame, t: Expr) -> Check<Expr> {
        let c = p.code();
        let [x, y, i] = self.cursors(&f.r);
        let loads = self.addresses(x, y, i).0;
        let mut h = v(0);
        let mut safe = v(1);
        for (j, addr) in loads.iter().enumerate() {
            let mut new = f.lift(1);
            let pos = std::cell::Cell::new(0);
            for ins in &c.edges[c.start..c.stop] {
                new.r = execute(ins.3, new.r, |a| {
                    let k = pos.replace(pos.get() + 1);
                    if k == j { v(0) } else {
                        self.read.apps([if k < j { v(7) } else { snd(v(6)) }, a])
                    }
                })?;
                if stores(ins.3) {
                    new.m = self.write.apps([new.m, new.r[ADDR].clone(), new.r[DATA].clone()]);
                }
            }
            let goal = if more {
                p.fold(v(10), new.pack(), up(&t, 1)).app(v(8))
            } else {
                for k in c.exit() { c.update(&mut new, k, [self.read.clone(), self.write.clone()])?; }
                c.answer(up(&plus(t.clone(), c.exit().len()), 1), new.pack()).app(v(8))
            };
            h = transport(self.read.apps([f.m.clone(), addr.clone()]), v(2).apps([addr.clone(), fst(safe.clone())]), goal, h);
            safe = snd(safe);
        }
        Ok(h)
    }
}

fn fun_type(d: Expr, read: Expr, out: Expr, m: Expr) -> Expr {
    pi(Nat.expr(), pi(up(&d, 1).app(v(0)), equal(
        read.apps([up(&out, 2), v(1)]), read.apps([up(&m, 2), v(1)]),
    )))
}
