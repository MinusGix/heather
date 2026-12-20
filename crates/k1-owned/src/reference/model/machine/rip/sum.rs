//! Exact-length reachability for nonempty seeded sum. The invariant
//! generalizes the processed suffix, incoming flags and elapsed steps.
use super::*;

type Edge<'a> = (usize, Expr, Expr, &'a str);

struct Trace<'a> {
    edges: &'a [Edge<'a>],
    advance: Expr,
    read: Expr,
    collect: Expr,
    finish: Expr,
}

// Ambient context: fetch, its instruction equalities in address order,
// memory, pointer, seed, length-1, predicate, closure, initial proof.
// d counts binders inside this context.
impl Trace<'_> {
    fn word(&self, d: u32, i: Expr) -> Expr {
        self.read.apps([v(d + 6), indexed(v(d + 5), i)])
    }

    fn file(&self, d: u32, n: Expr, ax: Expr, zf: Expr, taken: Expr) -> File {
        let mut r = std::array::from_fn(|_| lit(0));
        r[AX] = ax;
        r[DI] = v(d + 5);
        r[SI] = n;
        r[DX] = indexed(v(d + 5), Succ(v(d + 3)).expr());
        r[NC] = lit(1);
        r[ZF] = zf;
        r[TAKEN] = taken;
        r
    }

    fn head(&self, d: u32, n: Expr) -> File {
        self.file(d, Succ(n).expr(), sum(v(4), v(d + 4)), v(3), v(2))
    }

    fn post(&self, d: u32, n: Expr, suffix: Expr, t: Expr) -> Expr {
        let xs = self
            .collect
            .apps([v(d + 6), v(d + 5), Succ(n.clone()).expr(), suffix]);
        let r = self.file(d, lit(0), sum(xs, v(d + 4)), lit(1), lit(0));
        v(d + 2).apps([
            self.finish.apps([n, t]),
            state(lit(68), tuple(&r), v(d + 6)),
        ])
    }

    // forall suffix ZF taken t, P t (loop (n+1)) -> P (finish n t) (halt ...)
    fn pre(&self, d: u32, n: Expr) -> Expr {
        let r = self.file(
            d + 4,
            Succ(up(&n, 4)).expr(),
            sum(v(3), v(d + 8)),
            v(2),
            v(1),
        );
        v(d + 6).apps([v(0), state(lit(48), tuple(&r), v(d + 10))])
    }
    fn invariant(&self, d: u32, n: Expr) -> Expr {
        let body = pi(
            self.pre(d, n.clone()),
            self.post(d + 5, up(&n, 5), v(4), v(1)),
        );
        pi(list(), (0..3).fold(body, |b, _| pi(Nat.expr(), b)))
    }

    fn walk(&self, d: u32, range: std::ops::Range<usize>, mut r: File, mut t: Expr) -> Check<Expr> {
        let mut path = v(0);
        let count = self.edges.len() as u32;
        for j in range {
            let (pc, h, _, ins) = &self.edges[j];
            let pos = lit(*pc as u64);
            let current = state(pos.clone(), tuple(&r), v(d + 6));
            let next = v(d + 1).apps([t.clone(), current, path]);
            t = Succ(t).expr();
            path = self.advance.apps([
                v(d + 7 + count),
                pos,
                h.clone(),
                v(d + 6 + count - j as u32),
                tuple(&r),
                v(d + 6),
                v(d + 2).app(t.clone()),
                next,
            ]);
            if *ins == "480304f7" {
                r[AX] = add(r[AX].clone(), self.word(d, r[SI].clone()));
            } else {
                r = transition(ins, r)?;
            }
        }
        Ok(path)
    }
}
fn plus(mut t: Expr, n: usize) -> Expr {
    for _ in 0..n {
        t = Succ(t).expr();
    }
    t
}

pub(super) fn positive(
    book: &mut Book,
    edges: &[Edge<'_>],
    step: Expr,
    fetch: Expr,
    advance: Expr,
    read: Expr,
) -> Check<Expr> {
    let f = pi(list(), list());
    let word = read.apps([v(5), indexed(v(4), v(2))]);
    let arm = fun(lam(f.clone(), lam(list(), v(1).app(cell(word, v(0))))));
    let collect = book.define(
        None,
        lam(
            mem(),
            fun(fun(ElimNat(fun(f), lam(list(), v(0)), arm, v(0)).expr())),
        ),
    )?;
    // finish 0 t = t+6 (last trip and RET); finish (n+1) t = finish n (t+5).
    let finish = book.define(
        None,
        fun(ElimNat(
            fun(mem()),
            fun(plus(v(0), 6)),
            fun(lam(mem(), fun(v(1).app(plus(v(0), 5))))),
            v(0),
        )
        .expr()),
    )?;
    let trace = Trace {
        edges,
        advance,
        read,
        collect,
        finish,
    };
    let bind = |body: (Expr, Expr)| lam(list(), fun(fun(fun(lam(body.0, body.1)))));
    let base = trace.walk(5, 12..18, trace.head(5, lit(0)), v(1))?;
    let next = trace.walk(7, 12..17, trace.head(7, Succ(v(6)).expr()), v(1))?;
    let zf = compare(Succ(v(6)).expr(), lit(0), true);
    let ih = v(5).apps([
        cell(trace.word(7, Succ(v(6)).expr()), v(4)),
        zf,
        lit(1),
        plus(v(1), 5),
        next,
    ]);
    let arm = fun(lam(
        trace.invariant(1, v(0)),
        bind((trace.pre(2, Succ(v(1)).expr()), ih)),
    ));
    let induction = ElimNat(
        fun(trace.invariant(1, v(0))),
        bind((trace.pre(0, lit(0)), base)),
        arm,
        v(3),
    )
    .expr();
    let mut r = std::array::from_fn(|_| lit(0));
    r[DI] = v(5);
    r[SI] = Succ(v(3)).expr();
    r[DX] = v(4);
    let entry = trace.walk(0, 0..12, r.clone(), lit(0))?;
    let body = induction.apps([nil(), compare(v(5), lit(0), true), lit(0), lit(12), entry]);
    let post = trace.post(0, v(3), nil(), lit(12));
    r[DI] = v(4);
    r[SI] = Succ(v(2)).expr();
    r[DX] = v(3);
    let init = v(1).apps([lit(0), state(lit(0), tuple(&r), v(5))]);
    let closed = pi(
        Nat.expr(),
        pi(
            cpu(),
            pi(
                v(2).apps([v(1), v(0)]),
                v(3).apps([
                    Succ(v(2)).expr(),
                    step.apps([v(edges.len() as u32 + 8), v(1)]),
                ]),
            ),
        ),
    );
    let mut args = vec![
        mem(),
        Nat.expr(),
        Nat.expr(),
        Nat.expr(),
        pi(Nat.expr(), predicate()),
        closed,
        init,
    ];
    let mut inputs = vec![fetch];
    let mut context = vec![pi(Nat.expr(), handler())];
    for (i, (pc, h, p, _)) in edges.iter().enumerate() {
        context.push(eq(handler(), v(i as u32).app(lit(*pc as u64)), h.clone()));
        inputs.push(p.clone());
    }
    context.append(&mut args);
    let mut ty = post;
    let mut proof = body;
    for arg in context.into_iter().rev() {
        ty = pi(arg.clone(), ty);
        proof = lam(arg, proof);
    }
    let mut theorem = book
        .define(Some(ty), proof)
        .map_err(|e| format!("sum induction: {e}"))?;
    for chunk in inputs.chunks(4) {
        theorem = book.define(None, theorem.apps(chunk.iter().cloned()))?;
    }
    Ok(theorem)
}
