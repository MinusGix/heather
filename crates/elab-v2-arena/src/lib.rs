#![forbid(unsafe_code)]
//! Declaration-local, monomorphic elaboration experiment.
mod bridge;
mod solve;
use heather_k1::{self as k, Decl};
use heather_syntax_v2::{
    self as s, Binary, Expr as X, ExprId as Index, Item, Mode, Pattern, SymId,
};
use solve::{Arena, ExprId as E, Node::*};
use std::collections::HashMap;

type Result<T> = std::result::Result<T, &'static str>;
fn ensure(ok: bool, error: &'static str) -> Result<()> {
    if ok { Ok(()) } else { Err(error) }
}

#[derive(Default)]
pub struct Module {
    env: k::Env,
    names: HashMap<String, (u32, Vec<Mode>)>,
}
impl Module {
    pub fn env(&self) -> &k::Env {
        &self.env
    }
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, mut accept: impl FnMut(Decl)) -> Result<()> {
        ensure(ast.errors.is_empty(), "parse error")?;
        let mut arena = Arena::default();
        let mut ctx = vec![];
        let mut memo = vec![];
        for &root in &ast.roots {
            arena.reset();
            ctx.clear();
            memo.clear();
            let item = &ast[root].kind.item;
            let (h, t, b) = match item {
                Item::Fn(h, t, b) | Item::Theorem(h, t, b) => (h, *t, Some(*b)),
                Item::Axiom(h, t) => (h, *t, None),
                _ => return Err("unsupported declaration"),
            };
            let name = ast[h.name.kind];
            ensure(!self.names.contains_key(name), "duplicate global")?;
            ensure(
                !ast[root].kind.instance && h.universes.is_empty(),
                "unsupported header",
            )?;
            let mut el = Elab {
                ast,
                module: self,
                a: &mut arena,
                ctx: &mut ctx,
            };
            el.params(&h.params, 0)?;
            let (mut ty, _) = el.ty(t, 0)?;
            let mut body = b.map(|i| el.check(i, ty, 0)).transpose()?;
            for &(_, dom) in ctx.iter().rev() {
                ty = arena.put(Pi(dom, ty))?;
                if let Some(x) = body {
                    body = Some(arena.put(Lam(dom, x))?)
                }
            }
            arena.finish()?;
            let ty = arena.zonk(ty)?;
            let ty = arena.export(ty, &mut memo, 0)?;
            let decl = if let Some(body) = body {
                let body = arena.zonk(body)?;
                Decl::Def {
                    univ_params: 0,
                    ty,
                    body: arena.export(body, &mut memo, 0)?,
                    reducible: matches!(item, Item::Fn(..)),
                }
            } else {
                Decl::Axiom { univ_params: 0, ty }
            };
            let id = self.env.len().try_into().map_err(|_| "global overflow")?;
            self.env
                .add(&decl, 10_000_000)
                .map_err(|_| "K1 rejected declaration")?;
            self.names.insert(
                name.to_owned(),
                (id, h.params.iter().map(|p| p.kind.mode).collect()),
            );
            accept(decl);
        }
        Ok(())
    }
}

struct Elab<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    a: &'b mut Arena,
    ctx: &'b mut Vec<(Option<SymId>, E)>,
}
impl Elab<'_, '_> {
    fn params(&mut self, ps: &[s::Node<s::Param>], d: usize) -> Result<u64> {
        let start = self.ctx.len();
        ensure(start + ps.len() < 64, "telescope too long")?;
        let mut level = 0;
        for p in ps {
            let name = Some(p.kind.name.kind);
            ensure(
                matches!(p.kind.mode, Mode::Explicit | Mode::Implicit)
                    && !self.ctx[start..].iter().any(|x| x.0 == name),
                "bad parameter",
            )?;
            let (a, l) = self.ty(p.kind.ty, d + 1)?;
            self.ctx.push((name, a));
            level = level.max(l);
        }
        Ok(level)
    }
    fn ty(&mut self, i: Index, d: usize) -> Result<(E, u64)> {
        let (x, t) = self.infer(i, d + 1)?;
        let t = self.a.zonk(t)?;
        let Sort(l) = self.a.get(t) else {
            return Err("expected type");
        };
        Ok((x, l))
    }
    fn check(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        match &self.ast[i].kind {
            X::Group(x) => return self.check(*x, t, d + 1),
            X::Block(ss, Some(x)) if ss.is_empty() => return self.check(*x, t, d + 1),
            X::Call(h, args) if args.is_empty() && self.name(*h) == Some("Refl") => {
                let goal = self.a.zonk(t)?;
                let Id(a, x, _) = self.a.get(goal) else {
                    return Err("expected equality");
                };
                // K1 decides endpoint conversion, including transparent global unfolding.
                return self.a.put(Refl(a, x));
            }
            X::Match(x, n, None, arms) if n.is_empty() => return self.nat_case(*x, arms, t, d + 1),
            _ => (),
        }
        let (x, u) = self.infer(i, d + 1)?;
        self.a.unify(u, t)?;
        Ok(x)
    }

    fn nat_case(&mut self, x: Index, arms: &[s::Node<s::Arm>], t: E, d: usize) -> Result<E> {
        let nat = self.a.put(Nat)?;
        let x = self.check(x, nat, d)?;
        let [z, s] = arms else {
            return Err("expected two arms");
        };
        let Pattern::Path(zp, None) = &self.ast[z.kind.pat].kind else {
            return Err("expected Zero");
        };
        let Pattern::Path(sp, Some(ps)) = &self.ast[s.kind.pat].kind else {
            return Err("expected Succ");
        };
        ensure(
            zp.len() == 1
                && self.ast[zp[0].kind] == "Zero"
                && sp.len() == 1
                && self.ast[sp[0].kind] == "Succ"
                && ps.len() == 1
                && z.kind.ih.is_none()
                && s.kind.ih.is_none(),
            "bad Nat arms",
        )?;
        let Pattern::Path(p, None) = &self.ast[ps[0]].kind else {
            return Err("expected binder");
        };
        ensure(p.len() == 1, "expected binder")?;
        let base = self.check(z.kind.body, t, d)?;
        let lifted = self.a.shift(t, 1)?;
        let motive = self.a.put(Lam(nat, lifted))?;
        let k = self.a.put(Var(0))?;
        let ih = self.a.put(App(motive, k))?;
        self.ctx.push((Some(p[0].kind), nat));
        self.ctx.push((None, ih));
        let goal = self.a.shift(t, 2)?;
        let step = self.check(s.kind.body, goal, d)?;
        self.ctx.truncate(self.ctx.len() - 2);
        let step = self.a.put(Lam(ih, step))?;
        let step = self.a.put(Lam(nat, step))?;
        self.a.put(Elim(motive, base, step, x))
    }
    fn infer(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.a.tick(d)?;
        let d = d + 1;
        let (x, t) = match &self.ast[i].kind {
            X::Group(x) => return self.infer(*x, d),
            X::Block(ss, Some(x)) if ss.is_empty() => return self.infer(*x, d),
            X::Sort(None) => (Sort(0), Sort(1)),
            X::Nat(n) => (Lit(self.ast[*n].parse().map_err(|_| "bad natural")?), Nat),
            X::Binary(Binary::Arrow, a, b) => {
                let (a, l) = self.ty(*a, d)?;
                let (b, r) = self.ty(*b, d)?;
                (Pi(a, self.a.shift(b, 1)?), Sort(l.max(r)))
            }
            X::Binary(Binary::Eq, a, b) => {
                let (a, t) = self.infer(*a, d)?;
                let b = self.check(*b, t, d)?;
                (Id(t, a, b), Sort(0))
            }
            X::Lambda(ps, b) => {
                let n = self.ctx.len();
                self.params(ps, d)?;
                let (mut x, mut t) = self.infer(*b, d)?;
                for &(_, a) in self.ctx[n..].iter().rev() {
                    x = self.a.put(Lam(a, x))?;
                    t = self.a.put(Pi(a, t))?;
                }
                self.ctx.truncate(n);
                return Ok((x, t));
            }
            X::Path(_) => return self.call(i, &[], d),
            X::Call(h, args) => return self.call(*h, args, d),
            _ => return Err("unsupported expression"),
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
    fn name(&self, i: Index) -> Option<&str> {
        if let X::Path(p) = &self.ast[i].kind
            && p.len() == 1
        {
            Some(self.ast[p[0].kind])
        } else {
            None
        }
    }
    fn call(&mut self, h: Index, args: &[s::Node<s::Arg>], d: usize) -> Result<(E, E)> {
        ensure(
            args.iter().all(|a| a.kind.name.is_none()),
            "positional arguments only",
        )?;
        let (mut x, mut t, modes) = if let X::Path(p) = &self.ast[h].kind {
            let name = self.name(h).ok_or("expected simple path")?;
            let sym = p[0].kind;
            if let Some((i, &(_, a))) = self
                .ctx
                .iter()
                .rev()
                .enumerate()
                .find(|(_, p)| p.0 == Some(sym))
            {
                (
                    self.a.put(Var(i as u32))?,
                    self.a.shift(a, i as u32 + 1)?,
                    &[][..],
                )
            } else if let Some((id, modes)) = self.module.names.get(name) {
                let ty = &self.module.env.decl(*id).map_err(|_| "invalid global")?.ty;
                (
                    self.a.put(Global(*id))?,
                    self.a.import(ty, 0)?,
                    modes.as_slice(),
                )
            } else {
                let (x, t) = match (name, args) {
                    ("Nat", []) => (Nat, Sort(0)),
                    ("Zero", []) => (Zero, Nat),
                    ("Succ", [a]) => {
                        let n = self.a.put(Nat)?;
                        (Succ(self.check(a.kind.value, n, d)?), Nat)
                    }
                    ("Id", [a, b, c]) => {
                        let (a, l) = self.ty(a.kind.value, d)?;
                        (
                            Id(
                                a,
                                self.check(b.kind.value, a, d)?,
                                self.check(c.kind.value, a, d)?,
                            ),
                            Sort(l),
                        )
                    }
                    ("Refl", [a]) => {
                        let (x, t) = self.infer(a.kind.value, d)?;
                        (Refl(t, x), Id(t, x, x))
                    }
                    ("Pi", [a]) => {
                        let X::Lambda(ps, b) = &self.ast[a.kind.value].kind else {
                            return Err("expected family");
                        };
                        let n = self.ctx.len();
                        let l = self.params(ps, d)?;
                        let (mut t, r) = self.ty(*b, d)?;
                        for &(_, a) in self.ctx[n..].iter().rev() {
                            t = self.a.put(Pi(a, t))?;
                        }
                        self.ctx.truncate(n);
                        return Ok((t, self.a.put(Sort(l.max(r)))?));
                    }
                    _ => return Err("unknown primitive or wrong arity"),
                };
                return Ok((self.a.put(x)?, self.a.put(t)?));
            }
        } else {
            let (x, t) = self.infer(h, d)?;
            (x, t, &[][..])
        };
        let mut args = args.iter();
        for mode in modes
            .iter()
            .copied()
            .chain(std::iter::repeat(Mode::Explicit))
        {
            if mode == Mode::Explicit && args.len() == 0 {
                break;
            }
            let head = self.a.zonk(t)?;
            let Pi(a, b) = self.a.get(head) else {
                return Err("expected function");
            };
            let arg = if mode == Mode::Implicit {
                self.a.fresh(self.ctx, a)?
            } else {
                self.check(args.next().unwrap().kind.value, a, d)?
            };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(b, arg)?;
        }
        Ok((x, t))
    }
}
