use super::*;

impl Elab<'_, '_> {
    #[inline(never)]
    pub(super) fn primitive(&mut self, name: &str, args: &[s::Node<s::Arg>], d: usize) -> Result<(E, E)> {
        let (x, t) = match (name, args) {
            ("Type", []) => (Sort(0), Sort(1)),
            ("Unit", []) => (Unit, Sort(0)),
            ("Triv", []) => (Triv, Unit),
            ("Empty", []) => (Empty, Sort(0)),
            ("Squash", [a]) => {
                let (ty, level) = self.ty(a.kind.value, d)?;
                (Squash(ty), Sort(level))
            }
            ("MkSquash", [a]) => {
                let (x, ty) = self.infer(a.kind.value, d)?;
                (MkSquash(ty, x), Squash(ty))
            }
            ("UnsquashEmpty", [a]) => {
                let empty = self.a.put(Empty)?;
                let ty = self.a.put(Squash(empty))?;
                (UnsquashEmpty(self.check(a.kind.value, ty, d)?), Empty)
            }
            ("J", [m, b, p]) | ("j", [p, m, b]) => {
                let (p, t) = self.infer(p.kind.value, d)?;
                let t = self.a.whnf(self.module, t, d)?;
                let Id(a, x, y) = self.a.get(t) else { return Err("expected Id proof") };
                let dom = self.a.shift(a, 1)?;
                let lhs = self.a.shift(x, 1)?;
                let var = self.a.put(Var(0))?;
                let path = self.a.put(Id(dom, lhs, var))?;
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let cod = self.a.put(Pi(path, sort))?;
                let family = self.a.put(Pi(a, cod))?;
                let m = self.check(m.kind.value, family, d)?;
                let refl = self.a.put(Refl(a, x))?;
                let base = self.a.apply(m, &[x, refl])?;
                let b = self.check(b.kind.value, base, d)?;
                return Ok((self.a.put(J(m, b, p))?, self.a.apply(m, &[y, p])?));
            }
            ("ElimEmpty", [m, p]) => {
                let empty = self.a.put(Empty)?;
                let p = self.check(p.kind.value, empty, d)?;
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let family = self.a.put(Pi(empty, sort))?;
                let m = self.check(m.kind.value, family, d)?;
                (ElimEmpty(m, p), App(m, p))
            }
            ("ElimSquash", [m, b, p]) => {
                let (p, t) = self.infer(p.kind.value, d)?;
                let t = self.a.whnf(self.module, t, d)?;
                let Squash(a) = self.a.get(t) else { return Err("expected Squash") };
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let family = self.a.put(Pi(t, sort))?;
                let m = self.check(m.kind.value, family, d)?;
                let var = self.a.put(Var(0))?;
                let dom = self.a.shift(a, 1)?;
                let packed = self.a.put(MkSquash(dom, var))?;
                let lifted = self.a.shift(m, 1)?;
                let out = self.a.put(App(lifted, packed))?;
                let out = self.a.put(Squash(out))?;
                let step = self.a.put(Pi(a, out))?;
                let b = self.check(b.kind.value, step, d)?;
                (ElimSquash(m, b, p), Squash(self.a.put(App(m, p))?))
            }
            ("Concat", _) => return Err("define Concat in scope to use ++"),
            ("Not", _) => return Err("define Not in scope to use ¬"),
            ("AnonCtor", _) => return Err("define AnonCtor in scope to use ⟨…⟩"),
            ("Same", _) => return Err("define Same in scope to use ≈"),
            ("Vec", _) => return Err("define Vec in scope to use [T; n]"),
            ("Nat", []) => (Nat, Sort(0)),
            ("Zero", []) => (Zero, Nat),
            ("Succ", [a]) => {
                let n = self.a.put(Nat)?;
                (Succ(self.check(a.kind.value, n, d)?), Nat)
            }
            ("Id", [a, b, c]) => {
                return self.identity(Some(a.kind.value), b.kind.value, c.kind.value, d);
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
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                let level = self.a.levels.max(l, r)?;
                return Ok((t, self.a.put(Sort(level))?));
            }
            _ => return Err("unknown primitive or wrong arity"),
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
}
