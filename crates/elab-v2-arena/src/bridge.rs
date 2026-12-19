//! K1 expressions exist only at the checked module boundary.
use super::*;
use k::Node as K;

impl Arena {
    pub fn import(&mut self, x: &k::Expr, d: usize) -> Result<E> {
        self.tick(d)?;
        let mut go = |a| self.import(a, d + 1);
        let node = match &**x {
            K::Var(i) => Var(*i),
            K::Const(i, ls) if ls.is_empty() => Global(*i),
            K::Sort(l) if l.const_only() => Sort(l.floor()),
            K::Nat => Nat,
            K::Zero => Zero,
            K::NatLit(i) => Lit(*i),
            K::Succ(a) => Succ(go(a)?),
            K::App(a, b) => App(go(a)?, go(b)?),
            K::Lam(a, b) => Lam(go(a)?, go(b)?),
            K::Pi(a, b) => Pi(go(a)?, go(b)?),
            K::Refl(a, b) => Refl(go(a)?, go(b)?),
            K::Id(a, b, c) => Id(go(a)?, go(b)?, go(c)?),
            K::ElimNat(a, b, c, e) => Elim(go(a)?, go(b)?, go(c)?, go(e)?),
            _ => return Err("unsupported signature"),
        };
        self.put(node)
    }
    pub fn export(&mut self, x: E, memo: &mut Vec<Option<k::Expr>>, d: usize) -> Result<k::Expr> {
        self.tick(d)?;
        let i = x.index();
        if let Some(Some(v)) = memo.get(i) {
            return Ok(v.clone());
        }
        let n = self.get(x);
        let mut go = |a| self.export(a, memo, d + 1);
        let node = match n {
            Var(i) => K::Var(i),
            Global(i) => K::Const(i, vec![]),
            Sort(l) => K::Sort(k::LevelExpr::constant(l)),
            Nat => K::Nat,
            Zero => K::Zero,
            Lit(i) => K::NatLit(i),
            Succ(a) => K::Succ(go(a)?),
            App(a, b) => K::App(go(a)?, go(b)?),
            Lam(a, b) => K::Lam(go(a)?, go(b)?),
            Pi(a, b) => K::Pi(go(a)?, go(b)?),
            Refl(a, b) => K::Refl(go(a)?, go(b)?),
            Id(a, b, c) => K::Id(go(a)?, go(b)?, go(c)?),
            Elim(a, b, c, e) => K::ElimNat(go(a)?, go(b)?, go(c)?, go(e)?),
            Meta(_) => return Err("unresolved meta"),
        };
        let v = node.expr();
        if i >= memo.len() {
            memo.resize(i + 1, None)
        }
        memo[i] = Some(v.clone());
        Ok(v)
    }
}
