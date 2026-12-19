//! Copy only reachable, solved terms to the checked arena.
use super::*;
use k1_arena::{ExprId as K, Tag as T};

impl Arena {
    pub fn import(&mut self, db: &k1_arena::Arena, x: K, d: usize) -> Result<E> {
        self.tick(d)?;
        let n = db.view(x).ok_or("invalid signature")?;
        let [i, j, l, ..] = n.operands;
        let mut kids = n.children();
        let mut go = || self.import(db, kids.next().unwrap(), d + 1);
        let node = match n.tag {
            T::Var => Var(i),
            T::Const if l == 0 => Global(i),
            // Module seeds these two levels before any checker transaction.
            T::Sort if i < 2 => Sort(i.into()),
            T::Nat => Nat,
            T::Zero => Zero,
            T::NatLit => Lit(i as u64 | ((j as u64) << 32)),
            T::Succ => Succ(go()?),
            T::Pi => Pi(go()?, go()?),
            T::Lam => Lam(go()?, go()?),
            T::App => App(go()?, go()?),
            T::Id => Id(go()?, go()?, go()?),
            T::Refl => Refl(go()?, go()?),
            T::ElimNat => Elim(go()?, go()?, go()?, go()?),
            _ => return Err("unsupported signature"),
        };
        self.put(node)
    }
    pub fn export(
        &mut self,
        db: &mut k1_arena::Arena,
        x: E,
        memo: &mut Vec<Option<K>>,
        d: usize,
    ) -> Result<K> {
        self.tick(d)?;
        let i = x.index();
        if let Some(Some(y)) = memo.get(i) {
            return Ok(*y);
        }
        let node = self.get(x);
        macro_rules! make {
            ($tag:ident $(,$kid:expr)*)=>{{
                let kids=[$(self.export(db,$kid,memo,d+1)?),*];
                db.make(T::$tag,&kids)
            }}
        }
        let y = match node {
            Var(i) => db.var(i),
            Global(i) => db.constant(i, &[]),
            Rec(i) => {
                let l = db
                    .intern_level(&k::LevelExpr::constant(0))
                    .map_err(|_| "level")?;
                db.constant(i, &[l])
            }
            Sort(i) => {
                let l = db
                    .intern_level(&k::LevelExpr::constant(i))
                    .map_err(|_| "level")?;
                db.at_level(T::Sort, l)
            }
            Nat => make!(Nat),
            Zero => make!(Zero),
            Lit(i) => db.literal(i),
            Succ(a) => make!(Succ, a),
            App(a, b) => make!(App, a, b),
            Pi(a, b) => make!(Pi, a, b),
            Lam(a, b) => make!(Lam, a, b),
            Refl(a, b) => make!(Refl, a, b),
            Id(a, b, c) => make!(Id, a, b, c),
            Elim(a, b, c, e) => make!(ElimNat, a, b, c, e),
            Meta(_) => return Err("unresolved meta"),
        }
        .map_err(|_| "arena overflow")?;
        if memo.len() <= i {
            memo.resize(i + 1, None)
        }
        memo[i] = Some(y);
        Ok(y)
    }
}
