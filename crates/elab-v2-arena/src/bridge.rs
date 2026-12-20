//! Copy only reachable, solved terms to the checked arena.
use super::*;
use k1_arena::{ExprId as K, Tag as T};

impl Arena {
    pub fn import(&mut self, module: &Module, x: K, d: usize) -> Result<E> {
        self.tick(d)?;
        let n = module.db.view(x).ok_or("invalid signature")?;
        let [i, j, l, ..] = n.operands;
        let mut kids = n.children();
        let mut go = || self.import(module, kids.next().unwrap(), d + 1);
        let node = match n.tag {
            T::Var => Var(i),
            T::Const if l == 0 => Global(i),
            T::Const if l == 1 => {
                let level = module.rec_levels.binary_search_by_key(&j, |x| x.0)
                    .map_or(0, |index| module.rec_levels[index].1);
                Rec(i, self.levels.put(k::LevelExpr::constant(level))?)
            }
            // Module seeds these two levels before any checker transaction.
            T::Sort if i < 2 => Sort(i),
            T::Sort => {
                let value = module
                    .levels
                    .binary_search_by_key(&i, |x| x.0)
                    .map_err(|_| "unknown signature level")?;
                Sort(
                    self.levels
                        .put(k::LevelExpr::constant(module.levels[value].1))?,
                )
            }
            T::Empty if i == 0 => Empty,
            T::Unit if i == 0 => Unit,
            T::Triv if i == 0 => Triv,
            T::Squash => Squash(go()?),
            T::UnsquashEmpty => UnsquashEmpty(go()?),
            T::MkSquash => MkSquash(go()?, go()?),
            T::ElimEmpty => ElimEmpty(go()?, go()?),
            T::J => J(go()?, go()?, go()?),
            T::ElimSquash => ElimSquash(go()?, go()?, go()?),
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
        module: &mut Module,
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
                let kids=[$(self.export(module,$kid,memo,d+1)?),*];
                module.db.make(T::$tag,&kids)
            }}
        }
        let db = &mut module.db;
        let y = match node {
            Var(i) => db.var(i),
            Global(i) => db.constant(i, &[]),
            Rec(i, level) => {
                let level = self.levels.closed(level)?;
                let l = db.intern_level(&level).map_err(|_| "level")?;
                let rec = db.constant(i, &[l]).map_err(|_| "arena overflow")?;
                // Non-interning arena argument offsets increase on each
                // allocation. Record only nonzero levels for re-import.
                if level.floor() != 0 {
                    module.rec_levels.push((db.view(rec).unwrap().operands[1], level.floor()));
                }
                Ok(rec)
            }
            Sort(i) => {
                let value = self.levels.closed(i)?;
                let l = db.intern_level(&value).map_err(|_| "level")?;
                let sort = db.at_level(T::Sort, l).map_err(|_| "arena overflow")?;
                // Levels remain interned even though Sort nodes do not.
                if value.floor() > 1 {
                    let id = db.view(sort).unwrap().operands[0];
                    if module.levels.last().is_none_or(|&(last, _)| last < id) {
                        module.levels.push((id, value.floor()));
                    }
                }
                Ok(sort)
            }
            Empty => {
                let l = db.intern_level(&k::LevelExpr::zero()).map_err(|_| "level")?;
                db.at_level(T::Empty, l)
            },
            Unit => {
                let l = db.intern_level(&k::LevelExpr::zero()).map_err(|_| "level")?;
                db.at_level(T::Unit, l)
            },
            Triv => {
                let l = db.intern_level(&k::LevelExpr::zero()).map_err(|_| "level")?;
                db.at_level(T::Triv, l)
            },
            Squash(a) => make!(Squash, a),
            UnsquashEmpty(a) => make!(UnsquashEmpty, a),
            MkSquash(a, b) => make!(MkSquash, a, b),
            ElimEmpty(a, b) => make!(ElimEmpty, a, b),
            J(a, b, c) => make!(J, a, b, c),
            ElimSquash(a, b, c) => make!(ElimSquash, a, b, c),
            Nat => Ok(module.nat),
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

#[test]
fn repeated_rejections_keep_inputs_flat_and_slots_dense() {
    use heather_syntax_v2::parse_file;
    let mut m = Module::default();
    m.extend_with(&parse_file("axiom seed: Nat;"), drop).unwrap();
    let nodes = m.arena().nodes().to_vec();
    let nat = m.arena().decl_type(0).unwrap();
    for i in 1..=500 {
        let bad = format!("theorem v{i}(A: Sort({})): 0 == {i} = Refl();", i + 2);
        let result = m.extend_with(&parse_file(&bad), |_| panic!());
        assert_eq!(result, Err("K1 rejected declaration"));
        assert!(m.levels.is_empty());
        assert!(m.arena().decl_type(i).is_err());
        let good = format!("axiom v{i}: Nat;");
        m.extend_with(&parse_file(&good), drop).unwrap();
        assert_eq!(m.len(), i as usize + 1);
        assert_eq!(m.arena().decl_type(i).unwrap(), nat);
        assert_eq!(m.arena().nodes(), nodes);
    }
}

#[test]
fn repeated_sorts_keep_level_lookup_ordered() {
    let mut m = Module::default();
    let ast = s::parse_file("axiom A: Sort(7); axiom B: Sort(3); axiom C: Sort(7);
        fn reuse -> Sort(3) { B }");
    m.extend_with(&ast, drop).unwrap();
    assert_eq!(m.levels.len(), 2);
    assert!(m.levels[0].0 < m.levels[1].0);
}
