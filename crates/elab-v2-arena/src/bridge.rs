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
            Rec(i) => {
                let l = db
                    .intern_level(&k::LevelExpr::constant(0))
                    .map_err(|_| "level")?;
                db.constant(i, &[l])
            }
            Sort(i) => {
                let value = self.levels.closed(i)?;
                let l = db.intern_level(&value).map_err(|_| "level")?;
                let before = db.nodes().len();
                let result = db.at_level(T::Sort, l);
                if value.floor() > 1 && db.nodes().len() > before {
                    module
                        .levels
                        .push((db.nodes()[before].operands[0], value.floor(), before));
                }
                result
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

pub(super) enum Entry {
    Term(Decl),
    Block(Box<IndBlock>),
    Coind(Box<CoIndDecl>),
}
impl Module {
    pub(super) fn record(&mut self, end: u32, entry: Entry, count: u32) {
        self.journal.push((end, entry));
        self.committed = self.db.nodes().len();
        self.count = count as usize;
    }
    // K1 checkpoints after input construction. On failure replay only the
    // committed inputs in allocation order. Each check regenerates its own
    // signatures and shared Nat nodes before the next batch of inputs.
    #[cold]
    pub(super) fn restore(&mut self) {
        let mut db = Self::default().db;
        self.levels.retain(|x| x.2 < self.committed);
        let mut levels = self.levels.iter();
        for (end, entry) in &self.journal {
            for n in &self.db.nodes()[db.nodes().len()..*end as usize] {
                let [i, j, l, _] = n.operands;
                match n.tag {
                    T::Var => db.var(i),
                    T::NatLit => db.literal(i as u64 | ((j as u64) << 32)),
                    T::Const if l == 0 => db.constant(i, &[]),
                    T::Const => {
                        let z = db.intern_level(&k::LevelExpr::zero()).unwrap();
                        db.constant(i, &[z])
                    }
                    T::Sort => {
                        let value = if i < 2 {
                            i as u64
                        } else {
                            levels.next().unwrap().1
                        };
                        let level = db.intern_level(&k::LevelExpr::constant(value)).unwrap();
                        db.at_level(T::Sort, level)
                    }
                    tag => db.make(tag, &n.children().collect::<Vec<_>>()),
                }
                .expect("committed input");
            }
            match entry {
                Entry::Term(d) => {
                    db.add(0, *d, GAS).unwrap();
                }
                Entry::Block(b) => {
                    db.add_ind(b, GAS).unwrap();
                }
                Entry::Coind(b) => {
                    db.add_coind(b, GAS).unwrap();
                }
            }
        }
        assert_eq!(db.nodes(), &self.db.nodes()[..self.committed]);
        self.db = db;
    }
}
