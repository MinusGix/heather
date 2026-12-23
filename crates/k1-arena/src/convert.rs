use super::*;
use k1::{Expr, LevelExpr, Node as K};

impl Arena {
    pub fn intern_level(&mut self, l: &LevelExpr) -> Result<LevelId> {
        let mut h = k1::hash::Fixed::default();
        l.hash(&mut h);
        let mut key = h.finish();
        while let Some(&id) = self.level_ids.get(&key) {
            if &self.levels[id.0 as usize] == l {
                return Ok(id);
            }
            key = key.wrapping_add(1);
        }
        let id = LevelId(growth(self.levels.len(), 1)?);
        self.offsets = self
            .offsets
            .checked_add(word(l.offsets().len())?)
            .ok_or(Error::Overflow)?;
        self.levels.push(l.clone());
        self.level_ids.insert(key, id);
        if let Some(log) = &mut self.undo {
            log.push(Probe::Level(key));
        }
        Ok(id)
    }
    // Retain canonical K1 levels so reconstruction takes one linear copy.
    pub(super) fn level_ref(&self, id: u32, fuel: &mut Fuel) -> Result<&LevelExpr> {
        let l = &self.levels[id as usize];
        fuel.charge(l.offsets().len())?;
        Ok(l)
    }
}

// Keep both conversion directions and child order together.
macro_rules! conversions {
    ($($simple:ident),* ; $($tag:ident($($v:ident),+)),*) => {
        impl Arena {
            /// Preserve Arc sharing even with interning disabled.
            pub fn import(&mut self, root: &Expr) -> Result<ExprId> { self.import_at(root, &mut Ok) }

            /// Import a term whose constants have other slots here.
            pub fn import_at(&mut self, root: &Expr, slot: &mut dyn FnMut(u32) -> Result<u32>) -> Result<ExprId> {
                let mut ids = HashMap::<*const K, ExprId>::default();
                let mut stack = vec![root];
                while let Some(&e) = stack.last() {
                    let ptr = std::ptr::from_ref(&**e);
                    if ids.contains_key(&ptr) { stack.pop(); continue; }
                    let id = match &**e {
                        K::Var(i) => self.var(*i),
                        K::Const(i, ls) => {
                            word(ls.len())?;
                            let args = ls.iter().map(|l| Ok(self.intern_level(l)?.0)).collect::<Result<Vec<_>>>()?;
                            self.push(Const, [slot(*i)?, 0, 0, 0], &args)
                        }
                        K::NatLit(n) => self.literal(*n),
                        K::NatBig(n) if n.len() < 2 => Err(Error::Wire),
                        K::NatBig(n) => self.number(n),
                        K::Zero => self.make(Zero, &[]),
                        K::Nat => self.make(Nat, &[]),
                        $(K::$simple(l) => {
                            let id = self.intern_level(l)?;
                            self.at_level($simple, id)
                        },)*
                        $(K::$tag($($v),+) => {
                            $(let Some(&$v) = ids.get(&std::ptr::from_ref(&**$v)) else {
                                stack.push($v); continue;
                            };)+
                            self.make($tag, &[$($v),+])
                        },)*
                    }?;
                    ids.insert(ptr, id);
                    stack.pop();
                }
                Ok(ids[&std::ptr::from_ref(&**root)])
            }
            pub fn export(&self, root: ExprId) -> Result<Expr> {
                self.validate_ids(&[root])?;
                let mut built = HashMap::<ExprId, Expr>::default();
                let mut stack = vec![root];
                while let Some(&x) = stack.last() {
                    let n = self.node(x);
                    if let Some(y) = n.children().find(|y| !built.contains_key(y)) {
                        stack.push(y); continue;
                    }
                    let [a, b, ..] = n.operands;
                    let mut kids = n.children().map(|id| built[&id].clone());
                    let k = match n.tag {
                        Var => K::Var(a),
                        Const => K::Const(a, self.arguments(n).iter().map(|&id| self.levels[id as usize].clone()).collect()),
                        NatLit => K::NatLit(wide(a, b)),
                        NatBig => K::NatBig(self.words(n)),
                        Zero => K::Zero,
                        Nat => K::Nat,
                        $($simple => K::$simple(self.levels[a as usize].clone()),)*
                        $($tag => { $(let $v = kids.next().unwrap();)+ K::$tag($($v),+) },)*
                    };
                    built.insert(x, k.expr());
                    stack.pop();
                }
                Ok(built.remove(&root).unwrap())
            }
        }
    }
}
conversions!(Sort,Unit,Triv,Empty,SEmpty;
    Pi(a,b),Lam(a,b),Sigma(a,b),App(a,b),Pair(a,b,c),Fst(a),Snd(a),
    ElimEmpty(a,b),Id(a,b,c),Refl(a,b),J(a,b,c),SEq(a,b,c),SRefl(a,b),
    ElimSEmpty(a,b),Squash(a),MkSquash(a,b),ElimSquash(a,b,c),UnsquashEmpty(a),
    Succ(a),ElimNat(a,b,c,d));
