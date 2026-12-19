use super::*;
use k1::{Expr, LevelExpr, Node as K};

impl Arena {
    fn offsets_of(&self, id: LevelId) -> &[Row] {
        let [_, _, start, len] = self.levels[id.0 as usize];
        &self.offsets[start as usize..][..len as usize]
    }
    pub(super) fn level(&mut self, floor: u64, rows: &[Row]) -> LevelId {
        let mut h = DefaultHasher::new();
        (floor, rows).hash(&mut h);
        let mut key = h.finish();
        while let Some(&id) = self.level_ids.get(&key) {
            let [a, b, ..] = self.levels[id.0 as usize];
            if wide(a, b) == floor && self.offsets_of(id) == rows {
                return id;
            }
            key = key.wrapping_add(1);
        }
        let id = LevelId(word(self.levels.len()));
        self.levels.push([
            floor as u32,
            (floor >> 32) as u32,
            word(self.offsets.len()),
            word(rows.len()),
        ]);
        self.offsets.extend_from_slice(rows);
        self.level_ids.insert(key, id);
        if let Some(log) = &mut self.undo {
            log.push(Probe::Level(key));
        }
        id
    }
    pub fn intern_level(&mut self, l: &LevelExpr) -> LevelId {
        let rows: Vec<_> = l
            .offsets()
            .iter()
            .map(|&(p, k)| [p.into(), 0, k as u32, (k >> 32) as u32])
            .collect();
        self.level(l.floor(), &rows)
    }
    pub(super) fn export_level(&self, id: u32) -> LevelExpr {
        let [a, b, ..] = self.levels[id as usize];
        let mut l = LevelExpr::constant(wide(a, b));
        for &[p, _, lo, hi] in self.offsets_of(LevelId(id)) {
            l = l.max(&LevelExpr::param(p as u16).add(wide(lo, hi)).unwrap());
        }
        l
    }
}

// Keep both conversion directions and child order together.
macro_rules! conversions {
    ($($simple:ident),* ; $($tag:ident($($v:ident),+)),*) => {
        impl Arena {
            /// Preserve Arc sharing even with interning disabled.
            pub fn import(&mut self, root: &Expr) -> Option<ExprId> {
                let mut ids = HashMap::<*const K, ExprId>::new();
                let mut stack = vec![root];
                while let Some(&e) = stack.last() {
                    let ptr = std::ptr::from_ref(&**e);
                    if ids.contains_key(&ptr) { stack.pop(); continue; }
                    let id = match &**e {
                        K::Var(i) => self.var(*i)?,
                        K::Const(i, ls) => {
                            let args: Vec<_> = ls.iter().map(|l| self.intern_level(l).0).collect();
                            self.push(Const, [*i, 0, 0, 0], &args)
                        }
                        K::NatLit(n) => self.literal(*n),
                        K::Zero => self.make(Zero, &[]),
                        K::Nat => self.make(Nat, &[]),
                        $(K::$simple(l) => {
                            let id = self.intern_level(l);
                            self.at_level($simple, id)
                        },)*
                        $(K::$tag($($v),+) => {
                            $(let Some(&$v) = ids.get(&std::ptr::from_ref(&**$v)) else {
                                stack.push($v); continue;
                            };)+
                            self.make($tag, &[$($v),+])
                        },)*
                    };
                    ids.insert(ptr, id);
                    stack.pop();
                }
                ids.get(&std::ptr::from_ref(&**root)).copied()
            }
            pub fn export(&self, root: ExprId) -> Expr {
                let mut built = HashMap::<ExprId, Expr>::new();
                let mut stack = vec![root];
                while let Some(&x) = stack.last() {
                    let n = self.view(x);
                    if let Some(y) = n.children().find(|y| !built.contains_key(y)) {
                        stack.push(y); continue;
                    }
                    let [a, b, ..] = n.operands;
                    let mut kids = n.children().map(|id| built[&id].clone());
                    let k = match n.tag {
                        Var => K::Var(a),
                        Const => K::Const(a, self.arguments(n).iter().map(|&id| self.export_level(id)).collect()),
                        NatLit => K::NatLit(wide(a, b)),
                        Zero => K::Zero,
                        Nat => K::Nat,
                        $($simple => K::$simple(self.export_level(a)),)*
                        $($tag => { $(let $v = kids.next().unwrap();)+ K::$tag($($v),+) },)*
                    };
                    built.insert(x, k.expr());
                    stack.pop();
                }
                built.remove(&root).unwrap()
            }
        }
    }
}
conversions!(Sort,Unit,Triv,Empty,SEmpty;
    Pi(a,b),Lam(a,b),Sigma(a,b),App(a,b),Pair(a,b,c),Fst(a),Snd(a),
    ElimEmpty(a,b),Id(a,b,c),Refl(a,b),J(a,b,c),SEq(a,b,c),SRefl(a,b),
    ElimSEmpty(a,b),Squash(a),MkSquash(a,b),ElimSquash(a,b,c),UnsquashEmpty(a),
    Succ(a),ElimNat(a,b,c,d));
