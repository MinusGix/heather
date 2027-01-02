use super::*;
use k1::{Expr, LevelExpr, Node as K};

#[inline]
fn small_level_slot(l: &LevelExpr) -> Option<usize> {
    let offs = l.offsets();
    if offs.is_empty() {
        let c = l.floor();
        (c < 4).then_some(c as usize)
    } else if offs.len() == 1 && l.floor() == 0 && offs[0].1 == 0 && offs[0].0 < 4 {
        Some(4 + offs[0].0 as usize)
    } else {
        None
    }
}

impl Arena {
    pub fn intern_level(&mut self, l: &LevelExpr) -> Result<LevelId> {
        let small = small_level_slot(l);
        if let Some(slot) = small && let Some(id) = self.small_levels[slot] {
            return Ok(id);
        }
        let mut h = k1::hash::Fixed::default();
        l.hash(&mut h);
        let mut key = h.finish();
        while let Some(&id) = self.level_ids.get(&key) {
            if &self.levels[id.0 as usize] == l {
                if let Some(slot) = small { self.small_levels[slot] = Some(id); }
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
        if let Some(slot) = small { self.small_levels[slot] = Some(id); }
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

    /// The universe level carried by a universe-indexed leaf (`Sort`, `Unit`,
    /// `Triv`, `Empty`, `SEmpty`).
    pub fn level_at(&self, id: ExprId) -> Option<&LevelExpr> {
        let n = self.view(id)?;
        matches!(n.tag, Sort | Unit | Triv | Empty | SEmpty)
            .then(|| self.levels.get(n.operands[0] as usize))
            .flatten()
    }

    /// The universe level arguments of a `Const` node.
    pub fn const_levels(
        &self,
        id: ExprId,
    ) -> Option<impl ExactSizeIterator<Item = &LevelExpr> + '_> {
        let n = self.view(id)?;
        (n.tag == Const).then(|| self.arguments(n).iter().map(|&l| &self.levels[l as usize]))
    }

    /// Instantiate universe parameters in `root` using the universe level
    /// arguments carried by `head_const` (`Const`), staying entirely in the arena.
    pub fn instantiate_const_levels(
        &mut self,
        root: ExprId,
        head_const: ExprId,
        fuel: u64,
    ) -> Result<ExprId> {
        self.validate_ids(&[root, head_const])?;
        let head = self.node(head_const);
        if head.tag != Const {
            return Err(Error::InvalidBlock);
        }
        let args: Vec<LevelExpr> = self
            .arguments(head)
            .iter()
            .map(|&l| self.levels[l as usize].clone())
            .collect();
        if args.is_empty() {
            return Ok(root);
        }
        let mut fuel = Fuel::new(fuel);
        let mut level_map = HashMap::<u32, LevelId>::default();
        let mut subst_level = |db: &mut Arena, lid: u32, fuel: &mut Fuel| -> Result<LevelId> {
            if let Some(&mapped) = level_map.get(&lid) {
                return Ok(mapped);
            }
            let l = db.level_ref(lid, fuel)?;
            let mapped = if l.offsets().is_empty() {
                LevelId(lid)
            } else {
                let inst = l.subst_metered(&args, fuel)?;
                db.intern_level(&inst)?
            };
            level_map.insert(lid, mapped);
            Ok(mapped)
        };
        let mut memo = HashMap::<ExprId, ExprId>::default();
        let mut stack = vec![root];
        while let Some(&x) = stack.last() {
            if memo.contains_key(&x) {
                stack.pop();
                continue;
            }
            let n = self.node(x);
            if let Some(child) = n.children().find(|c| !memo.contains_key(c)) {
                stack.push(child);
                continue;
            }
            fuel.tick()?;
            let out = match n.tag {
                Var | NatLit | NatBig | Zero | Nat => x,
                Sort | Unit | Triv | Empty | SEmpty => {
                    let old_l = n.operands[0];
                    let new_l = subst_level(self, old_l, &mut fuel)?;
                    if new_l.0 == old_l {
                        x
                    } else {
                        self.at_level(n.tag, new_l)?
                    }
                }
                Const => {
                    let arg_count = n.operands[2] as usize;
                    if arg_count == 0 {
                        x
                    } else {
                        let arg_start = n.operands[1] as usize;
                        let mut changed = false;
                        let mut new_args = Vec::with_capacity(arg_count);
                        for i in 0..arg_count {
                            let old_l = self.args[arg_start + i];
                            let new_l = subst_level(self, old_l, &mut fuel)?;
                            if new_l.0 != old_l {
                                changed = true;
                            }
                            new_args.push(new_l.0);
                        }
                        if !changed {
                            x
                        } else {
                            self.push(Const, [n.operands[0], 0, 0, 0], &new_args)?
                        }
                    }
                }
                _ => {
                    let mut operands = n.operands;
                    let mut changed = false;
                    for slot in &mut operands[..n.tag.arity()] {
                        let old = ExprId(*slot);
                        let mapped = memo[&old];
                        if mapped != old {
                            *slot = mapped.0;
                            changed = true;
                        }
                    }
                    if !changed {
                        x
                    } else {
                        self.push(n.tag, operands, &[])?
                    }
                }
            };
            memo.insert(x, out);
            stack.pop();
        }
        Ok(memo[&root])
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
                self.exporter()(root)
            }

            /// Export several roots with their common subterms shared.
            /// The borrow keeps every ID valid for the lifetime of the map.
            pub fn exporter(&self) -> impl FnMut(ExprId) -> Result<Expr> + '_ {
                let mut built = HashMap::default();
                move |root| self.export_with(root, &mut built)
            }

            fn export_with(&self, root: ExprId, built: &mut HashMap<ExprId, Expr>) -> Result<Expr> {
                self.validate_ids(&[root])?;
                if let Some(e) = built.get(&root) { return Ok(e.clone()) }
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
                Ok(built[&root].clone())
            }
        }
    }
}
conversions!(Sort,Unit,Triv,Empty,SEmpty;
    Pi(a,b),Lam(a,b),Sigma(a,b),App(a,b),Pair(a,b,c),Fst(a),Snd(a),
    ElimEmpty(a,b),Id(a,b,c),Refl(a,b),J(a,b,c),SEq(a,b,c),SRefl(a,b),
    ElimSEmpty(a,b),Squash(a),MkSquash(a,b),ElimSquash(a,b,c),UnsquashEmpty(a),
    Succ(a),ElimNat(a,b,c,d));
