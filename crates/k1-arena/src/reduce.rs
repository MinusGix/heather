//! Universe instantiation and weak-head reduction on flat nodes.
use super::*;

impl Arena {
    pub(super) fn make_nat_types(&mut self) -> (E, E) {
        let zero = self.intern_level(&L::zero());
        (self.make(Nat, &[]), self.at_level(Sort, zero))
    }
}

impl Checker<'_> {
    pub(super) fn lift(&mut self, x: E, n: u32) -> Result<E> {
        self.db.shift(x, n, 0).ok_or(Error::Overflow)
    }
    pub(super) fn sub(&mut self, x: E, y: E) -> Result<E> {
        self.db.subst(x, y).ok_or(Error::Overflow)
    }
    // Reuse the two closed types across declarations even in flat mode.
    pub(super) fn nat_types(&mut self) -> (E, E) {
        if let Some(ids) = self.nat_types {
            return ids;
        }
        let ids = self.db.make_nat_types();
        self.nat_types = Some(ids);
        ids
    }
    pub(super) fn universe(&mut self, l: L) -> E {
        let i = self.db.intern_level(&l);
        self.db.at_level(Sort, i)
    }
    pub(super) fn level(&self, i: u32) -> Result<L> {
        let l = self.db.export_level(i);
        if l.offsets().iter().any(|&(p, _)| p >= self.params) {
            return Err(Error::Level);
        }
        Ok(l)
    }
    pub(super) fn constant(&mut self, n: Node, unfold: bool) -> Result<Option<E>> {
        let i = n.operands[0];
        let entry = self.db.prefix.get(i as usize).ok_or(Error::Unknown(i))?;
        let ls = self.db.arguments(n);
        if ls.len() != usize::from(entry.params) {
            return Err(Error::Level);
        }
        let root = if unfold { entry.body } else { Some(entry.ty) };
        if ls.is_empty() {
            return Ok(root);
        }
        let args = ls
            .iter()
            .map(|&i| self.level(i))
            .collect::<Result<Vec<_>>>()?;
        root.map(|e| self.instantiate(e, &args, &mut HashMap::new()))
            .transpose()
    }
    pub(super) fn instantiate(&mut self, e: E, args: &[L], memo: &mut HashMap<E, E>) -> Result<E> {
        if let Some(&v) = memo.get(&e) {
            return Ok(v);
        }
        self.f.enter()?;
        self.f.tick()?;
        let mut n = self.db.view(e);
        let mut ls = vec![];
        match n.tag {
            Const => ls = self.db.arguments(n).to_vec(),
            Sort | Unit | Triv | Empty | SEmpty => ls.push(n.operands[0]),
            _ => {
                for i in &mut n.operands[..n.tag.arity()] {
                    *i = self.instantiate(E(*i), args, memo)?.0;
                }
            }
        }
        for i in &mut ls {
            let l = self.db.export_level(*i).subst_metered(args, &mut self.f)?;
            *i = self.db.intern_level(&l).0;
        }
        if n.tag != Const
            && let Some(&i) = ls.first()
        {
            n.operands[0] = i;
        }
        let out = self.db.push(n.tag, n.operands, &ls);
        memo.insert(e, out);
        self.f.leave();
        Ok(out)
    }
    pub(super) fn whnf(&mut self, mut e: E) -> Result<E> {
        self.f.enter()?;
        let mut stack = vec![];
        loop {
            self.f.tick()?;
            let n = self.db.view(e);
            let [a, b, c, d] = n.operands.map(E);
            e = match n.tag {
                App => {
                    stack.push(b);
                    a
                }
                Lam if !stack.is_empty() => self.sub(b, stack.pop().unwrap())?,
                Const => {
                    if let Some(body) = self.constant(n, true)? {
                        body
                    } else {
                        stack.reverse();
                        let Some((v, used)) = self.iota(n, &stack)? else {
                            stack.reverse();
                            break;
                        };
                        stack.drain(..used);
                        stack.reverse();
                        v
                    }
                }
                Fst | Snd => {
                    let p = self.whnf(a)?;
                    let Ok([_, x, y, _]) = self.expect(p, Pair) else {
                        break;
                    };
                    if n.tag == Fst { x } else { y }
                }
                J => {
                    let p = self.whnf(c)?;
                    if self.db.view(p).tag != Refl {
                        break;
                    }
                    b
                }
                ElimSquash | UnsquashEmpty => {
                    let p = self.whnf(if n.tag == ElimSquash { c } else { a })?;
                    let Ok([_, x, ..]) = self.expect(p, MkSquash) else {
                        break;
                    };
                    if n.tag == ElimSquash {
                        self.db.make(App, &[b, x])
                    } else {
                        x
                    }
                }
                ElimNat => {
                    let t = self.whnf(d)?;
                    let s = self.db.view(t);
                    let [lo, hi, ..] = s.operands;
                    let pred = match s.tag {
                        Zero => {
                            e = b;
                            continue;
                        }
                        NatLit if wide(lo, hi) == 0 => {
                            e = b;
                            continue;
                        }
                        NatLit => self.db.literal(wide(lo, hi) - 1),
                        Succ => E(lo),
                        _ => break,
                    };
                    let ih = self.db.make(ElimNat, &[a, b, c, pred]);
                    stack.push(ih);
                    stack.push(pred);
                    c
                }
                _ => break,
            }
        }
        self.f.leave();
        Ok(stack
            .into_iter()
            .rev()
            .fold(e, |f, x| self.db.make(App, &[f, x])))
    }
}
