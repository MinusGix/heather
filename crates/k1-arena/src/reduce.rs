//! Universe instantiation and weak-head reduction on flat nodes.
use super::*;

impl Arena {
    pub(super) fn make_nat_types(&mut self) -> Result<(E, E)> {
        let zero = self.intern_level(&L::zero())?;
        Ok((self.make(Nat, &[])?, self.at_level(Sort, zero)?))
    }
}

impl Checker<'_> {
    pub(super) fn lift(&mut self, x: E, n: u32) -> Result<E> {
        self.db.shift_metered(x, n, 0, &mut self.f)
    }
    pub(super) fn sub(&mut self, x: E, y: E) -> Result<E> {
        self.db.subst_metered(x, y, &mut self.f)
    }
    // Reuse the two closed types across declarations even in flat mode.
    pub(super) fn nat_types(&mut self) -> Result<(E, E)> {
        if let Some(ids) = self.nat_types {
            return Ok(ids);
        }
        let ids = self.db.make_nat_types()?;
        self.nat_types = Some(ids);
        Ok(ids)
    }
    pub(super) fn universe(&mut self, l: L) -> Result<E> {
        let i = self.db.intern_level(&l)?;
        self.db.at_level(Sort, i)
    }
    pub(super) fn level<'a>(db: &'a Arena, params: u16, i: u32, fuel: &mut Fuel) -> Result<&'a L> {
        fuel.tick()?;
        let l = db.level_ref(i, fuel)?;
        if l.offsets().iter().any(|&(p, _)| p >= params) {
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
            .map(|&i| Self::level(self.db, self.params, i, &mut self.f).cloned())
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
        let mut n = self.db.node(e);
        let mut ls = vec![];
        match n.tag {
            Const => {
                self.f.charge(self.db.arguments(n).len())?;
                ls = self.db.arguments(n).to_vec();
            }
            Sort | Unit | Triv | Empty | SEmpty => ls.push(n.operands[0]),
            _ => {
                for i in &mut n.operands[..n.tag.arity()] {
                    *i = self.instantiate(E(*i), args, memo)?.0;
                }
            }
        }
        for i in &mut ls {
            let l = self
                .db
                .level_ref(*i, &mut self.f)?
                .subst_metered(args, &mut self.f)?;
            *i = self.db.intern_level(&l)?.0;
        }
        if n.tag != Const
            && let Some(&i) = ls.first()
        {
            n.operands[0] = i;
        }
        let out = self.db.push(n.tag, n.operands, &ls)?;
        memo.insert(e, out);
        self.f.leave();
        Ok(out)
    }
    #[inline]
    pub(super) fn whnf(&mut self, e: E) -> Result<E> {
        self.f.enter()?;
        // Already-normal heads need no application stack. Keep the same
        // depth check and head step as the general reduction loop.
        if !matches!(
            self.db.node(e).tag,
            App | Const | Fst | Snd | J | ElimSquash | UnsquashEmpty | ElimNat
        ) {
            self.f.tick()?;
            self.f.leave();
            return Ok(e);
        }
        self.reduce_head(e)
    }
    fn reduce_head(&mut self, mut e: E) -> Result<E> {
        let mut stack = vec![];
        loop {
            self.f.tick()?;
            let n = self.db.node(e);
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
                    } else if !matches!(
                        self.db.kinds.get(&n.operands[0]),
                        Some(nominal::Kind::Rec { .. } | nominal::Kind::Proj { .. })
                    ) {
                        break;
                    } else {
                        // Prepay the reversals and drain, including retained arguments.
                        self.f.charge(stack.len())?;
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
                    if self.db.node(p).tag != Refl {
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
                        self.db.make(App, &[b, x])?
                    } else {
                        x
                    }
                }
                ElimNat => {
                    let t = self.whnf(d)?;
                    let s = self.db.node(t);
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
                        NatLit => self.db.literal(wide(lo, hi) - 1)?,
                        Succ => E(lo),
                        _ => break,
                    };
                    let ih = self.db.make(ElimNat, &[a, b, c, pred])?;
                    stack.push(ih);
                    stack.push(pred);
                    c
                }
                _ => break,
            }
        }
        self.f.leave();
        stack
            .into_iter()
            .rev()
            .try_fold(e, |f, x| self.db.make(App, &[f, x]))
    }
}
