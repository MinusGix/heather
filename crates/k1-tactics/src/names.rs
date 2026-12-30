use super::*;
use k1::Kind;

/// Compares terms by how they are written, except that a definition which
/// names a type counts as what it stands for. Type arguments are often hidden,
/// so what one is called shouldn't decide whether a rule applies.
#[derive(Clone, Copy)]
pub(crate) struct Names<'a>(pub &'a dyn KernelEnv);

/// Steps for writing out one name.
const WRITE_OUT: u64 = 10_000;

impl Names<'_> {
    pub fn same(self, a: &Expr, b: &Expr) -> bool {
        // Compare shared subterms once, without recursing on the Rust stack.
        let mut pending = vec![(a.clone(), b.clone())];
        let mut seen = k1::hash::HashSet::default();
        // The terms stay alive, so that no address in `seen` is used again.
        let mut kept = vec![];
        while let Some((x, y)) = pending.pop() {
            let (a, b) = (&*x, &*y);
            if std::ptr::eq(a, b) || matches!((a, b), (Zero, NatLit(0)) | (NatLit(0), Zero)) {
                continue;
            }
            if !seen.insert((std::ptr::from_ref(a), std::ptr::from_ref(b))) {
                continue;
            }
            if let Some(next) = self.unfold(&x, &y) {
                pending.push(next);
                kept.push((x, y));
                continue;
            }
            if std::mem::discriminant(a) != std::mem::discriminant(b) {
                return false;
            }
            let mut both = |x: &Expr, y: &Expr| pending.push((x.clone(), y.clone()));
            match (a, b) {
                (Fst(x), Fst(y)) | (Snd(x), Snd(y)) | (Succ(x), Succ(y))
                | (Squash(x), Squash(y)) | (UnsquashEmpty(x), UnsquashEmpty(y)) =>
                    both(x, y),
                (Pi(f, x), Pi(g, y)) | (Lam(f, x), Lam(g, y)) | (App(f, x), App(g, y))
                | (Sigma(f, x), Sigma(g, y)) | (ElimEmpty(f, x), ElimEmpty(g, y))
                | (ElimSEmpty(f, x), ElimSEmpty(g, y)) | (Refl(f, x), Refl(g, y))
                | (SRefl(f, x), SRefl(g, y)) | (MkSquash(f, x), MkSquash(g, y)) => {
                    both(f, g);
                    both(x, y);
                }
                (Pair(t, f, x), Pair(u, g, y)) | (Id(t, f, x), Id(u, g, y))
                | (SEq(t, f, x), SEq(u, g, y)) | (J(t, f, x), J(u, g, y))
                | (ElimSquash(t, f, x), ElimSquash(u, g, y)) => {
                    both(t, u);
                    both(f, g);
                    both(x, y);
                }
                (ElimNat(m, z, f, x), ElimNat(n, w, g, y)) => {
                    both(m, n);
                    both(z, w);
                    both(f, g);
                    both(x, y);
                }
                _ if a != b => return false,
                _ => (),
            }
            kept.push((x, y));
        }
        true
    }

    /// Match a pattern. Only telescope variables are flexible. Variables from
    /// the caller's context are rigid even when they head an application.
    pub fn matches(self, p: &Expr, e: &Expr, slots: &mut [Option<Expr>]) -> bool {
        if let Some((p, e)) = self.unfold(p, e) { return self.matches(&p, &e, slots) }
        match (&**p, &**e) {
            (Var(i), _) if (*i as usize) < slots.len() => {
                self.same(slots[*i as usize].get_or_insert_with(|| e.clone()), e)
            }
            (Var(i), Var(j)) => *i as usize - slots.len() == *j as usize,
            (App(f, a), App(g, b)) => self.matches(f, g, slots) && self.matches(a, b, slots),
            (Succ(a), Succ(b)) | (Fst(a), Fst(b)) | (Snd(a), Snd(b)) => self.matches(a, b, slots),
            (Pair(t, a, b), Pair(u, x, y)) => {
                self.matches(t, u, slots) && self.matches(a, x, slots) && self.matches(b, y, slots)
            }
            _ => self.same(p, e),
        }
    }

    /// The two terms with one name fewer, if their heads differ and one of
    /// them names a type. A definition can only mention earlier ones, so the
    /// later name goes first, and they meet as early as they can.
    pub fn unfold(self, a: &Expr, b: &Expr) -> Option<(Expr, Expr)> {
        // A variable of a pattern takes the name as it is.
        if matches!(**a, Var(_)) { return None }
        let (x, y) = (head(a), head(b));
        if x == y { return None }
        let named = |id: Option<u32>| id.filter(|&id| self.names_type(id));
        match (named(x), named(y)) {
            (None, None) => None,
            (Some(x), y) if y.is_none_or(|y| x > y) => Some((self.write_out(a)?, b.clone())),
            _ => Some((a.clone(), self.write_out(b)?)),
        }
    }

    fn names_type(self, id: u32) -> bool {
        let Ok(entry) = self.0.decl(id) else { return false };
        let mut ty = &entry.ty;
        while let Pi(_, rest) = &**ty { ty = rest; }
        matches!(entry.kind, Kind::Def(_)) && matches!(**ty, Sort(_))
    }

    fn write_out(self, e: &Expr) -> Option<Expr> {
        let (head, args) = e.spine();
        let Const(id, levels) = &**head else { return None };
        let Kind::Def(body) = &self.0.decl(*id).ok()?.kind else { return None };
        let mut fuel = Fuel::new(WRITE_OUT);
        expose::beta(fuel.levels(body, levels).ok()?.apps(args), &mut fuel).ok()
    }

    /// A statement with the type names inside its values written out. Its own
    /// relation and type stay, since a solver looks for those.
    fn statement(self, e: &Expr, fuel: &mut Fuel) -> Result<Expr> {
        let mut seen = HashMap::default();
        let mut value = |x: &Expr| {
            if head(x).is_some_and(|id| self.names_type(id)) { Ok(x.clone()) } else { self.plain(x, fuel, &mut seen) }
        };
        Ok(match &**e {
            Id(t, x, y) => Id(t.clone(), value(x)?, value(y)?).expr(),
            App(..) => {
                let (head, args) = e.spine();
                head.apps(args.iter().map(value).collect::<Result<Vec<_>>>()?)
            }
            _ => e.clone(),
        })
    }

    fn plain(self, e: &Expr, fuel: &mut Fuel, seen: &mut HashMap<*const k1::Node, (Expr, Expr)>) -> Result<Expr> {
        if let Some((_, done)) = seen.get(&std::ptr::from_ref(&**e)) { return Ok(done.clone()) }
        fuel.tick()?;
        fuel.enter()?;
        let done = if head(e).is_some_and(|id| self.names_type(id)) && let Some(x) = self.write_out(e) {
            self.plain(&x, fuel, seen)?
        } else {
            e.map(fuel, |fuel, x, _| self.plain(x, fuel, seen), |_, l| Ok(l.clone()))?.expr()
        };
        fuel.leave();
        // Keep the term, so that its address isn't used again.
        seen.insert(std::ptr::from_ref(&**e), (e.clone(), done.clone()));
        Ok(done)
    }
}

impl Simp<'_> {
    /// Run a solver that compares terms by how they are written. If it fails,
    /// try once more with the type names in the goal and context written out.
    pub fn with_names<T, F>(&self, goal: &Expr, run: impl Fn(&Simp<'_>, &Expr) -> std::result::Result<T, F>) -> std::result::Result<T, F> {
        run(self, goal).or_else(|first| {
            let (names, mut fuel) = (Names(self.env), Fuel::new(FUEL));
            let mut plain = |e: &Expr| names.statement(e, &mut fuel);
            let Ok(changed) = plain(goal) else { return Err(first) };
            let Ok(ctx) = self.ctx.iter().map(plain).collect::<Result<Vec<_>>>() else { return Err(first) };
            if changed == *goal && ctx == self.ctx { return Err(first) }
            run(&Simp::in_context(self.env, self.universes, &ctx), &changed).map_err(|_| first)
        })
    }
}
