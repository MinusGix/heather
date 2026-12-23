//! What to call a type that was found in two places. `Byte` stands for
//! `Bits(8)`, so a hidden argument that is both is `Bits(8)`: a name is only
//! kept where everyone used it, whoever came first.
use super::*;
use heather_k1::hash::HashSet;
use k1_arena::Tag;

/// The most pairs of parts to look at for one name.
const PARTS: usize = 1024;

impl Arena {
    /// Two types were found to be equal. Give every filled hole in them the
    /// plainer name, as far as they are built alike.
    pub(super) fn settle_names(&mut self, module: &Module, x: E, y: E) -> Result<()> {
        let (mut seen, mut todo) = (HashSet::default(), vec![(x, y)]);
        while let Some((x, y)) = todo.pop() {
            if x == y || seen.len() >= PARTS || !seen.insert((x, y)) { continue }
            let (left, right) = (self.zonk(x)? != x, self.zonk(y)? != y);
            if !left && !right { continue }
            // One hole can be filled by a term with others, so look at the
            // parts too, as they were before this one gets a new name.
            let (l, r) = (self.get(self.solved(x)), self.get(self.solved(y)));
            if std::mem::discriminant(&l) == std::mem::discriminant(&r) { todo.extend(l.children().zip(r.children())); }
            if left && right && (self.filled(x).is_some() || self.filled(y).is_some()) { self.links.push((x, y)); }
            self.settle_name(module, x, y)?;
            self.settle_name(module, y, x)?;
        }
        Ok(())
    }

    /// Carry names across links until nothing changes, so that the result
    /// doesn't depend on which hole was filled first.
    pub(super) fn settle_links(&mut self, module: &Module) -> Result<()> {
        loop {
            let before = self.renames();
            for i in 0..self.links.len() {
                let (x, y) = self.links[i];
                self.settle_name(module, x, y)?;
                self.settle_name(module, y, x)?;
            }
            if self.renames() == before { return Ok(()) }
        }
    }

    /// If `x` is a filled hole, and `y` calls the same type something else,
    /// fill the hole with the plainer of the two.
    fn settle_name(&mut self, module: &Module, x: E, y: E) -> Result<()> {
        let Some((m, old, hole)) = self.filled(x).filter(|x| !self.finished_name(x.0)) else { return Ok(()) };
        let (now, other) = (self.zonk(x)?, self.zonk(y)?);
        let plain = if self.spelled_out(module, old) && self.names_record(module, other, now)? { other }
            else { self.plainer(module, now, other, &mut HashMap::default())? };
        if plain == now { return Ok(()) }
        self.rename(module, m, old, hole, plain)
    }

    /// Whether `x` is a constant that stands for this record, as
    /// `Events::linux()` does. With variables it would be a computation, and
    /// the record says more. The two come from equal terms, but needn't be
    /// equal themselves.
    fn names_record(&mut self, module: &Module, x: E, record: E) -> Result<bool> {
        let (Global(name, _), Global(ctor, _)) = (self.head_args(x).0, self.head_args(record).0) else { return Ok(false) };
        if name == ctor || !self.is_closed(x) || self.unsolved(x)? + self.unsolved(record)? > 0 { return Ok(false) }
        Ok(self.equal_within(module, x, record))
    }

    /// Whether a hole was only filled with a constructor on holes, because one
    /// of its fields was known (`Self::expand`). A constant's name says more.
    fn spelled_out(&self, module: &Module, mut x: E) -> bool {
        while let Lam(_, body) = self.get(x) { x = body; }
        let (Global(ctor, _), args) = self.head_args(x) else { return false };
        let Some(family) = module.built_by(ctor).and_then(|id| module.families.get(&id)).filter(|f| f.eta && !f.class) else { return false };
        let fields = args.get(family.params.len()..).unwrap_or_default();
        !fields.is_empty() && fields.iter().all(|&f| matches!(self.head_args(f).0, Meta(_)))
    }

    /// The part of two equal terms that both have, writing out the names of
    /// types where they differ. If they differ in another way, `x` stays.
    /// `seen` has the parts that are done.
    fn plainer(&mut self, module: &Module, x: E, y: E, seen: &mut HashMap<(E, E), E>) -> Result<E> {
        self.tick(0)?;
        if x == y { return Ok(x) }
        if let Some(&done) = seen.get(&(x, y)) { return Ok(done) }
        // Types are small. A large term is a value, and keeps its names.
        if seen.len() >= PARTS { return Ok(x) }
        seen.insert((x, y), x);
        let plain = self.plainer_part(module, x, y, seen)?;
        seen.insert((x, y), plain);
        Ok(plain)
    }

    fn plainer_part(&mut self, module: &Module, x: E, y: E, seen: &mut HashMap<(E, E), E>) -> Result<E> {
        let (mut a, mut b) = (x, y);
        // A definition only mentions earlier ones, so the later name goes first.
        loop {
            self.tick(0)?;
            let (p, q) = (self.head_args(a).0, self.head_args(b).0);
            if same_head(p, q) { break }
            let named = |n| if let Global(id, _) = n && module.names_type(id) { Some(id) } else { None };
            match (named(p), named(q)) {
                (None, None) => break,
                (Some(p), q) if q.is_none_or(|q| p > q) => a = self.unfold(module, a)?,
                _ => b = self.unfold(module, b)?,
            }
        }
        match (self.get(a), self.get(b)) {
            (App(f, s), App(g, t)) if same_head(self.head_args(a).0, self.head_args(b).0) => {
                let (f, s) = (self.plainer(module, f, g, seen)?, self.plainer(module, s, t, seen)?);
                self.put(App(f, s))
            }
            (Pi(f, s), Pi(g, t)) => {
                let (f, s) = (self.plainer(module, f, g, seen)?, self.plainer(module, s, t, seen)?);
                self.put(Pi(f, s))
            }
            (Sigma(f, s), Sigma(g, t)) => {
                let (f, s) = (self.plainer(module, f, g, seen)?, self.plainer(module, s, t, seen)?);
                self.put(Sigma(f, s))
            }
            (l, r) => Ok(if same_head(l, r) { a } else { x }),
        }
    }
}

/// Levels may still be open, and have their own way to be found.
fn same_head(x: solve::Node, y: solve::Node) -> bool {
    x == y || matches!((x, y), (Global(i, _), Global(j, _)) if i == j)
}

impl Module {
    /// Whether a definition stands for a type.
    pub(super) fn names_type(&self, id: u32) -> bool {
        if !matches!(self.definitions.get(id as usize), Some(Some(_))) { return false }
        let db = self.db.borrow();
        let Ok(mut ty) = db.decl_type(id) else { return false };
        while let Some(n) = db.view(ty) && n.tag == Tag::Pi && let Some(rest) = n.children().nth(1) { ty = rest; }
        db.view(ty).is_some_and(|n| n.tag == Tag::Sort)
    }
}
