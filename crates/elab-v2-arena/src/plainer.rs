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
        let (mut seen, mut todo, mut filled) = (HashSet::default(), vec![(x, y, false)], HashMap::default());
        while let Some((x, y, same)) = todo.pop() {
            if x == y || seen.len() >= PARTS || !seen.insert((x, y)) { continue }
            let (left, right) = (self.has_filled(x, &mut filled, 0)?, self.has_filled(y, &mut filled, 0)?);
            if !left && !right { continue }
            // One hole can be filled by a term with others, so look at the
            // parts too, as they were before this one gets a new name.
            // Unwrap solved metavariables at the head without descending through
            // their context argument spines and abstracted binder domains.
            let (fx, fy) = (self.filled_head_shallow(x)?, self.filled_head_shallow(y)?);
            let (l, r) = (self.get(fx), self.get(fy));
            // Mostly a hole was just filled with the other side. If the two are
            // written the same, there is nothing to choose, nor in their parts.
            let same = same || fx == fy || self.alike(fx, fy)?;
            if std::mem::discriminant(&l) == std::mem::discriminant(&r) {
                todo.extend(l.children().zip(r.children()).map(|(l, r)| (l, r, same)));
            }
            if left && right && (self.filled(x).is_some() || self.filled(y).is_some()) { self.links.push((x, y, same)); }
            if same { continue }
            self.settle_name(module, x, y)?;
            self.settle_name(module, y, x)?;
        }
        Ok(())
    }

    /// Whether there is a filled hole in a term. `seen` has the parts that are
    /// done. This is asked after every comparison, so it doesn't fill them.
    fn has_filled(&mut self, x: E, seen: &mut HashMap<E, bool>, d: usize) -> Result<bool> {
        if !self.has_holes(x) { return Ok(false) }
        if let Meta(m) = self.get(x) { return Ok(self.is_filled(m)) }
        if let Some(&known) = seen.get(&x) { return Ok(known) }
        self.tick(d)?;
        let mut found = false;
        for part in self.get(x).children() {
            found = self.has_filled(part, seen, d + 1)?;
            if found { break }
        }
        seen.insert(x, found);
        Ok(found)
    }

    /// Carry names across links until nothing changes, so that the result
    /// doesn't depend on which hole was filled first.
    pub(super) fn settle_links(&mut self, module: &Module) -> Result<()> {
        loop {
            let before = self.renames();
            for i in 0..self.links.len() {
                let (x, y, same) = self.links[i];
                // Only another name can have made a difference.
                if same && self.renames() == 0 { continue }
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
        let (Global(name, _), Global(ctor, _)) = (self.head_of(x), self.head_of(record)) else { return Ok(false) };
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
        !fields.is_empty() && fields.iter().all(|&f| matches!(self.head_of(f), Meta(_)))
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
            let (p, q) = (self.head_of(a), self.head_of(b));
            if same_head(p, q) { break }
            let named = |n| if let Global(id, _) = n && module.names_type(id) { Some(id) } else { None };
            match (named(p), named(q)) {
                (None, None) => break,
                (Some(p), q) if q.is_none_or(|q| p > q) => a = self.unfold(module, a)?,
                _ => b = self.unfold(module, b)?,
            }
        }
        match (self.get(a), self.get(b)) {
            (App(f, s), App(g, t)) if same_head(self.head_of(a), self.head_of(b)) => {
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
