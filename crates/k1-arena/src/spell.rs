//! What an arena holds under some IDs, written out in bytes. Two arenas can be
//! compared that way, whatever numbers they use. Nothing here has a say in
//! what an arena accepts.
use super::*;

/// Writes declarations of one arena, one after the other.
pub struct Speller<'a> {
    db: &'a Arena,
    pub bytes: Vec<u8>,
    /// The number of each term in the current declaration, above `base`.
    places: Vec<u32>,
    base: u32,
    next: u32,
    /// The constants in the current declaration, and where each is in that list.
    constants: Vec<u32>,
    listed: HashMap<u32, u32>,
    pending: Vec<E>,
}

impl Arena {
    pub fn speller(&self) -> Speller<'_> {
        Speller { db: self, bytes: vec![], places: vec![0; self.nodes.len()], base: 0, next: 0, constants: vec![], listed: HashMap::default(), pending: vec![] }
    }
}

impl Speller<'_> {
    /// The constants in what was written last, each once.
    pub fn constants(&self) -> &[u32] { &self.constants }

    /// Append everything that the kernel goes by for these declarations: their
    /// universes, their types, the bodies that unfold, and their parts in a
    /// data type. A data type has to be written as a whole. No ID is among
    /// that: `outside` says what stands for a constant that isn't one of these.
    /// With `sealed`, bodies are left out. Where terms are interned, two arenas
    /// write the same exactly if they hold the same.
    pub fn write(&mut self, ids: std::ops::Range<u32>, sealed: bool, outside: &mut dyn FnMut(u32) -> [u8; 32]) -> Result<()> {
        // Terms are numbered from 1 on, above those of the last declaration.
        self.base += std::mem::take(&mut self.next);
        if self.base.checked_add(self.places.len() as u32).is_none() {
            self.places.fill(0);
            self.base = 0;
        }
        self.constants.clear();
        self.listed.clear();
        for id in ids.clone() {
            let entry = self.db.prefix.get(id as usize).ok_or(Error::Unknown(id))?;
            self.number(entry.params);
            self.term(entry.ty);
            let body = entry.body.filter(|_| !sealed);
            self.number(u8::from(body.is_some()));
            if let Some(body) = body { self.term(body) }
            self.role(id)
        }
        self.bytes.push(END);
        for i in 0..self.constants.len() {
            let id = self.constants[i];
            if ids.contains(&id) { self.number(1u8); self.number(id - ids.start) } else { self.number(0u8); self.bytes.extend(outside(id)) }
        }
        Ok(())
    }

    fn number(&mut self, n: impl Into<u64>) {
        let mut n = n.into();
        while n > 127 { self.bytes.push(n as u8 | 128); n >>= 7 }
        self.bytes.push(n as u8);
    }

    fn numbers<const N: usize>(&mut self, all: [usize; N]) { for n in all { self.number(n as u64) } }

    /// What a declaration is in its data type. Other members are as far away
    /// from it in any arena.
    fn role(&mut self, id: u32) {
        let db = self.db;
        let away = |other: u32| id.wrapping_sub(other) as usize;
        match db.kinds.get(&id) {
            None => self.numbers([0]),
            Some(Kind::Ind) => self.numbers([1]),
            Some(&Kind::Struct { params, fields }) => self.numbers([2, params, fields]),
            Some(&Kind::StructProj { ctor, params, field }) => self.numbers([3, away(ctor), params, field]),
            Some(Kind::CoInd) => self.numbers([4]),
            Some(Kind::Ctor { rec, minor, fields }) => { self.numbers([5, away(*rec), *minor]); self.fields(fields) }
            Some(&Kind::Rec { first, params, prefix, indices }) => self.numbers([6, away(first), params, prefix, indices]),
            Some(&Kind::Corec { params, fields }) => self.numbers([7, params, fields]),
            Some(Kind::Proj { corec, target, field, shape }) => {
                self.numbers([8, away(*corec), *target, *field]);
                self.fields(std::slice::from_ref(shape))
            }
        }
    }

    fn fields(&mut self, fields: &[FieldDecl]) {
        self.numbers([fields.len()]);
        for field in fields {
            match field {
                FieldDecl::Plain(ty) => { self.numbers([0]); self.term(*ty) }
                FieldDecl::Rec { member, tele, indices } => {
                    self.numbers([1, *member as usize, tele.len(), indices.len()]);
                    for &e in tele.iter().chain(indices) { self.term(e) }
                }
            }
        }
    }

    fn place(&self, e: E) -> Option<u32> { self.places[e.0 as usize].checked_sub(self.base).filter(|&n| n > 0) }

    /// The parts that aren't written yet, inner ones first, and then which
    /// one it is.
    fn term(&mut self, root: E) {
        self.pending.push(root);
        while let Some(&e) = self.pending.last() {
            if self.place(e).is_some() { self.pending.pop(); continue }
            let node = self.db.node(e);
            let waiting = self.pending.len();
            for x in node.children() { if self.place(x).is_none() { self.pending.push(x) } }
            if self.pending.len() != waiting { continue }
            self.pending.pop();
            self.next += 1;
            self.bytes.push(node.tag as u8);
            let [a, b, ..] = node.operands;
            match node.tag {
                Var => self.number(a),
                NatLit => self.number(wide(a, b)),
                Const => {
                    let place = *self.listed.entry(a).or_insert(self.constants.len() as u32) as usize;
                    if place == self.constants.len() { self.constants.push(a) }
                    let levels = self.db.arguments(node);
                    self.numbers([place, levels.len()]);
                    for &l in levels { self.level(l) }
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.numbers([words.len()]);
                    for &w in words { self.number(w) }
                }
                Sort | Unit | Triv | Empty | SEmpty => self.level(a),
                _ => for x in node.children() { let back = self.next - self.place(x).unwrap(); self.number(back) }
            }
            self.places[e.0 as usize] = self.base + self.next;
        }
        self.bytes.push(END);
        let back = self.next - self.place(root).unwrap();
        self.number(back)
    }

    fn level(&mut self, l: u32) {
        let l = &self.db.levels[l as usize];
        self.number(l.floor());
        self.numbers([l.offsets().len()]);
        for &(p, k) in l.offsets() { self.number(p); self.number(k) }
    }
}

/// No tag of a term.
const END: u8 = u8::MAX;

#[cfg(test)]
mod tests {
    use super::*;
    const FUEL: u64 = 1000;

    /// The bytes for one declaration, or one data type, with `0` for constants
    /// from outside, or with `named` a hash that says which.
    fn spelled(db: &Arena, ids: std::ops::Range<u32>, sealed: bool, named: &dyn Fn(u32) -> u8) -> Vec<u8> {
        let mut speller = db.speller();
        speller.write(ids, sealed, &mut |id| [named(id); 32]).unwrap();
        speller.bytes
    }
    fn alone(db: &Arena, id: u32) -> Vec<u8> { spelled(db, id..id + 1, false, &|_| 0) }

    /// Neither the numbers of declarations nor those of terms matter, and of a
    /// constant only what stands for it.
    #[test]
    fn numbers_make_no_difference() {
        let build = |gap: u32| {
            let mut db = Arena::new(true);
            for _ in 0..gap { let x = db.literal(u64::from(gap)).unwrap(); db.make(Succ, &[x]).unwrap(); }
            db.leave(gap);
            let [nat, zero] = [Nat, Zero].map(|tag| db.make(tag, &[]).unwrap());
            db.add(0, Decl::Def(nat, zero), FUEL).unwrap();
            let one = db.constant(gap, &[]).unwrap();
            let one = db.make(Succ, &[one]).unwrap();
            assert_eq!(db.add(0, Decl::Def(nat, one), FUEL), Ok(gap + 1));
            db
        };
        let (near, far) = (build(0), build(3));
        assert_eq!(alone(&near, 1), alone(&far, 4));
        assert_eq!(spelled(&near, 1..2, false, &|id| 7 + id as u8), spelled(&far, 4..5, false, &|id| 4 + id as u8));
        assert_ne!(spelled(&near, 1..2, false, &|_| 7), spelled(&far, 4..5, false, &|_| 8));
        assert_ne!(alone(&near, 0), alone(&near, 1));
    }

    #[test]
    fn everything_about_a_definition_is_written() {
        let mut db = Arena::new(true);
        let [nat, zero] = [Nat, Zero].map(|tag| db.make(tag, &[]).unwrap());
        let one = db.literal(1).unwrap();
        for (params, decl) in [(0, Decl::Def(nat, zero)), (0, Decl::Def(nat, one)), (1, Decl::Def(nat, zero)), (0, Decl::Axiom(nat)), (0, Decl::Theorem(nat, one))] {
            db.add(params, decl, FUEL).unwrap();
        }
        let all: Vec<_> = (0..5).map(|id| alone(&db, id)).collect();
        for (i, j) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] { assert_ne!(all[i], all[j], "{i} and {j}"); }
        // Nobody can look at a proof, or at a body that was sealed.
        assert_eq!(all[3], all[4]);
        assert_eq!(spelled(&db, 0..1, true, &|_| 0), all[3]);
        assert!(db.speller().write(5..6, false, &mut |_| [0; 32]).is_err());
    }

    /// The type of a structure says nothing about its fields, which decide
    /// what is equal in it. So all of a data type is written together.
    #[test]
    fn a_data_type_is_more_than_its_name() {
        let block = |fields: &[Tag], eta: bool| {
            let mut db = Arena::new(true);
            let level = db.intern_level(&L::zero()).unwrap();
            let fields = fields.iter().map(|&tag| FieldDecl::Plain(if tag == Nat { db.make(Nat, &[]) } else { db.at_level(tag, level) }.unwrap())).collect();
            let ctors = vec![CtorDecl { fields, result_indices: vec![] }];
            let ids = db.add_ind(&IndBlock { eta, univ_params: 0, params: vec![], members: vec![IndDecl { indices: vec![], sort: L::zero(), ctors }] }, FUEL).unwrap();
            (spelled(&db, 0..1, false, &|_| 0), spelled(&db, ids, false, &|_| 0))
        };
        let [nat, unit, both, plain] = [block(&[Nat], true), block(&[Unit], true), block(&[Nat, Nat], true), block(&[Nat], false)];
        assert_eq!(nat.0, unit.0);
        for (a, b) in [(&nat, &unit), (&nat, &both), (&nat, &plain)] { assert_ne!(a.1, b.1); }
        assert_eq!(nat.1, block(&[Nat], true).1);
    }
}
