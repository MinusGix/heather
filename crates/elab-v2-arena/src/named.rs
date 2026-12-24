//! Tuples whose parts have names, `(out: A, errors: B)`. Such a type is the
//! library's `Pair::Named(names, A × B)`, which unfolds to `A × B`. So the
//! names are part of the type wherever it goes, and nothing has to know them
//! that only needs the pair.
//!
//! `names` is the text `out,errors` as a number, with the first byte lowest.
//! A part without a name is `_` there.
use super::*;

pub(super) const NAMED: &str = "Pair::Named";

/// How to reach a part of `n`: in `(a, b, c)`, `c` is `x.snd.snd`.
pub(super) fn steps(i: usize, n: usize) -> impl Iterator<Item = &'static str> {
    std::iter::repeat_n("snd", i).chain((i + 1 < n).then_some("fst"))
}

impl Arena {
    /// The names of the parts, and the type without them.
    pub(super) fn part_names(&mut self, module: &Module, mut ty: E) -> Result<Option<(Vec<String>, E)>> {
        let Some(named) = module.library(PAIR, NAMED) else { return Ok(None) };
        loop {
            self.tick(0)?;
            ty = self.beta(ty)?;
            let Global(id, _) = self.head_of(ty) else { return Ok(None) };
            if id == named {
                let (_, args) = self.head_args(ty);
                let &[names, plain] = &args[..] else { return Ok(None) };
                let names = self.solved(names);
                let Some(words) = self.words(self.get(names)) else { return Ok(None) };
                let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
                while bytes.last() == Some(&0) { bytes.pop(); }
                let Ok(text) = String::from_utf8(bytes) else { return Ok(None) };
                return Ok(Some((text.split(',').map(str::to_owned).collect(), plain)))
            }
            if module.families.contains_key(&id) { return Ok(None) }
            let next = self.unfold(module, ty)?;
            if next == ty { return Ok(None) }
            ty = next;
        }
    }
}

impl Elab<'_, '_> {
    /// A tuple type with names for its parts. If two are the same, the later
    /// one has the name.
    pub(super) fn with_names(&mut self, names: &[&str], ty: E) -> Result<E> {
        let names: Vec<_> = names.iter().enumerate()
            .map(|(i, name)| if name.starts_with('$') || names[i + 1..].contains(name) { "_" } else { name }).collect();
        if names.iter().all(|&n| n == "_") { return Ok(ty) }
        let words = names.join(",").as_bytes().chunks(8).map(|c| {
            let mut word = [0; 8];
            word[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(word)
        }).collect();
        let names = self.a.number(words)?;
        let names = self.a.put(names)?;
        let level = self.carrier_level(ty, 0)?;
        let sort = self.a.put(Sort(level))?;
        Ok(self.known_call(PAIR, NAMED, &[(names, E::NAT), (ty, sort)])?.0)
    }

    /// The part of `x` with this name, and its type.
    pub(super) fn named_part(&mut self, x: E, ty: E, field: &str, d: usize) -> Result<Option<(E, E)>> {
        let Some((names, plain)) = self.a.part_names(self.module, ty)? else { return Ok(None) };
        let Some(i) = names.iter().position(|n| n == field && field != "_") else { return Ok(None) };
        let mut found = (x, plain);
        for step in steps(i, names.len()) { found = self.part(found, step, d)? }
        Ok(Some(found))
    }

    /// Remembers which part of a value of type `ty` each pattern in
    /// `(errors: e, out: o)` is for.
    pub(super) fn order_parts(&mut self, pat: s::PatId, ty: E) -> Result<Option<std::rc::Rc<[s::PatId]>>> {
        let s::Pattern::Tuple(ps) = &self.ast[pat].kind else { return Ok(None) };
        if !self.by_name(ps) { return Ok(None) }
        if let Some(parts) = self.ordered.get(&pat) { return Ok(Some(parts.clone())) }
        let Some((names, _)) = self.a.part_names(self.module, ty)? else {
            let ty = self.a.whnf(self.module, ty, 0)?;
            let other = ps.iter().find(|&&p| matches!(self.ast[p].kind, s::Pattern::Field(n, _) if !matches!(self.ast[n.kind], "fst" | "snd")));
            if let Some(&p) = other && self.library_pair(ty)?.is_some() {
                return Err(tactics::err("the parts of this tuple have no names. Write their patterns in order, as `(x, y)`").at(self.ast[p].span))
            }
            return Ok(None)
        };
        let parts: std::rc::Rc<[_]> = self.by_label(("mk", "part", &names), names.len(), ps).map_err(|e| e.at(self.ast[pat].span))?.into();
        self.ordered.insert(pat, parts.clone());
        Ok(Some(parts))
    }

    /// `(out: a, errors: b)`, a tuple or the type of one.
    pub(super) fn named_tuple(&mut self, xs: &[Index], names: &[s::Name], d: usize) -> Result<(E, E)> {
        let texts: Vec<_> = names.iter().map(|n| self.ast[n.kind]).collect();
        if let Some(i) = (1..texts.len()).find(|&i| texts[i] != "_" && texts[..i].contains(&texts[i])) {
            return Err(tactics::err(format!("two parts of this tuple are called `{}`", texts[i])).at(names[i].span))
        }
        let mut parts = xs.iter().map(|&x| self.infer(x, d + 1)).collect::<Result<Vec<_>>>()?;
        let mut types = true;
        for &(_, ty) in &parts {
            let ty = self.a.whnf(self.module, ty, d)?;
            types &= matches!(self.a.get(ty), Sort(_));
        }
        let mut whole = parts.pop().ok_or("expected a tuple")?;
        while let Some(part) = parts.pop() {
            whole = if types { self.known_call(PAIR, "Pair", &[part, whole])? } else { self.paired(part, whole)? };
        }
        if !types { return Ok((whole.0, self.with_names(&texts, whole.1)?)) }
        let ty = self.with_names(&texts, whole.0)?;
        Ok((ty, whole.1))
    }

    /// `(out: a)`, which reads as `out` with its type.
    pub(super) fn one_part(&self, e: Box<Error>, (name, value): (s::Name, Index), ty: Index) -> Box<Error> {
        let X::Path(path) = &self.ast[value].kind else { return e };
        if self.ast[name.kind] != ":" || e.message != "expected type" { return e }
        let out = self.ast[path[0].kind];
        tactics::err(format!("`({out}: …)` gives the type of `{out}`, and this isn't a type. A tuple has two parts or more")).at(self.ast[ty].span)
    }

    /// Two tuples with the same parts under other names can be put in each
    /// other's place in the kernel, but it is most likely a mistake.
    pub(super) fn same_names(&mut self, found: E, expected: E) -> Result<()> {
        let (Global(id, _), Global(same, _)) = (self.a.head_of(found), self.a.head_of(expected)) else { return Ok(()) };
        if id != same || self.module.library(PAIR, NAMED) != Some(id) { return Ok(()) }
        let (Some((found, _)), Some((expected, _))) = (self.a.part_names(self.module, found)?, self.a.part_names(self.module, expected)?) else { return Ok(()) };
        if found == expected { Ok(()) } else { Err(self.other_names(&found.join(", "), &expected.join(", "))) }
    }

    pub(super) fn other_names(&self, found: &str, expected: &str) -> Box<Error> {
        tactics::err(format!("the parts of this tuple are called `{found}`, and here they have to be `{expected}`. Write a tuple with those names, or without any"))
    }
}
