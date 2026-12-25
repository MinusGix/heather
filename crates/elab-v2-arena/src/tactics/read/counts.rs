//! Numbers in a struct. A vector in the source counts in ℕ:
//!
//! ```heather
//! struct RawVec<A> { room: ℕ, places: Slots<A, room>, used: ℕ, fits: used <= room, … }
//! ```
//!
//! No register holds a number, but the struct itself says how large these are. `room` is how many places the block
//! has, and the block knows that. And `used` is at most as much, and every block that is there has fewer places
//! than a word can count. So `used` is kept as the word `ofNat(used)`, and that word means `used`.
//!
//! `omega` finds both, from the proofs in the struct, once for each type. A number of which nothing in the struct
//! says how large it is has no place, and a function that takes or gives one is refused.
use super::*;

/// What a field in ℕ is in registers.
#[derive(Clone)]
pub(super) enum Count {
    /// Another part of the struct has this length: `λ x. len(part(x))`, and `λ x. len(part(x)) == field(x)`.
    Length { len: Fun, is: Fun },
    /// A word of its own. `λ x small…. field(x) < 2 ^ 64`, where the others say that the long parts fit in memory.
    Word { few: Fun },
    Unknown,
}

/// A number that is in registers now.
#[derive(Clone)]
pub(super) enum Counted {
    Length { len: Fun, m: Fun, is: Fun },
    /// `why` says that the word `x` holds `m`.
    Word { x: Fun, m: Fun, at: usize, why: Reason },
}

impl Reader<'_, '_, '_> {
    fn is_number(&mut self, ty: Local) -> Result<bool> {
        let ty = self.t.whnf(ty)?;
        Ok(matches!(self.t.el.a.get(ty), N::Nat))
    }

    /// What each field of this struct is, if one of them is a number. Otherwise there is nothing in it.
    pub(super) fn counts(&mut self, ty: Local) -> Result<Rc<Vec<Count>>> {
        let ty = self.t.whnf(ty)?;
        let N::Global(id, _) = self.t.el.a.head_of(ty) else { return Ok(Rc::default()) };
        if !self.t.el.module.families.get(&id).is_some_and(|f| f.eta) { return Ok(Rc::default()) }
        let key = self.t.name(ty)?;
        if let Some(counts) = self.counts_kept.get(&key) { return Ok(counts.clone()) }
        let counts = Rc::new(self.how_counted(ty)?);
        self.counts_kept.insert(key, counts.clone());
        Ok(counts)
    }

    fn how_counted(&mut self, ty: Local) -> Result<Vec<Count>> {
        self.t.ctx.push(ty);
        let (x, ty) = (self.t.var(0)?, self.t.shift(ty, 1)?);
        let fields = self.fields(ty, x)?.unwrap_or_default();
        let mut numbers = vec![];
        for &(_, ty) in &fields { numbers.push(self.is_number(ty)?); }
        if !numbers.contains(&true) { self.t.ctx.pop(); return Ok(vec![]) }
        // What the struct says, and its parts that have a length.
        let (mut claims, mut long) = (vec![], vec![]);
        for (&(x, ty), &number) in fields.iter().zip(&numbers) {
            if number { continue }
            self.sayings(x, ty, &mut claims)?;
            for (part, t) in self.parts(ty, x)? { if matches!(t, Ty::Buffer(_) | Ty::Block(_)) { long.push((part, t)); } }
        }
        let mut out = vec![];
        for (&(m, _), number) in fields.iter().zip(numbers) { out.push(if number { self.counted_by(m, &claims, &long)? } else { Count::Unknown }); }
        self.t.ctx.pop();
        Ok(out)
    }

    fn counted_by(&mut self, m: Local, claims: &[(Local, Local)], long: &[(Local, Ty)]) -> Result<Count> {
        let nat = self.t.put(N::Nat)?;
        for &(part, t) in long {
            let len = self.length_of(part, t)?;
            let same = self.t.put(N::Id(nat, len, m))?;
            if let Some(is) = self.by_omega(claims, same)? {
                let len = self.function_of_last(len)?;
                return Ok(Count::Length { len, is: self.function_of_last(is)? })
            }
        }
        for (j, &(part, t)) in long.iter().enumerate() {
            let small = self.is_small_part(part, t)?;
            let small = self.t.shift(small, j)?;
            self.t.ctx.push(small);
        }
        let n = long.len();
        let mut claims = claims.iter().map(|&(h, says)| Ok((self.t.shift(h, n)?, self.t.shift(says, n)?))).collect::<Result<Vec<_>>>()?;
        for (j, &(part, t)) in long.iter().enumerate() {
            let small = self.is_small_part(part, t)?;
            claims.push((self.t.var(n - 1 - j)?, self.t.shift(small, n)?));
        }
        let m = self.t.shift(m, n)?;
        let few = self.fits_a_word(m)?;
        let found = self.by_omega(&claims, few)?;
        let Some(mut few) = found else { for _ in long { self.t.ctx.pop(); } return Ok(Count::Unknown) };
        for _ in long { few = self.t.leave(few)?; }
        Ok(Count::Word { few: self.function_of_last(few)? })
    }

    /// `x` as a function of the last entry of the context, which stays there.
    fn function_of_last(&mut self, x: Local) -> Result<Fun> {
        let last = *self.t.ctx.last().unwrap();
        let f = self.t.leave(x)?;
        let f = self.t.name(f)?;
        self.t.ctx.push(last);
        Ok(f)
    }

    fn length_of(&mut self, part: Local, t: Ty) -> Result<Local> {
        let ty = self.t.val(t)?;
        let ty = self.t.whnf(ty)?;
        let (_, of) = self.t.el.a.head_args(ty);
        let len = self.t.known("List::len")?;
        let len = self.t.global_id(len)?;
        self.t.apply(len, &[of[0], part])
    }

    /// `len(part) < 2 ^ 64`, as `omega` can read it.
    fn is_small_part(&mut self, part: Local, t: Ty) -> Result<Local> {
        let len = self.length_of(part, t)?;
        self.fits_a_word(len)
    }

    /// `m < 2 ^ 64`: what [`Form::counted`] asks for.
    fn fits_a_word(&mut self, m: Local) -> Result<Local> {
        let id = self.t.id("Form::counted");
        let asks = self.statement(id)?.0[1];
        self.t.sub(asks, m)
    }

    /// The proofs in a value, each with what it says.
    fn sayings(&mut self, x: Local, ty: Local, out: &mut Vec<(Local, Local)>) -> Result<()> {
        if self.machine(ty)?.is_some() || self.is_number(ty)? { return Ok(()) }
        if let Some(fields) = self.fields(ty, x)? {
            for (x, ty) in fields { self.sayings(x, ty, out)?; }
            return Ok(())
        }
        // `¬P` and `∀ i < n, …` say nothing about how large a number is.
        let open = self.t.whnf(ty)?;
        if !matches!(self.t.el.a.get(open), N::Pi(..) | N::Sort(_)) && self.speaks(ty, false)?.is_none() { out.push((x, ty)); }
        Ok(())
    }

    /// A proof by `omega` from these.
    fn by_omega(&mut self, claims: &[(Local, Local)], goal: Local) -> Result<Option<Local>> {
        let level = self.t.level();
        for (j, &(_, says)) in claims.iter().enumerate() { let says = self.t.shift(says, j)?; self.t.ctx.push(says); }
        let goal = self.t.shift(goal, claims.len())?;
        let d = self.t.d;
        // The declaration begins again if `omega` has to have more loaded.
        let mut more = None;
        let found = self.searched(goal, |el| el.by_call("omega", &[], goal, d).inspect_err(|e| if e.wants_more() { more = Some(e.clone()); }))?;
        if let Some(e) = more { self.t.el.module.asked.set(true); return Err(e) }
        let Ok(mut proof) = found else { self.t.ctx.truncate(level); return Ok(None) };
        for _ in claims { proof = self.t.leave(proof)?; }
        let given: Vec<_> = claims.iter().map(|c| c.0).collect();
        self.t.apply(proof, &given).map(Some)
    }

    // In scope.

    /// Note what the numbers in `x` are, now that its parts are in these places.
    pub(super) fn count_fields(&mut self, x: Local, ty: Local, at: &[(usize, Ty)]) -> Result<()> {
        let counts = self.counts(ty)?;
        if counts.is_empty() { return Ok(()) }
        let parts = self.parts(ty, x)?;
        let mut given = vec![Reason::Is(self.t.name(x)?)];
        for (&(part, t), at) in parts.iter().zip(at) {
            if matches!(t, Ty::Buffer(_) | Ty::Block(_)) { given.push(Reason::Small(at.0, t, self.t.name(part)?)); }
        }
        let given: Rc<Vec<_>> = given.into();
        let fields = self.fields(ty, x)?.unwrap();
        // Each part is one of a field, in the same order.
        let mut from = 0;
        for (&(m, ty), count) in fields.iter().zip(counts.iter()) {
            let counted = match count {
                Count::Length { len, is } => {
                    let (len, is) = (self.of(*len, x)?, self.of(*is, x)?);
                    Counted::Length { len: self.t.name(len)?, m: self.t.name(m)?, is: self.t.name(is)? }
                }
                Count::Word { few } => {
                    let word = self.word_for(m)?;
                    let held = Held { term: self.key(word)?, at: vec![at[from]] };
                    // The rules for sums write `bits(w64)` where others write 64.
                    let (w, of) = (self.t.width(Width::W64)?, self.t.known("BitVec::ofNat")?);
                    let (bits, of) = (self.t.call("bits", &[w])?, self.t.global_id(of)?);
                    let other = self.t.apply(of, &[bits, m])?;
                    let (m, other) = (self.t.name(m)?, self.key(other)?);
                    self.note(other, held.clone());
                    self.note(held.term, held);
                    from += 1;
                    let why = Reason::By(self.t.global("Form::counted")?, vec![Reason::Is(m), Reason::Of(*few, given.clone())].into());
                    Counted::Word { x: self.t.name(word)?, m, at: at[from - 1].0, why }
                }
                Count::Unknown => { from += self.parts(ty, m)?.len(); continue }
            };
            // `used` of a vector that was just made is `used + 1` of the one before it.
            let plain = self.taken_out(m)?;
            for m in [m, plain] {
                let key = self.key(m)?;
                let bare = self.bare(key);
                let old = self.counted.insert(bare, counted.clone());
                self.log.push(Undo::Counted(bare, old));
            }
        }
        Ok(())
    }

    /// A function of the last entry of the context, for `x`.
    fn of(&mut self, f: Fun, x: Local) -> Result<Local> {
        let f = self.t.at(f)?;
        let y = self.t.apply(f, &[x])?;
        let y = self.t.el.a.beta(y)?;
        self.t.copy(y)
    }

    /// `ofNat(m)`, the word for a number.
    pub(super) fn word_for(&mut self, m: Local) -> Result<Local> {
        let (of, bits) = (self.t.known("BitVec::ofNat")?, self.t.number(64)?);
        let of = self.t.global_id(of)?;
        self.t.apply(of, &[bits, m])
    }

    /// The word that holds the number `m`, if `m` is one of a struct. If not, `m` is what that field was made of.
    pub(super) fn count_of(&mut self, m: Local, line: &mut Line) -> Result<std::result::Result<forms::Number, Local>> {
        let mut m = m;
        for _ in 0..64 {
            let key = self.key(m)?;
            let bare = self.bare(key);
            if let Some(counted) = self.counted.get(&bare).cloned() { return self.count_as_number(counted, line).map(Ok) }
            // `v.len()` is `v.used`.
            let field = self.opened_to_field(m)?;
            if field != m { m = field; continue }
            let (N::Global(field, ls), args) = self.t.el.a.head_args(m) else { break };
            let Some(&(of, _)) = self.t.el.module.observations.get(&field) else { break };
            let params = self.t.el.module.modes.get(&of).map_or(0, Vec::len);
            if args.len() != params + 1 { break }
            let ty = self.t.put(N::Global(of, ls))?;
            let ty = self.t.apply(ty, &args[..params])?;
            if self.counts(ty)?.is_empty() { break }
            // The struct may have another name where it is in registers, or not be there yet.
            let next = match self.view(self.t.exp(args[params]), line)? {
                View::Make { fields, .. } => self.t.term(&fields[(field - of - 2) as usize])?,
                view => {
                    let x = if let View::Held(_) | View::Run(..) = view { let held = self.value_of(view, ty, line)?; self.held(held.term)? } else { self.view_term(&view)? };
                    let head = self.t.put(N::Global(field, ls))?;
                    let head = self.t.apply(head, &args[..params])?;
                    self.t.apply(head, &[x])?
                }
            };
            if next == m { break }
            m = next;
        }
        Ok(Err(m))
    }

    /// The field that a number is by definition, or the number as it stands.
    fn opened_to_field(&mut self, m: Local) -> Result<Local> {
        let module = self.t.el.module;
        let N::Global(id, _) = self.t.el.a.head_of(m) else { return Ok(m) };
        if module.observations.contains_key(&id) || forms::holds_numbers(&self.rules, id) { return Ok(m) }
        let (rules, sums) = (&self.rules, self.sums_and_words());
        let stop = |id: u32| sums.contains(&Some(id)) || module.observations.contains_key(&id) || forms::holds_numbers(rules, id);
        let open = self.t.el.a.expose(module, m, &stop, self.t.d)?;
        let is_field = matches!(self.t.el.a.head_of(open), N::Global(id, _) if module.observations.contains_key(&id));
        if is_field { self.t.copy(open) } else { Ok(m) }
    }

    /// The struct that this number is a field of, by its name.
    pub(super) fn counted_in(&self, m: Local) -> Option<String> {
        let N::Global(field, _) = self.t.el.a.head_of(m) else { return None };
        let &(of, _) = self.t.el.module.observations.get(&field)?;
        self.t.el.module.display_name(of).map(|name| name.to_string())
    }

    fn count_as_number(&mut self, counted: Counted, line: &mut Line) -> Result<forms::Number> {
        Ok(match counted {
            Counted::Word { x, m, at, why } => forms::Number { m: self.held(Key::Fun(m))?, x: self.held(Key::Fun(x))?, width: Width::W64, at, why },
            Counted::Length { len, m, is } => {
                let len = self.t.at(len)?;
                let found = self.number(&self.t.src(len), Some(Width::W64), line)?;
                let mut whys = vec![];
                for y in [found.x, found.m] { whys.push(Reason::Is(self.t.name(y)?)); }
                whys.extend([Reason::Is(m), found.why, Reason::Is(is)]);
                forms::Number { m: self.held(Key::Fun(m))?, why: Reason::By(self.t.global("Form::counted_as")?, whys.into()), ..found }
            }
        })
    }
}
