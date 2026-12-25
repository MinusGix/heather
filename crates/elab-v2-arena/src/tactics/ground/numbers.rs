//! Claims about numbers, for `omega`.
use super::*;

/// How many steps from the goal the claims are that `omega` gets first.
const NEAR: [usize; 2] = [1, 2];

/// Numbers below this can be split on.
const SMALL: u64 = 8;

impl Ground<'_, '_, '_> {
    /// Two terms that are the same but for numbers and words that are equal, and calls that have a name.
    pub(super) fn alike(&mut self, s: &State, ty: Local, x: Local, y: Local) -> Result<Option<Local>> {
        let mut parts = vec![];
        if !self.apart_in(s, x, y, &mut parts)? { return Ok(None) }
        let mut from = x;
        let mut proof = self.el.a.put(N::Refl(ty, x))?;
        for Equation { ty: of, left, right, proof: e } in parts {
            // `x` itself keeps its form.
            let motive = self.motive_of(of, left, |g, z, path| {
                let open = g.swapped_along(from, left, z, of, path)?;
                g.equal(ty, x, open)
            })?;
            proof = self.el.a.put(N::J(motive, proof, e))?;
            from = self.swapped_along(from, left, right, of, e)?;
        }
        Ok((from == y).then_some(proof))
    }

    /// Where two terms differ, with proofs that it is the same there.
    fn apart_in(&mut self, s: &State, x: Local, y: Local, out: &mut Vec<Equation>) -> Result<bool> {
        self.el.a.tick(0)?;
        if x == y || out.iter().any(|e| (e.left, e.right) == (x, y)) { return Ok(true) }
        if !self.el.a.is_closed(x) || !self.el.a.is_closed(y) { return Ok(false) }
        let nat = self.el.a.put(N::Nat)?;
        let ty = self.type_of(x)?;
        if ty == Some(nat) {
            let goal = self.equal(nat, x, y)?;
            let part = State { goal, ..s.clone() };
            let Some(proof) = self.arithmetic(&part)? else { return Ok(false) };
            out.push(Equation { ty: nat, left: x, right: y, proof });
            return Ok(true);
        }
        if let Some(ty) = ty && self.is_word(ty) {
            let Some(proof) = self.by_numbers(s, ty, x, y, Way::Obvious)? else { return Ok(false) };
            out.push(Equation { ty, left: x, right: y, proof });
            return Ok(true);
        }
        let ((f, a), (g, b)) = (self.el.a.head_args(x), self.el.a.head_args(y));
        if f != g {
            // `v ++ w := t` is known, and `t` is compared with another `++`.
            for e in s.equations.clone() {
                if e.right == x && !b.is_empty() && self.el.a.head_of(e.left) == g {
                    out.push(Equation { ty: e.ty, left: x, right: e.left, proof: self.turned(e.ty, e.left, e.proof)? });
                    return self.apart_in(s, e.left, y, out)
                }
                if e.right == y && !a.is_empty() && self.el.a.head_of(e.left) == f {
                    if !self.apart_in(s, x, e.left, out)? { return Ok(false) }
                    out.push(e);
                    return Ok(true)
                }
            }
            return Ok(false)
        }
        if a.is_empty() || a.len() != b.len() { return Ok(false) }
        for (a, b) in a.into_iter().zip(b) { if !self.apart_in(s, a, b, out)? { return Ok(false) } }
        Ok(true)
    }

    /// A proof of the goal, or of Empty, from what is known about numbers.
    pub(super) fn arithmetic(&mut self, s: &State) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let empty = self.el.a.put(N::Empty(0))?;
        let own = self.is_number_claim(s.goal);
        if let Some(proof) = self.constants(s.goal)? { return Ok(proof) }
        let goal = if own { s.goal } else { empty };
        if own && let Some(proof) = self.shown_before(goal) { return Ok(Some(proof)) }
        let mut facts: Vec<Fact> = s.facts.iter().copied().filter(|f| self.is_number_claim(f.prop)).collect();
        for e in &s.equations {
            if e.ty == nat { facts.push(Fact { prop: self.equal(nat, e.left, e.right)?, proof: e.proof }) }
        }
        // `omega` slows down with every claim, so it first gets only the ones
        // that share a number with the goal, or with such a claim. Without a
        // claim to prove, claims that share nothing can't contradict each other.
        let mut numbers = vec![];
        for f in &facts { numbers.push(self.numbers(f.prop)?) }
        // What is known about one number alone can already be impossible, and so
        // can a claim about none, such as `1 <= 0`.
        for i in 0..facts.len() {
            if numbers[i].is_empty() && let Some(proof) = self.linear(s, empty, vec![facts[i]], false)? { return self.absurd(s.goal, proof).map(Some) }
            let &[x] = &numbers[i][..] else { continue };
            let set: Vec<Fact> = facts.iter().zip(&numbers).filter(|(_, n)| n[..] == [x]).map(|(f, _)| *f).collect();
            if set.len() < 2 || set[0].prop != facts[i].prop { continue }
            if let Some(proof) = self.linear(s, empty, set, false)? { return self.absurd(s.goal, proof).map(Some) }
        }
        let mut sets: Vec<(Vec<Fact>, bool)> = vec![];
        let mut taken = vec![false; facts.len()];
        let mut near: HashSet<Local> = HashSet::default();
        let mut seed = 0;
        // First what is near the goal, and then what is about other numbers: `i < n` and
        // `n < i + 1` can't both be, whatever the goal says.
        let mut own_now = own;
        if own { near.extend(self.numbers(goal)?) }
        loop {
            if !own_now {
                while taken.get(seed) == Some(&true) { seed += 1; }
                if seed == facts.len() { break }
                near = numbers[seed].iter().copied().collect();
            }
            let mut set: Vec<usize> = vec![];
            for step in 0.. {
                let next: Vec<usize> = (0..facts.len()).filter(|&i| !taken[i] && numbers[i].iter().any(|x| near.contains(x))).collect();
                if next.is_empty() { break }
                if own_now && NEAR.contains(&step) { sets.push((set.iter().map(|&i| facts[i]).collect(), true)); }
                for &i in &next { taken[i] = true; near.extend(numbers[i].iter()); }
                set.extend(next);
            }
            if !own_now && set.is_empty() { taken[seed] = true; set.push(seed) }
            set.sort_unstable();
            sets.push((set.iter().map(|&i| facts[i]).collect(), own_now));
            own_now = false;
        }
        let mut open = vec![];
        for (set, own) in sets {
            let goal = if own { goal } else { empty };
            let about: Vec<Local> = set.iter().map(|f| f.prop).chain([goal]).collect();
            if let Some(proof) = self.linear(s, goal, set, true)? {
                if own { self.keep(goal, proof)?; return Ok(Some(proof)) }
                return self.absurd(s.goal, proof).map(Some);
            }
            if self.gap && (own || open.is_empty()) { open = if own { vec![goal] } else { about } }
        }
        self.doubts = open;
        Ok(None)
    }

    /// A small number whose value to try, for a claim that is out of reach of
    /// `omega`, as sums of fields of a word often are.
    pub(super) fn small_number(&mut self, s: &State, among: Vec<Local>) -> Result<Option<Wait>> {
        let nat = self.el.a.put(N::Nat)?;
        let mut small: Vec<(u64, u64, Local, Local)> = vec![];
        for x in among {
            if !self.el.a.is_closed(x) || s.index.contains_key(&x) || small.iter().any(|a| a.2 == x) || self.type_of(x)? != Some(nat) { continue }
            // What isn't below the last limit isn't below any.
            let Some(largest) = self.below(s, x, SMALL)? else { continue };
            let mut found = (SMALL, largest);
            for limit in 2..SMALL {
                if let Some(proof) = self.below(s, x, limit)? { found = (limit, proof); break }
            }
            small.push((found.0, self.size(x)?, x, found.1));
        }
        small.sort_by_key(|a| (a.0, a.1));
        let mut best = None;
        for &a in &small {
            // If its parts are small as well, their values tell this one.
            let mut parts = vec![];
            for x in self.numbers(a.2)? { if x != a.2 && self.is_leaf(x) { parts.push(x) } }
            if !parts.is_empty() && parts.iter().all(|x| small.iter().any(|a| a.2 == *x)) { continue }
            best = Some(a);
            break;
        }
        let Some((limit, _, x, less)) = best else { return Ok(None) };
        let term = if limit == 2 { self.call("Ground::bit", &[x, less])? } else {
            let last = self.el.a.put(N::Lit(limit - 1))?;
            self.call("Ground::last", &[x, last, less])?
        };
        let Some(ty) = self.type_of(term)? else { return Ok(None) };
        Ok(Some(Wait { term, ty: self.value(ty)?, rank: (false, 0, 0, 0) }))
    }

    fn below(&mut self, s: &State, x: Local, limit: u64) -> Result<Option<Local>> {
        let limit = self.el.a.put(N::Lit(limit))?;
        let goal = self.operation(Known::Lt, &[x, limit])?;
        self.proved(s, goal)
    }

    fn is_leaf(&self, x: Local) -> bool {
        !matches!(self.el.a.head_of(x), N::Global(id, _) if matches!(self.known.get(&id), Some(Known::Over | Known::Rest | Known::Minus)))
    }

    /// The numbers that a claim is about, also those inside quotients and such.
    pub(super) fn numbers(&mut self, x: Local) -> Result<Vec<Local>> {
        let mut out = vec![];
        self.atoms(x, &mut out)?;
        let mut next = 0;
        while let Some(&x) = out.get(next) {
            next += 1;
            let (N::Global(id, _), args) = self.el.a.head_args(x) else { continue };
            if let Some(Known::Over | Known::Rest | Known::Minus) = self.known.get(&id) {
                for a in args { self.atoms(a, &mut out)?; }
            }
        }
        Ok(out)
    }

    /// `more` says whether to add what is always true of the numbers.
    fn linear(&mut self, s: &State, goal: Local, mut facts: Vec<Fact>, more: bool) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let mut key: Vec<Local> = facts.iter().map(|f| f.prop).collect();
        key.sort_by_key(|x| x.index());
        key.push(goal);
        if self.hopeless.contains(&key) { self.gap = self.gaps.contains(&key); return Ok(None) }

        let mut atoms = vec![];
        for x in facts.iter().map(|f| f.prop).chain([goal]) { self.atoms(x, &mut atoms)?; }
        let mut next = 0;
        while more && let Some(&x) = atoms.get(next) {
            next += 1;
            for f in self.about(s, x)? { self.atoms(f.prop, &mut atoms)?; facts.push(f) }
        }
        self.gap = false;
        if self.has_model(&facts, goal, model::BRIEF)? { self.hopeless.insert(key); return Ok(None) }
        let mut ctx = vec![(None, nat); atoms.len()];
        for (i, f) in facts.iter().enumerate() {
            let t = self.abstracted(f.prop, &atoms)?;
            ctx.push((None, self.el.a.shift(t, i as u32)?));
        }
        let target = self.abstracted(goal, &atoms)?;
        let target = self.el.a.shift(target, facts.len() as u32)?;
        // Another variable inside an atom's neighbour would be out of scope.
        for &(_, t) in &ctx { if self.is_open(t)? { return Ok(None) } }
        if self.is_open(target)? { return Ok(None) }
        let old = std::mem::replace(self.el.ctx, ctx);
        let proof = self.el.kernel_term(target).and_then(|t| self.el.omega_unchecked(&t))
            .and_then(|p| self.el.a.proof(self.el.module, &p, &mut Default::default(), self.d));
        *self.el.ctx = old;
        let Ok(proof) = proof else {
            self.gap = !self.has_model(&facts, goal, model::LONG)?;
            if self.gap { self.gaps.insert(key.clone()); }
            self.hopeless.insert(key);
            return Ok(None)
        };
        // No law of `omega` has universes, so this needs no `copy`.
        atoms.extend(facts.iter().map(|f| f.proof));
        self.el.a.instantiate_domain(proof, &atoms).map(Some)
    }

    /// `x` as a sum of multiples, and what is left over.
    fn sum_of(&mut self, x: Local, times: u64, out: &mut Vec<(u64, Local)>, rest: &mut u64) -> Result<bool> {
        self.el.a.tick(0)?;
        let mut constant = |k: u64| match k.checked_mul(times).and_then(|k| rest.checked_add(k)) {
            Some(n) => { *rest = n; true }
            None => false,
        };
        match self.el.a.get(x) {
            N::Lit(k) => return Ok(constant(k)),
            N::Succ(n) => return Ok(constant(1) && self.sum_of(n, times, out, rest)?),
            N::App(..) => {
                let (h, args) = self.el.a.head_args(x);
                if let N::Global(id, _) = h && let [a, b] = args[..] {
                    let factor = |g: &Self, x| if let N::Lit(k) = g.el.a.get(x) { Some(k) } else { None };
                    match self.known.get(&id) {
                        Some(Known::Plus) => return Ok(self.sum_of(a, times, out, rest)? && self.sum_of(b, times, out, rest)?),
                        Some(Known::Times) => {
                            let (k, y) = match (factor(self, a), factor(self, b)) { (Some(k), _) => (k, b), (_, Some(k)) => (k, a), _ => (1, x) };
                            if y != x {
                                let Some(k) = k.checked_mul(times) else { return Ok(false) };
                                return if k == 0 { Ok(true) } else { self.sum_of(y, k, out, rest) };
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        match out.iter_mut().find(|(_, y)| *y == x) {
            Some((k, _)) => match k.checked_add(times) { Some(n) => *k = n, None => return Ok(false) },
            None => out.push((times, x)),
        }
        Ok(true)
    }

    fn sum(&mut self, parts: &[(u64, Local)], rest: u64) -> Result<Local> {
        let mut x = if rest == 0 && !parts.is_empty() { None } else { Some(self.el.a.put(N::Lit(rest))?) };
        for &(k, y) in parts.iter().rev() {
            let y = if k == 1 { y } else { let k = self.el.a.put(N::Lit(k))?; self.operation(Known::Times, &[k, y])? };
            x = Some(match x { Some(x) => self.operation(Known::Plus, &[y, x])?, None => y });
        }
        Ok(x.unwrap())
    }

    pub(super) fn operation(&mut self, k: Known, args: &[Local]) -> Result<Local> {
        let id = self.named(k).ok_or_else(|| err("ground: arithmetic is missing"))?;
        let f = self.global(id)?;
        self.el.a.apply(f, args)
    }

    fn number_law(&mut self, name: &str, args: &[Local]) -> Result<Local> {
        let id = self.el.module.known(&format!("std::num::nat::{name}")).or_else(|| self.el.module.known(name));
        let f = self.global(id.ok_or_else(|| err(format!("ground: `{name}` is missing")))?)?;
        self.el.a.apply(f, args)
    }

    /// A proof of a claim about numbers from the facts at hand.
    fn proved(&mut self, s: &State, goal: Local) -> Result<Option<Local>> { self.arithmetic(&State { goal, ..s.clone() }) }

    /// A number and a proof that it is not zero.
    fn positive(&mut self, s: &State, n: u64) -> Result<(Local, Option<Local>)> {
        let (zero, n) = (self.el.a.put(N::Lit(0))?, self.el.a.put(N::Lit(n))?);
        let claim = self.operation(Known::Lt, &[zero, n])?;
        Ok((n, self.proved(s, claim)?))
    }

    /// The quotient or remainder of a sum by a constant, if the parts that are
    /// no multiples of it stay below it. This reads the fields of packed bytes.
    pub(super) fn digits(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        let (N::Global(id, _), args) = self.el.a.head_args(x) else { return Ok(None) };
        let (Some(k @ (Known::Over | Known::Rest)), &[a, b]) = (self.known.get(&id).copied(), &args[..]) else { return Ok(None) };
        let N::Lit(d @ 1..) = self.el.a.get(b) else { return Ok(None) };
        let nat = self.el.a.put(N::Nat)?;
        let (mut parts, mut rest) = (vec![], 0);
        if !self.sum_of(a, 1, &mut parts, &mut rest)? { return Ok(None) }
        if parts.is_empty() { return Ok(None) }
        // Remainders and quotients of remainders and quotients.
        if let (N::Global(inner, _), args) = self.el.a.head_args(a) && let &[m, c] = &args[..] && let N::Lit(c @ 1..) = self.el.a.get(c) && d > 1 {
            let made = match (self.known.get(&inner).copied(), k) {
                (Some(Known::Rest), _) if c % d == 0 => {
                    let ((e, q), (_, p)) = (self.positive(s, c / d)?, self.positive(s, d)?);
                    let (Some(p), Some(q)) = (p, q) else { return Ok(None) };
                    if k == Known::Rest {
                        Some((self.operation(k, &[m, b])?, self.number_law("mod_mul_mod", &[m, b, e, p, q])?))
                    } else {
                        let inner = self.operation(Known::Over, &[m, b])?;
                        let right = self.operation(Known::Rest, &[inner, e])?;
                        let proof = self.number_law("div_mod_eq_mod_div", &[m, b, e, p, q])?;
                        Some((right, self.turned(nat, right, proof)?))
                    }
                }
                (Some(Known::Over), Known::Over) if c.checked_mul(d).is_some() => {
                    let ((c1, p), (_, q)) = (self.positive(s, c)?, self.positive(s, d)?);
                    let (Some(p), Some(q)) = (p, q) else { return Ok(None) };
                    let whole = self.el.a.put(N::Lit(c * d))?;
                    Some((self.operation(k, &[m, whole])?, self.number_law("div_div", &[m, c1, b, p, q])?))
                }
                _ => None,
            };
            if let Some((right, proof)) = made { return Ok(Some(Equation { ty: nat, left: x, right, proof })) }
        }
        let high: Vec<_> = parts.iter().filter(|p| p.0 / d != 0).map(|&(k, y)| (k / d, y)).collect();
        let low: Vec<_> = parts.iter().filter(|p| p.0 % d != 0).map(|&(k, y)| (k % d, y)).collect();
        let quotient = self.sum(&high, rest / d)?;
        let remainder = if high.is_empty() && rest / d == 0 { a } else { self.sum(&low, rest % d)? };
        let below = self.operation(Known::Lt, &[remainder, b])?;
        let Some(below) = self.proved(s, below)? else { return Ok(None) };
        let product = self.operation(Known::Times, &[quotient, b])?;
        let product = self.value(product)?;
        let whole = self.operation(Known::Plus, &[product, remainder])?;
        let whole = self.equal(nat, whole, a)?;
        let Some(whole) = self.proved(s, whole)? else { return Ok(None) };
        let both = self.number_law("div_mod_unique", &[a, b, quotient, remainder, whole, below])?;
        let (over, left) = (self.operation(Known::Over, &[a, b])?, self.operation(Known::Rest, &[a, b])?);
        let (p, q) = (self.equal(nat, over, quotient)?, self.equal(nat, left, remainder)?);
        let and = self.el.module.known("std::core::logic::And").or_else(|| self.el.module.known("And")).ok_or_else(|| err("ground: `And` is missing"))?;
        let part = self.global(and + if k == Known::Over { 2 } else { 3 })?;
        let proof = self.el.a.apply(part, &[p, q, both])?;
        let right = if k == Known::Over { quotient } else { remainder };
        Ok(Some(Equation { ty: nat, left: x, right, proof }))
    }

    /// The number `x` of a word that is a sum or a difference, where that fits.
    pub(super) fn word_sum(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        let (N::Global(f, _), args) = self.el.a.head_args(x) else { return Ok(None) };
        let (Some(Known::Number), &[width, word]) = (self.known.get(&f), &args[..]) else { return Ok(None) };
        let (N::Global(id, _), args) = self.el.a.head_args(word) else { return Ok(None) };
        let &[_, a, b, carry] = &args[..] else { return Ok(None) };
        if carry != self.truth[0] || self.less.contains(&x) { return Ok(None) }
        let is = |g: &Self, name| g.el.module.known(name) == Some(id);
        let sum = is(self, "BitVec::add_bits");
        if !sum && !is(self, "BitVec::sub_bits") { return Ok(None) }
        let Some(law) = self.el.module.known(if sum { "Word::sum_fits" } else { "Word::difference_fits" }) else { return Ok(None) };
        let (m, n) = (self.operation(Known::Number, &[width, a])?, self.operation(Known::Number, &[width, b])?);
        let (m, n) = (self.value(m)?, self.value(n)?);
        let right = self.operation(if sum { Known::Plus } else { Known::Minus }, &[m, n])?;
        let claim = if sum {
            let two = self.el.a.put(N::Lit(2))?;
            let limit = self.operation(Known::Arithmetic, &[two, width])?;
            let limit = self.value(limit)?;
            self.operation(Known::Lt, &[right, limit])?
        } else { self.operation(Known::Le, &[n, m])? };
        self.less.push(x);
        let fits = self.proved(s, claim);
        self.less.pop();
        let Some(fits) = fits? else { self.waiting_sums = true; return Ok(None) };
        let Some(is) = self.number_in(width, n)? else { return Ok(None) };
        let (nat, law) = (self.el.a.put(N::Nat)?, self.global(law)?);
        Ok(Some(Equation { ty: nat, left: x, right: self.value(right)?, proof: self.el.a.apply(law, &[width, a, b, n, is, fits])? }))
    }

    /// A proof that `n` is the number of the word it comes from. For a literal the kernel would add up the bits.
    fn number_in(&mut self, width: Local, n: Local) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let N::Lit(k) = self.el.a.get(n) else { return self.el.a.put(N::Refl(nat, n)).map(Some) };
        let (N::Lit(bits), Some(law)) = (self.el.a.get(width), self.el.module.known("Word::literal_value")) else { return Ok(None) };
        let j = u64::from(u64::BITS - k.leading_zeros());
        if j > bits { return Ok(None) }
        let (law, j) = (self.global(law)?, self.el.a.put(N::Lit(j))?);
        let yes = self.el.a.put(N::Refl(self.boolean, self.truth[1]))?;
        self.el.a.apply(law, &[j, width, n, yes, yes]).map(Some)
    }

    /// What is true of a quotient or remainder by a constant.
    fn about(&mut self, s: &State, x: Local) -> Result<Vec<Fact>> {
        let (N::Global(id, _), args) = self.el.a.head_args(x) else { return Ok(vec![]) };
        let (Some(&k), &[a, b]) = (self.known.get(&id), &args[..]) else { return Ok(vec![]) };
        if k == Known::Number && let Some(law) = self.el.module.known("BitVec::toNat_lt_pow") && let N::Lit(0..=64) = self.el.a.get(a) {
            let law = self.global(law)?;
            let two = self.el.a.put(N::Lit(2))?;
            let limit = self.operation(Known::Arithmetic, &[two, a])?;
            let limit = self.value(limit)?;
            let mut out = vec![Fact { prop: self.operation(Known::Lt, &[x, limit])?, proof: self.el.a.apply(law, &[a, b])? }];
            if let Some(e) = self.word_sum(s, x)? { out.push(Fact { prop: self.equal(e.ty, x, e.right)?, proof: e.proof }); }
            return Ok(out);
        }
        if k == Known::Minus {
            let nat = self.el.a.put(N::Nat)?;
            let mut out = vec![Fact { prop: self.operation(Known::Le, &[x, a])?, proof: self.number_law("sub_le", &[a, b])? }];
            // The rest depends on which one is larger.
            if self.less.contains(&x) { return Ok(out) }
            self.less.push(x);
            let claim = self.operation(Known::Le, &[b, a])?;
            let fits = self.proved(s, claim);
            self.less.pop();
            if let Some(fits) = fits? {
                let sum = self.operation(Known::Plus, &[x, b])?;
                out.push(Fact { prop: self.equal(nat, sum, a)?, proof: self.number_law("sub_add_cancel", &[b, a, fits])? });
            }
            return Ok(out);
        }
        let constant = |g: &Self, x| matches!(g.el.a.get(x), N::Lit(_) | N::Big(_));
        if !constant(self, b) { return Ok(vec![]) }
        let nat = self.el.a.put(N::Nat)?;
        match k {
            Known::Over | Known::Rest => {
                let node = self.el.a.get(b);
                if matches!(node, N::Lit(0)) { return Ok(vec![]) }
                let less = self.el.a.pred(node)?;
                let (over, rest) = (self.operation(Known::Over, &[a, b])?, self.operation(Known::Rest, &[a, b])?);
                let whole = self.operation(Known::Times, &[b, over])?;
                let whole = self.operation(Known::Plus, &[whole, rest])?;
                Ok(vec![
                    Fact { prop: self.equal(nat, whole, a)?, proof: self.call("Ground::divided", &[a, b])? },
                    Fact { prop: self.operation(Known::Lt, &[rest, b])?, proof: self.call("Ground::rest", &[a, less])? },
                ])
            }
            _ => Ok(vec![]),
        }
    }

    /// A claim about two constants. Counting up to them would take `omega`
    /// as many steps as the smaller one says.
    fn constants(&mut self, goal: Local) -> Result<Option<Option<Local>>> {
        let (N::Global(id, _), args) = self.el.a.head_args(goal) else { return Ok(None) };
        let (Some(&k @ (Known::Lt | Known::Le)), &[a, b]) = (self.known.get(&id), &args[..]) else { return Ok(None) };
        let (N::Lit(x), N::Lit(y)) = (self.el.a.get(a), self.el.a.get(b)) else { return Ok(None) };
        if x > y || k == Known::Lt && x == y { return Ok(Some(None)) }
        if k == Known::Le || x != 0 { return Ok(None) }
        let less = self.el.a.put(N::Lit(y - 1))?;
        self.call("Ground::positive", &[less]).map(|p| Some(Some(p)))
    }

    pub(super) fn is_number_claim(&self, x: Local) -> bool {
        match self.el.a.get(x) {
            N::Pi(p, q) => self.is_order(p) && matches!(self.el.a.get(q), N::Empty(_)),
            _ => self.is_order(x),
        }
    }

    /// The parts of a claim that are numbers but not sums.
    fn atoms(&mut self, x: Local, out: &mut Vec<Local>) -> Result<()> {
        self.el.a.tick(0)?;
        match self.el.a.get(x) {
            N::Lit(_) | N::Big(_) | N::Zero | N::Nat | N::Empty(_) => return Ok(()),
            N::Succ(n) => return self.atoms(n, out),
            N::Id(_, a, b) | N::Pi(a, b) => { self.atoms(a, out)?; return self.atoms(b, out) }
            N::App(..) => {
                let (h, args) = self.el.a.head_args(x);
                if let N::Global(id, _) = h && let [a, b] = args[..] {
                    let constant = |g: &Self, x| matches!(g.el.a.get(x), N::Lit(_) | N::Big(_));
                    match self.known.get(&id) {
                        Some(Known::Le | Known::Lt | Known::Plus) => { self.atoms(a, out)?; return self.atoms(b, out) }
                        Some(Known::Times) if constant(self, a) || constant(self, b) => { self.atoms(a, out)?; return self.atoms(b, out) }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        if !out.contains(&x) { out.push(x) }
        Ok(())
    }
}
