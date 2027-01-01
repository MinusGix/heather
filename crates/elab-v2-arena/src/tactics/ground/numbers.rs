//! Claims about numbers, for `omega`.
use super::*;

/// How many steps from the goal the claims are that `omega` gets first.
const NEAR: [usize; 2] = [1, 2];

/// Numbers below this can be split on.
const SMALL: u64 = 8;

/// A linear sum in dependency order. The same subsum may occur many times.
#[derive(Clone, Copy)]
enum Addend {
    Constant(u64),
    Atom(Local),
    Next(usize),
    Both(usize, usize),
    Multiple(u64, usize),
}

/// Pass a parent's coefficient to its children. By the time we reach a
/// child we know the total weight of all its occurrences. Keep the first
/// occurrence order of the atoms for the proof of division with remainder.
fn coefficients(parts: &[Addend], out: &mut Vec<(u64, Local)>) -> Option<u64> {
    let mut weights = vec![0u64; parts.len()];
    *weights.last_mut()? = 1;
    let mut rest = 0u64;
    for (i, &part) in parts.iter().enumerate().rev() {
        let k = weights[i];
        match part {
            Addend::Constant(n) => rest = rest.checked_add(k.checked_mul(n)?)?,
            Addend::Atom(x) => out.push((k, x)),
            Addend::Next(j) => {
                rest = rest.checked_add(k)?;
                weights[j] = weights[j].checked_add(k)?;
            }
            Addend::Both(a, b) => {
                weights[a] = weights[a].checked_add(k)?;
                weights[b] = weights[b].checked_add(k)?;
            }
            Addend::Multiple(n, j) => weights[j] = weights[j].checked_add(k.checked_mul(n)?)?,
        }
    }
    out.reverse();
    Some(rest)
}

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
            let Some(proof) = self.arithmetic(s, goal)? else { return Ok(false) };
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
            for &e in &s.equations {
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
    pub(super) fn arithmetic(&mut self, s: &State, target: Local) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let empty = self.el.a.put(N::Empty(0))?;
        let own = self.is_number_claim(target);
        if let Some(proof) = self.constants(target)? { return Ok(proof) }
        let goal = if own { target } else { empty };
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
            if numbers[i].is_empty() && let Some(proof) = self.linear(s, empty, vec![facts[i]], false)? { return self.absurd(target, proof).map(Some) }
            let &[x] = &numbers[i][..] else { continue };
            let set: Vec<Fact> = facts.iter().zip(&numbers).filter(|(_, n)| n[..] == [x]).map(|(f, _)| *f).collect();
            if set.len() < 2 || set[0].prop != facts[i].prop { continue }
            if let Some(proof) = self.linear(s, empty, set, false)? { return self.absurd(target, proof).map(Some) }
        }
        let mut sets: Vec<(Vec<Fact>, bool)> = vec![];
        let mut taken = vec![false; facts.len()];
        let mut near: HashSet<Local> = HashSet::default();
        let mut seed = 0;
        // First what is near the goal, and then what is about other numbers: `i < n` and
        // `n < i + 1` can't both be, whatever the goal says.
        let mut own_now = own;
        if own { near.extend(self.numbers(goal)?.iter().copied()) }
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
                return self.absurd(target, proof).map(Some);
            }
            if self.gap && (own || open.is_empty()) { open = if own { vec![goal] } else { about } }
        }
        self.doubts = open;
        Ok(None)
    }

    /// Check in O(N) whether constant bounds on any single Nat term (e.g.
    /// `e < 48` and `65 <= e`, or `x = 3` and `x != 3`) already contradict each
    /// other, and if so close the branch immediately via `omega` on just those
    /// two facts before further case splits multiply the impossible branch.
    pub(super) fn contradicted_bounds(&mut self, s: &State) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let empty = self.el.a.put(N::Empty(0))?;
        let lit_of = |g: &Self, x: Local| -> Option<u64> {
            match g.el.a.get(x) {
                N::Zero => Some(0),
                N::Lit(n) => Some(n),
                _ => None,
            }
        };
        type Bounds = (Option<(u64, Fact)>, Option<(u64, Fact)>);
        let mut bounds: HashMap<Local, Bounds> = HashMap::default();
        let mut neqs: Vec<(Local, u64, Fact)> = vec![];
        let mut check_pair = |x: Local, lo: Option<(u64, Fact)>, hi: Option<(u64, Fact)>| -> Option<[Fact; 2]> {
            let entry = bounds.entry(x).or_insert((None, None));
            if let Some((c, f)) = lo && entry.0.is_none_or(|(old, _)| c > old) { entry.0 = Some((c, f)); }
            if let Some((c, f)) = hi && entry.1.is_none_or(|(old, _)| c < old) { entry.1 = Some((c, f)); }
            if let (Some((l, lf)), Some((h, hf))) = (entry.0, entry.1) && l > h {
                return Some([lf, hf]);
            }
            None
        };
        for &f in &s.facts {
            match self.el.a.get(f.prop) {
                N::App(..) => {
                    let (N::Global(id, _), args) = self.el.a.head_args(f.prop) else { continue };
                    let (Some(&k @ (Known::Le | Known::Lt)), &[a, b]) = (self.known.get(&id), &args[..]) else { continue };
                    match (lit_of(self, a), lit_of(self, b)) {
                        (Some(ca), Some(cb)) => {
                            if (ca > cb || (k == Known::Lt && ca == cb))
                                && let Some(proof) = self.linear(s, empty, vec![f], false)?
                            {
                                return self.absurd(s.goal, proof).map(Some);
                            }
                        }
                        (Some(c), None) => {
                            let lo = if k == Known::Le { Some(c) } else { c.checked_add(1) };
                            if let Some(lo) = lo && let Some(pair) = check_pair(b, Some((lo, f)), None)
                                && let Some(proof) = self.linear(s, empty, pair.to_vec(), false)?
                            {
                                return self.absurd(s.goal, proof).map(Some);
                            }
                        }
                        (None, Some(c)) => {
                            if k == Known::Lt && c == 0 {
                                if let Some(proof) = self.linear(s, empty, vec![f], false)? {
                                    return self.absurd(s.goal, proof).map(Some);
                                }
                            } else {
                                let hi = if k == Known::Le { c } else { c - 1 };
                                if let Some(pair) = check_pair(a, None, Some((hi, f)))
                                    && let Some(proof) = self.linear(s, empty, pair.to_vec(), false)?
                                {
                                    return self.absurd(s.goal, proof).map(Some);
                                }
                            }
                        }
                        (None, None) => {}
                    }
                }
                N::Id(ty, a, b) if ty == nat => {
                    let hit = match (lit_of(self, a), lit_of(self, b)) {
                        (Some(c), None) => check_pair(b, Some((c, f)), Some((c, f))),
                        (None, Some(c)) => check_pair(a, Some((c, f)), Some((c, f))),
                        _ => None,
                    };
                    if let Some(pair) = hit && let Some(proof) = self.linear(s, empty, pair.to_vec(), false)? {
                        return self.absurd(s.goal, proof).map(Some);
                    }
                }
                N::Pi(p, q) if matches!(self.el.a.get(q), N::Empty(_)) => {
                    if let N::Id(ty, a, b) = self.el.a.get(p) && ty == nat {
                        match (lit_of(self, a), lit_of(self, b)) {
                            (Some(c), None) => neqs.push((b, c, f)),
                            (None, Some(c)) => neqs.push((a, c, f)),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        for e in &s.equations {
            if e.ty != nat { continue }
            let f = Fact { prop: self.equal(nat, e.left, e.right)?, proof: e.proof };
            let hit = match (lit_of(self, e.left), lit_of(self, e.right)) {
                (Some(c), None) => check_pair(e.right, Some((c, f)), Some((c, f))),
                (None, Some(c)) => check_pair(e.left, Some((c, f)), Some((c, f))),
                _ => None,
            };
            if let Some(pair) = hit && let Some(proof) = self.linear(s, empty, pair.to_vec(), false)? {
                return self.absurd(s.goal, proof).map(Some);
            }
        }
        for (x, c, nf) in neqs {
            if let Some(&(Some((l, lf)), Some((h, hf)))) = bounds.get(&x) && l == c && h == c {
                let mut pair = vec![lf, nf];
                if hf.prop != lf.prop { pair.push(hf); }
                if let Some(proof) = self.linear(s, empty, pair, false)? {
                    return self.absurd(s.goal, proof).map(Some);
                }
            }
        }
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
            for &x in self.numbers(a.2)?.iter() { if x != a.2 && self.is_leaf(x) { parts.push(x) } }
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
        self.arithmetic(s, goal)
    }

    fn is_leaf(&self, x: Local) -> bool {
        !matches!(self.el.a.head_of(x), N::Global(id, _) if matches!(self.known.get(&id), Some(Known::Over | Known::Rest | Known::Minus)))
    }

    /// The numbers that a claim is about, also those inside quotients and such.
    pub(super) fn numbers(&mut self, x: Local) -> Result<std::rc::Rc<[Local]>> {
        if let Some(found) = self.numbers.get(&x) { return Ok(found.clone()) }
        let mut out = vec![];
        let mut seen = self.walks.start();
        self.atoms(x, &mut out, &mut seen)?;
        let mut next = 0;
        while let Some(&x) = out.get(next) {
            next += 1;
            let (N::Global(id, _), args) = self.el.a.head_args(x) else { continue };
            if let Some(Known::Over | Known::Rest | Known::Minus) = self.known.get(&id) {
                for a in args { self.atoms(a, &mut out, &mut seen)?; }
            }
        }
        let out: std::rc::Rc<[Local]> = out.into();
        self.numbers.insert(x, out.clone());
        Ok(out)
    }

    /// `more` says whether to add what is always true of the numbers.
    pub(super) fn linear(&mut self, s: &State, goal: Local, mut facts: Vec<Fact>, more: bool) -> Result<Option<Local>> {
        let nat = self.el.a.put(N::Nat)?;
        let mut props: Vec<Local> = facts.iter().map(|f| f.prop).collect();
        props.sort_by_key(|x| x.index());
        props.push(goal);
        let key = (more, props);
        if self.hopeless.contains(&key) { self.gap = self.gaps.contains(&key); return Ok(None) }

        let mut atoms = vec![];
        let mut seen = self.walks.start();
        for x in facts.iter().map(|f| f.prop).chain([goal]) { self.atoms(x, &mut atoms, &mut seen)?; }
        let mut next = 0;
        while more && let Some(&x) = atoms.get(next) {
            next += 1;
            for f in self.about(s, x)? { self.atoms(f.prop, &mut atoms, &mut seen)?; facts.push(f) }
        }
        self.gap = false;
        if self.has_model(&facts, goal, model::BRIEF)? {
            if self.less.is_empty() { self.hopeless.insert(key); }
            return Ok(None)
        }
        let mut ctx_tys = vec![nat; atoms.len()];
        for (i, f) in facts.iter().enumerate() {
            let t = self.abstracted(f.prop, &atoms)?;
            ctx_tys.push(self.el.a.shift(t, i as u32)?);
        }
        let target = self.abstracted(goal, &atoms)?;
        let target = self.el.a.shift(target, facts.len() as u32)?;
        // Another variable inside an atom's neighbour would be out of scope.
        for &t in &ctx_tys { if self.is_open(t)? { return Ok(None) } }
        if self.is_open(target)? { return Ok(None) }
        let proof = {
            let module = self.el.module;
            let Some(laws) = module.tactics.as_ref().and_then(|s| s.omega.as_ref()) else {
                module.asked.set(true);
                return Err(err("omega needs Nat arithmetic"));
            };
            let mark = self.el.a.mark();
            match heather_k1_omega::prove_large_in(self.el.a, laws, &ctx_tys, target, GAS) {
                Ok(proof) => Ok(proof),
                Err(OmegaError::Unsupported) => {
                    self.el.a.rollback(mark);
                    let ctx = ctx_tys.into_iter().map(|t| (None, t)).collect();
                    let old = std::mem::replace(self.el.ctx, ctx);
                    let res = self.el.kernel_term(target).and_then(|t| self.el.omega_unchecked(&t));
                    *self.el.ctx = old;
                    res
                }
                Err(OmegaError::Fuel) => {
                    self.el.a.rollback(mark);
                    Err(Error::kernel(k::Error::Fuel, "omega: exhausted fuel or structural limit"))
                }
                Err(OmegaError::Overflow) => {
                    self.el.a.rollback(mark);
                    Err(Error::kernel(k::Error::Overflow, "omega: arithmetic overflow"))
                }
                Err(OmegaError::Kernel(e)) => {
                    self.el.a.rollback(mark);
                    Err(e.into())
                }
                Err(OmegaError::Unproved(_) | OmegaError::Nonlinear) => {
                    self.el.a.rollback(mark);
                    Err(err("omega: unproved"))
                }
            }
        };
        let proof = match proof {
            Ok(proof) => proof,
            Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
            Err(_) => {
                self.gap = !self.has_model(&facts, goal, model::LONG)?;
                if self.less.is_empty() {
                    if self.gap { self.gaps.insert(key.clone()); }
                    self.hopeless.insert(key);
                }
                return Ok(None)
            }
        };
        // No law of `omega` has universes, so this needs no `copy`.
        atoms.extend(facts.iter().map(|f| f.proof));
        self.el.a.instantiate_domain(proof, &atoms).map(Some)
    }

    pub(super) fn binary_number_call(&self, t: Local) -> Option<(Known, Local, Local)> {
        let N::App(op, b) = self.el.a.get(t) else { return None };
        let N::App(op, a) = self.el.a.get(op) else { return None };
        let N::Global(id, _) = self.el.a.get(op) else { return None };
        Some((*self.known.get(&id)?, a, b))
    }

    fn sum_of(&mut self, x: Local, parts: &mut Vec<Addend>, seen: &mut HashMap<Local, usize>) -> Result<usize> {
        if let Some(&i) = seen.get(&x) { return Ok(i) }
        self.el.a.tick(0)?;
        let part = match self.el.a.get(x) {
            N::Lit(k) => Addend::Constant(k),
            N::Succ(n) => Addend::Next(self.sum_of(n, parts, seen)?),
            _ => match self.binary_number_call(x) {
                Some((Known::Plus, a, b)) => Addend::Both(self.sum_of(a, parts, seen)?, self.sum_of(b, parts, seen)?),
                Some((Known::Times, a, b)) => match (self.el.a.get(a), self.el.a.get(b)) {
                    (N::Lit(0), _) | (_, N::Lit(0)) => Addend::Constant(0),
                    (N::Lit(k), _) => Addend::Multiple(k, self.sum_of(b, parts, seen)?),
                    (_, N::Lit(k)) => Addend::Multiple(k, self.sum_of(a, parts, seen)?),
                    _ => Addend::Atom(x),
                },
                _ => Addend::Atom(x),
            },
        };
        let i = parts.len();
        parts.push(part);
        seen.insert(x, i);
        Ok(i)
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

    /// A number and a proof that it is not zero.
    fn positive(&mut self, s: &State, n: u64) -> Result<(Local, Option<Local>)> {
        let (zero, n) = (self.el.a.put(N::Lit(0))?, self.el.a.put(N::Lit(n))?);
        let claim = self.operation(Known::Lt, &[zero, n])?;
        Ok((n, self.arithmetic(s, claim)?))
    }

    /// The quotient or remainder of a sum by a constant, if the parts that are
    /// no multiples of it stay below it. This reads the fields of packed bytes.
    pub(super) fn digits(&mut self, s: &State, x: Local, k: Known, a: Local, b: Local) -> Result<Option<Equation>> {
        let N::Lit(d @ 1..) = self.el.a.get(b) else { return Ok(None) };
        let nat = self.el.a.put(N::Nat)?;
        let (mut sum, mut parts) = (vec![], vec![]);
        self.sum_of(a, &mut sum, &mut HashMap::default())?;
        let Some(rest) = coefficients(&sum, &mut parts) else { return Ok(None) };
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
        let Some(below) = self.arithmetic(s, below)? else { return Ok(None) };
        let product = self.operation(Known::Times, &[quotient, b])?;
        let product = self.value(product)?;
        let whole = self.operation(Known::Plus, &[product, remainder])?;
        let whole = self.equal(nat, whole, a)?;
        let Some(whole) = self.arithmetic(s, whole)? else { return Ok(None) };
        let both = self.number_law("div_mod_unique", &[a, b, quotient, remainder, whole, below])?;
        let (over, left) = (self.operation(Known::Over, &[a, b])?, self.operation(Known::Rest, &[a, b])?);
        let (p, q) = (self.equal(nat, over, quotient)?, self.equal(nat, left, remainder)?);
        let and = self.el.module.known("std::core::logic::And").or_else(|| self.el.module.known("And")).ok_or_else(|| err("ground: `And` is missing"))?;
        let part = self.global(and + if k == Known::Over { 2 } else { 3 })?;
        let proof = self.el.a.apply(part, &[p, q, both])?;
        let right = if k == Known::Over { quotient } else { remainder };
        Ok(Some(Equation { ty: nat, left: x, right, proof }))
    }

    /// What is true of a quotient or remainder by a constant.
    fn about(&mut self, s: &State, x: Local) -> Result<Vec<Fact>> {
        let (N::Global(id, _), args) = self.el.a.head_args(x) else { return Ok(vec![]) };
        let (Some(&k), &[a, b]) = (self.known.get(&id), &args[..]) else { return Ok(vec![]) };
        if k == Known::Number && let Some(law) = self.el.module.known("BitVec::to_nat_lt_pow") && let N::Lit(0..=64) = self.el.a.get(a) {
            let law = self.global(law)?;
            let two = self.el.a.put(N::Lit(2))?;
            let limit = self.operation(Known::Arithmetic, &[two, a])?;
            let limit = self.value(limit)?;
            return Ok(vec![Fact { prop: self.operation(Known::Lt, &[x, limit])?, proof: self.el.a.apply(law, &[a, b])? }]);
        }
        if k == Known::Minus {
            let nat = self.el.a.put(N::Nat)?;
            let mut out = vec![Fact { prop: self.operation(Known::Le, &[x, a])?, proof: self.number_law("sub_le", &[a, b])? }];
            // The rest depends on which one is larger.
            if self.less.contains(&x) { return Ok(out) }
            self.less.push(x);
            let claim = self.operation(Known::Le, &[b, a])?;
            let fits = self.arithmetic(s, claim);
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
    /// What counts as an atom is the same throughout this walk. A sum
    /// used twice contributes the same atoms in the same order both times.
    fn atoms(&mut self, x: Local, out: &mut Vec<Local>, seen: &mut Seen) -> Result<()> {
        if !seen.insert(x) { return Ok(()) }
        self.el.a.tick(0)?;
        match self.el.a.get(x) {
            N::Lit(_) | N::Big(_) | N::Zero | N::Nat | N::Empty(_) => return Ok(()),
            N::Succ(n) => return self.atoms(n, out, seen),
            N::Id(_, a, b) | N::Pi(a, b) => { self.atoms(a, out, seen)?; return self.atoms(b, out, seen) }
            N::App(..) if let Some((k, a, b)) = self.binary_number_call(x) => {
                let constant = |x| matches!(self.el.a.get(x), N::Lit(_) | N::Big(_));
                if matches!(k, Known::Le | Known::Lt | Known::Plus) || k == Known::Times && (constant(a) || constant(b)) {
                    self.atoms(a, out, seen)?;
                    return self.atoms(b, out, seen)
                }
            }
            _ => {}
        }
        out.push(x);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Addend::*, N, coefficients};
    use crate::solve::Arena;

    #[test]
    fn coefficients_include_every_use_of_a_shared_sum() {
        let mut a = Arena::default();
        a.reset();
        a.levels.raise(1000);
        let (x, y) = (a.put(N::Var(2)).unwrap(), a.put(N::Var(1)).unwrap());
        // s = x + (y + 1), and 3*s + (s + x) + 7.
        let parts = [Atom(x), Atom(y), Next(1), Both(0, 2), Multiple(3, 3), Both(3, 0), Both(4, 5), Constant(7), Both(6, 7)];
        let mut out = vec![];
        assert_eq!(coefficients(&parts, &mut out), Some(11));
        assert_eq!(out, [(5, x), (4, y)]);
        assert_eq!(coefficients(&[Atom(x), Multiple(u64::MAX, 0), Both(1, 1)], &mut vec![]), None);
        assert_eq!(coefficients(&[Constant(u64::MAX), Next(0)], &mut vec![]), None);
    }
}
