//! Head reduction for conversion only. Keep the original terms for K1.
use super::*;

/// How many steps to take after a declaration asked for an import.
const LAST: usize = 20_000;

impl Arena {
    #[inline]
    /// The type of a call's next argument, and of the rest. A filled hole in
    /// them stays, since a later argument can still give it a plainer name.
    pub(super) fn function(&mut self, module: &Module, t: E, d: usize) -> Result<(E, E)> {
        if let Pi(a, b) = self.get(t) { return Ok((a, b)) }
        let head = self.whnf(module, t, d)?;
        let Pi(a, b) = self.get(head) else { return Err("expected function".into()) };
        Ok((a, b))
    }
    pub(super) fn whnf(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        // It may still find more that is missing, but not at any price: a
        // search can go far astray without an instance that it needs.
        if module.lacks_import() { self.levels.leave(LAST) }
        let original = self.zonk(x)?;
        match self.get(original) {
            App(..) | Global(..) | Fst(_) | Snd(_) | ElimNat(..) | J(..) | ElimSquash(..) | UnsquashEmpty(_) => {
                if let Some(found) = self.head_found(original) { return Ok(found) }
                let key = match self.head_of(original) {
                    Global(id, ls) if ls != 0 && (matches!(module.definitions.get(id as usize), Some(Some(_))) || module.observations.contains_key(&id)) => {
                        let cs = self.levels.canonical_args(ls)?;
                        if cs == ls { original } else {
                            let (_, args) = self.head_args(original);
                            let head = self.put(Global(id, cs))?;
                            self.apply(head, &args)?
                        }
                    }
                    _ => original,
                };
                if key != original && let Some(found) = self.head_found(key) {
                    let result = if found == key { original } else { found };
                    self.remember_head(original, result);
                    return Ok(result);
                }
                let found = self.reduce_head(module, key, d).or_else(|e| match &*e.message {
                    "depth" => self.ask_head(module, key)?.ok_or(e),
                    _ => Err(e),
                })?;
                self.remember_head(key, found);
                let result = if found == key { original } else { found };
                if key != original { self.remember_head(original, result); }
                Ok(result)
            }
            _ => Ok(original),
        }
    }

    /// A function with as many of its arguments put in as it has binders. They
    /// are on a stack, the first one last. All go in at once, or each of them
    /// would rewrite the body again.
    fn applied(&mut self, mut f: E, args: &mut Vec<E>) -> Result<E> {
        let mut left = args.len();
        while left > 0 && let Lam(_, body) = self.get(f) { (f, left) = (body, left - 1) }
        args[left..].reverse();
        let y = self.instantiate(f, &args[left..])?;
        args.truncate(left);
        Ok(y)
    }
    /// Instantiate an applied motive without unfolding any definition.
    pub(super) fn beta(&mut self, x: E) -> Result<E> {
        let mut head = self.zonk(x)?;
        let mut args = vec![];
        loop {
            match self.get(head) {
                App(f, x) => { args.push(x); head = f }
                Lam(..) if !args.is_empty() => head = self.applied(head, &mut args)?,
                _ => { args.reverse(); return self.apply(head, &args) }
            }
        }
    }

    /// Beta-reduce only solved metavariables at the head without zonking inner metas
    /// or descending into a solved meta's abstracted context lambda domains.
    pub(super) fn filled_head_shallow(&mut self, mut x: E) -> Result<E> {
        loop {
            self.tick(0)?;
            x = self.solved(x);
            let mut head = x;
            let mut args = vec![];
            while let App(f, a) = self.get(head) { args.push(a); head = f; }
            let solved = self.solved(head);
            if solved == head || !matches!(self.get(solved), Lam(..)) { return Ok(x) }
            let head = self.applied(solved, &mut args)?;
            args.reverse();
            x = self.apply(head, &args)?;
        }
    }

    /// `x` after the steps that are plain to see: arguments put into a function,
    /// a `match` on a constructor, and a part of a pair that is written out.
    /// No definition is unfolded.
    pub(super) fn plain(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        let x = self.zonk(x)?;
        self.plain_in(module, x, &mut HashMap::default(), d)
    }

    fn plain_in(&mut self, module: &Module, x: E, done: &mut HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = done.get(&x) { return Ok(y) }
        self.tick(d)?;
        let node = self.get(x).map(|part, _| self.plain_in(module, part, done, d + 1))?;
        // A binder keeps the name that the source gave it.
        let mut y = if node == self.get(x) { x } else { let name = self.labelled(x); self.binder(node, name)? };
        if let Some(next) = self.plain_step(module, y, d)? { y = self.plain_in(module, next, done, d + 1)?; }
        done.insert(x, y);
        Ok(y)
    }

    pub(super) fn plain_step(&mut self, module: &Module, x: E, d: usize) -> Result<Option<E>> {
        if let Fst(p) | Snd(p) = self.get(x) {
            let Pair(_, a, b) = self.get(p) else { return Ok(None) };
            return Ok(Some(if matches!(self.get(x), Fst(_)) { a } else { b }))
        }
        if !matches!(self.get(x), App(..) | ElimNat(..)) { return Ok(None) }
        let (head, mut args) = self.head_args(x);
        // Not for a number like 1000, which would take that many steps.
        if let ElimNat(m, base, step, n) = head {
            let arm = match self.get(n) {
                Zero | Lit(0) => base,
                Succ(n) => { let before = self.put(ElimNat(m, base, step, n))?; self.apply(step, &[n, before])? }
                _ => return Ok(None),
            };
            return self.apply(arm, &args).map(Some)
        }
        if let Lam(..) = head { return self.beta(x).map(Some) }
        let built = |a: &Self, x: E| matches!(a.head_args(x).0, Global(id, _) if module.built_by(id).is_some());
        let major = match head {
            Rec(id, _) => Self::major(module, id),
            Global(id, _) => module.observations.get(&id).map(|(of, _)| &module.families[of])
                .filter(|family| family.eta && !family.class).map(|family| family.params.len() + family.indices),
            _ => None,
        };
        if !major.and_then(|i| args.get(i)).is_some_and(|&x| built(self, x)) { return Ok(None) }
        args.reverse();
        let next = match head {
            Rec(id, level) => self.iota(module, id, level, &mut args, d)?,
            Global(id, _) => self.observe(module, id, module.observations[&id], &mut args, d)?,
            _ => None,
        };
        let Some(next) = next else { return Ok(None) };
        args.reverse();
        self.apply(next, &args).map(Some)
    }

    /// Open the name at the head of `x`, or take the field that it asks for, and no more than that.
    /// `laws.monoid.unit` is `BitVec::of_nat(0)` then, and not yet what that computes to. A field of
    /// what a loop gives stays as it is, since finding it would run the loop.
    pub(super) fn open_once(&mut self, module: &Module, x: E) -> Result<E> {
        let (Global(id, _), args) = self.head_args(x) else { return Ok(x) };
        let Some(&(of, _)) = module.observations.get(&id) else { return self.unfold(module, x) };
        let params = module.families[&of].params.len();
        let Some(&(mut record)) = args.get(params) else { return Ok(x) };
        loop {
            self.tick(0)?;
            let (head, given) = self.head_args(record);
            let opened = match head {
                Global(ctor, _) if module.built_by(ctor) == Some(of) => {
                    let Some(&field) = given.get(params + (id - of - 2) as usize) else { return Ok(x) };
                    let x = self.apply(field, &args[params + 1..])?;
                    return self.beta(x)
                }
                Global(..) => self.open_once(module, record)?,
                Lam(..) => self.beta(record)?,
                _ => return Ok(x),
            };
            if opened == record { return Ok(x) }
            record = opened;
        }
    }

    // Only a saturated projection can take a corecursor step. Recursive
    // observations return another suspended corecursor at the field's indices.
    fn observe(
        &mut self, module: &Module, proj: u32, (id, recursive): (u32, bool),
        stack: &mut Vec<E>, d: usize,
    ) -> Result<Option<E>> {
        let params = module.modes.get(&id).map_or(0, Vec::len);
        let arity = module.families[&id].indices;
        let Some(extra) = stack.len().checked_sub(params + arity + 1) else { return Ok(None) };
        let target = self.whnf(module, stack[extra], d + 1)?;
        if module.families[&id].eta {
            let (Global(ctor, _), args) = self.head_args(target) else { return Ok(None) };
            if ctor != id + 1 { return Ok(None); }
            let Some(&value) = args.get(params + (proj - id - 2) as usize) else { return Ok(None) };
            stack.truncate(extra);
            return Ok(Some(value));
        }
        let (Rec(rec, ls), args) = self.head_args(target) else { return Ok(None) };
        let prefix = params + 1 + module.families[&id].projections.len();
        if rec != module.families[&id].rec || args.len() != prefix + arity + 1 {
            return Ok(None);
        }
        let step = args[params + (proj - id) as usize];
        let value = self.apply(step, &args[prefix..])?;
        stack.truncate(extra);
        if !recursive {
            return Ok(Some(value));
        }
        // Keep the existing corecursor applied to its parameters, state
        // type and steps. Only the indices and seed change on observation.
        let mut next = target;
        for _ in 0..=arity {
            let App(f, _) = self.get(next) else { return Err("observation arity".into()) };
            next = f;
        }
        if arity != 0 {
            let mut input = args[..params].to_vec();
            input.extend_from_slice(&args[prefix..prefix + arity]);
            let ty = self.fields(module, proj, ls, &input)?;
            let Pi(_, cod) = self.get(ty) else { return Err("observation arity".into()) };
            let ty = self.sub(cod, target)?;
            let (head, spine) = self.head_args(ty);
            ensure(matches!(head, Global(i, _) if i == id) && spine.len() == params + arity, "recursive field")?;
            next = self.apply(next, &spine[params..])?;
        }
        Ok(Some(self.put(App(next, value))?))
    }

    /// Unfold the head of `x` until it is one of the globals or recursors that
    /// `stop` names, or nothing more can be done.
    pub(super) fn expose(&mut self, module: &Module, x: E, stop: &dyn Fn(u32) -> bool, d: usize) -> Result<E> {
        let mut head = self.zonk(x)?;
        let mut args = Vec::new();
        loop {
            self.tick(d)?;
            head = match self.get(head) {
                App(f, x) => {
                    args.push(x);
                    f
                }
                Global(id, _) | Rec(id, _) if stop(id) => break,
                Lam(..) if !args.is_empty() => self.applied(head, &mut args)?,
                Global(id, ls) => {
                    if let Some(&Some(body)) = module.definitions.get(id as usize) {
                        self.import(module, body, ls, 0)?
                    } else if let Some(&observation) = module.observations.get(&id)
                        && let Some(value) = self.observe(module, id, observation, &mut args, d)?
                    {
                        value
                    } else { break }
                }
                Rec(id, level) => {
                    let Some(value) = self.iota(module, id, level, &mut args, d)? else { break };
                    value
                }
                _ => {
                    let reduced = self.whnf(module, head, d + 1)?;
                    if reduced == head { break }
                    reduced
                }
            };
        }
        args.reverse();
        self.apply(head, &args)
    }

    /// Whether a head normal form is no value: it takes something apart that
    /// isn't known.
    pub(super) fn stands_still(&self, module: &Module, x: E) -> bool {
        match self.head_of(x) {
            Rec(..) | ElimNat(..) | J(..) | Fst(_) | Snd(_) | ElimSquash(..) | UnsquashEmpty(_) => true,
            Global(id, _) => module.along_measures == Some(id) || module.observations.contains_key(&id),
            _ => false,
        }
    }

    /// Whether a recursion along a measure keeps a head normal form from having a
    /// value. It has a rule only in the kernel.
    pub(super) fn is_measured(&mut self, module: &Module, x: E, d: usize) -> Result<bool> {
        if module.along_measures.is_none() || !self.stands_still(module, x) { return Ok(false) }
        let on = self.blocking(module, x, d)?;
        Ok(matches!(self.head_of(on), Global(id, _) if module.along_measures == Some(id)))
    }

    /// The next form of a call: what its definition says, or the arm that a
    /// `match` takes. [Self::whnf] goes on until nothing is left to open.
    pub(super) fn next_form(&mut self, module: &Module, x: E, d: usize) -> Result<Option<E>> {
        let next = match self.head_args(x) {
            (Global(id, _), _) if matches!(module.definitions.get(id as usize), Some(Some(_))) => self.unfold(module, x)?,
            (Rec(id, level), mut args) => {
                args.reverse();
                let Some(value) = self.iota(module, id, level, &mut args, d)? else { return Ok(None) };
                args.reverse();
                let x = self.apply(value, &args)?;
                self.beta(x)?
            }
            _ => return Ok(None),
        };
        Ok(Some(next))
    }

    fn reduce_head(&mut self, module: &Module, original: E, d: usize) -> Result<E> {
        let mut head = original;
        let mut args = Vec::new();
        let mut changed = false;
        let start = self.levels.fuel;
        let mut asked = false;
        let mut large_elim_steps = 0u32;
        loop {
            self.tick(d)?;
            if !asked && self.impatient(start, d) {
                asked = true;
                if let Some(x) = self.ask_head(module, original)? { return Ok(x); }
            }
            match self.get(head) {
                App(f, x) => {
                    args.push(x);
                    head = f;
                    continue;
                }
                Global(id, ls) => {
                    // Known numbers go straight to the kernel's arithmetic. They
                    // can be known although they mention variables, as when they
                    // come from a table, and finding that out here could take
                    // many steps.
                    if !asked && !args.is_empty() && module.db.borrow().counts(id) {
                        asked = true;
                        if let Some(x) = self.ask_head(module, original)? { return Ok(x); }
                    }
                    if let Some(&Some(body)) = module.definitions.get(id as usize) {
                        head = self.import(module, body, ls, 0)?;
                    } else if let Some(&observation) = module.observations.get(&id) {
                        let Some(value) = self.observe(module, id, observation, &mut args, d)? else {
                            break;
                        };
                        head = value;
                    } else {
                        // A recursion with a measure goes along a proof that it
                        // ends, and only the kernel opens proofs. A call with
                        // nothing open in it has a value, however few steps it took.
                        if !asked && module.recurses_along_proof(id) && self.is_closed(original) && self.unsolved(original)? == 0
                            && let Some(x) = self.ask_head(module, original)? { return Ok(x); }
                        break;
                    }
                }
                Lam(..) if !args.is_empty() => head = self.applied(head, &mut args)?,
                Rec(id, level) => {
                    let Some(value) = self.iota(module, id, level, &mut args, d)? else { break };
                    head = value;
                }
                Fst(p) | Snd(p) => {
                    let pair = self.whnf(module, p, d + 1)?;
                    let Pair(_, a, b) = self.get(pair) else { break };
                    head = if matches!(self.get(head), Fst(_)) { a } else { b };
                }
                J(_, base, proof) => {
                    let p = self.whnf(module, proof, d + 1)?;
                    if !matches!(self.get(p), Refl(..)) { break }
                    head = base;
                }
                ElimSquash(_, step, proof) => {
                    let p = self.whnf(module, proof, d + 1)?;
                    let MkSquash(_, x) = self.get(p) else { break };
                    head = self.put(App(step, x))?;
                }
                UnsquashEmpty(proof) => {
                    let p = self.whnf(module, proof, d + 1)?;
                    let MkSquash(_, x) = self.get(p) else { break };
                    head = x;
                }
                ElimNat(m, base, step, x) => {
                    let x = self.whnf(module, x, d + 1)?;
                    head = match self.get(x) {
                        Zero | Lit(0) => base,
                        n @ (Succ(_) | Lit(_) | Big(_)) => {
                            let big_lit = match n {
                                Lit(k) => k > 512,
                                Big(_) => true,
                                _ => false,
                            };
                            let recursive = !matches!(
                                self.get(step),
                                Lam(_, inner) if matches!(self.get(inner), Lam(_, body) if self.about[body.index()].free & 1 == 0)
                            );
                            if big_lit && recursive {
                                large_elim_steps += 1;
                                if large_elim_steps > 8 {
                                    if !asked && self.is_closed(original) && self.unsolved(original)? == 0
                                        && let Some(res) = self.ask_head(module, original)?
                                    {
                                        return Ok(res);
                                    }
                                    head = self.put(ElimNat(m, base, step, x))?;
                                    break;
                                }
                            }
                            let pred = if let Succ(p) = n { p } else { self.pred(n)? };
                            let ih = self.put(ElimNat(m, base, step, pred))?;
                            self.apply(step, &[pred, ih])?
                        }
                        _ => break,
                    };
                }
                _ => break,
            }
            changed = true;
        }
        if !changed {
            return Ok(original);
        }
        args.reverse();
        self.apply(head, &args)
    }
}

#[test]
fn conversion_spends_declaration_fuel() {
    let mut a = Arena::default();
    a.reset();
    let n = a.put(Nat).unwrap();
    let x = a.put(Var(0)).unwrap();
    let f = a.put(Lam(n, x)).unwrap();
    let redex = a.put(App(f, n)).unwrap();
    let m = Module::default();
    a.levels.fuel = 1;
    assert_eq!(a.whnf(&m, redex, 0), Err("fuel".into()));
    a.levels.fuel = 10;
    assert_eq!(a.whnf(&m, redex, 0), Ok(n));
    assert_eq!(a.get(redex), App(f, n));
}

#[test]
fn bare_corecursor_and_neutral_projection_stay_stuck() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file("coinductive S { head: Nat, tail: S }
        fn stream -> S { corec S 0 { head => λ (s: Nat) => s, tail => λ (s: Nat) => Succ(s) } }");
    module.extend_with(&ast, drop)?;
    let id = module.names.get("S").unwrap();
    let mut a = Arena::default();
    a.reset();
    let stream = a.put(Global(module.names.get("stream").unwrap(), 0))?;
    let corec = a.whnf(&module, stream, 0)?;
    let Rec(rec, ls) = a.head_of(corec) else { panic!() };
    assert_eq!(rec, module.families[&id].rec);
    assert_eq!(a.levels.args(ls), &[0]);
    assert_eq!(a.whnf(&module, corec, 0)?, corec);
    let head = a.put(Global(id + 1, 0))?;
    let x = a.put(Var(0))?;
    let neutral = a.put(App(head, x))?;
    assert_eq!(a.whnf(&module, neutral, 0)?, neutral);
    let tail = a.put(Global(id + 2, 0))?;
    let next = a.put(App(tail, corec))?;
    let suspended = a.whnf(&module, next, 0)?;
    assert_eq!(a.head_of(suspended), Rec(rec, ls));
    assert_eq!(a.whnf(&module, suspended, 0)?, suspended);
    Ok(())
}
