//! Functions that call each other on parts of a parameter.
//!
//! ```heather
//! fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }
//! fn odd(n: Nat) → Bool { match n { Zero => false, Succ(k) => even(k) } }
//! ```
//!
//! No number has to get smaller here. One recursion on `n` gives both results:
//!
//! ```text
//! run(0) = (true, false)
//! run(Succ(k)) = (run(k).2, run(k).1)
//! ```
//!
//! So `even(Succ(k))` computes to `odd(k)`, also for a `k` that isn't known.
//!
//! The parameters can be of types that are defined together. The recursor of
//! such a type has a case for each constructor of all of them, and what it gives
//! for a value are the results of the functions on that value's own type.
//!
//! The body of a function is read once for each constructor of its parameter:
//! that is put in the place of the parameter, and every `match` on it takes its
//! step. What is left calls the functions on the fields, and the recursor has
//! those results ([Reading]).
//!
//! A call can also be on a part of a field, as `odd(j)` in the case
//! `Succ(Succ(j))`. Then the recursion hands on the results for all smaller
//! values, `run(x) = (even(x), odd(x), below(x))`. The type of that depends on
//! the value, and is made by a recursion of its own:
//!
//! ```text
//! Below(0) = Unit
//! Below(Succ(k)) = Bool × Bool × Below(k)
//! ```
//!
//! A `match` on a field takes `below` of that field along, and in its arms the
//! parts have their results in there.
//!
//! If some call isn't on a part, [Elab::on_parts] finds nothing, and the group
//! needs a number.
use super::*;
use super::group::Group;
use super::super::Arena;
use s::SymId;

/// A variable of a context, with the name that the source gives it.
type Bound = (Option<SymId>, E);

/// Where a function recurs.
#[derive(Clone)]
struct Place {
    /// The parameter.
    on: usize,
    /// Its type, counted from the first one of the block.
    ty: usize,
    /// The parameters that are its indices.
    indices: Vec<usize>,
}

/// The types that a group recurs on.
#[derive(Clone)]
struct Block {
    /// The first of the types that are defined together, and its universes.
    /// `None` is `Nat`.
    first: Option<(u32, u32)>,
    /// Their parameters. One that is the same everywhere is given here. For any
    /// other, each function has a parameter of its own.
    params: Vec<Option<E>>,
}

/// A way to see a parameter as what the function recurs on.
struct Candidate {
    place: Place,
    block: Block,
    /// Which parameters of the function are parameters of the types.
    shared: Vec<usize>,
    /// The calls, each with the function and those of its parameters that got a part.
    calls: Vec<(usize, Vec<usize>)>,
}

/// The group with the choice made.
struct Plan<'g> {
    group: &'g Group<'g>,
    /// The bodies, where a call is one of the function that all members share.
    bodies: &'g [E],
    function: E,
    block: Block,
    places: Vec<Place>,
    shared: Vec<Vec<usize>>,
    /// The universe of what each member gives, as a function of its other
    /// parameters, and that of all results on one value.
    own: Vec<u32>,
    level: u32,
    /// For each type, whether a `Unit` comes after its results, since they are
    /// in a smaller universe or there are none.
    padded: Vec<bool>,
    /// For each type, the type of the results below a value, as a function of
    /// the types' parameters, the indices and the value. Empty if all calls are on fields.
    below: Vec<E>,
}

/// What a group computes, and why its equations hold: a function of the
/// parameters of each member for either.
pub(super) struct Found { pub arms: Vec<E>, pub proofs: Vec<E> }

/// A constructor in the context of its fields and of what the recursion gives for them.
struct Built { value: E, indices: Vec<E>, fields: Vec<Field> }

/// A field that the recursor has a result for.
struct Field {
    /// Its place in the context, and that of the result.
    at: usize,
    result: usize,
    ty: usize,
    /// How many arguments it takes before it is a smaller value.
    arity: usize,
}

/// A value that has a result.
#[derive(Clone)]
struct Part {
    /// The value and the result, in a context with `len` entries.
    x: E,
    result: E,
    len: usize,
    ty: usize,
    arity: usize,
}

/// How the body of a function is read for one constructor.
struct Reading<'r> {
    group: &'r Group<'r>,
    /// The function that all members share.
    all: u32,
    block: &'r Block,
    /// The parameters of the types, in a context with so many entries.
    params: (Vec<E>, usize),
    parts: Vec<Part>,
    /// Whether a `match` on a part gives results for the parts of that.
    deep: bool,
    /// `None` only collects the calls, and what is read has no meaning.
    plan: Option<&'r Plan<'r>>,
    calls: Vec<(usize, Vec<usize>)>,
    /// Where the parts are in the context that a `match` with calls in its arms is on.
    splits: Vec<usize>,
    /// What was read before, by the size of the context.
    memo: HashMap<(E, usize), E>,
}

/// So many choices of parameters are tried.
const CHOICES: usize = 256;
const NOT_A_PART: &str = "expected a call on a part";

impl Plan<'_> {
    /// The functions that recur on this type.
    fn on(&self, ty: usize) -> impl Iterator<Item = usize> {
        self.places.iter().enumerate().filter(move |(_, p)| p.ty == ty).map(|(i, _)| i)
    }

    /// The parameters of a member that the recursor takes, in its order. The
    /// others are arguments of the result.
    fn known(&self, which: usize) -> Vec<usize> {
        let place = &self.places[which];
        self.shared[which].iter().chain(&place.indices).copied().chain([place.on]).collect()
    }

    /// How many entries the results for a value of this type have.
    fn width(&self, ty: usize) -> usize {
        self.on(ty).count() + usize::from(self.padded[ty]) + usize::from(!self.below.is_empty())
    }
}

impl Elab<'_, '_> {
    /// See the functions of a group as one recursion on parts, if they are one.
    /// The bodies are over the parameters, and their calls are of `function`,
    /// which all members share.
    pub(super) fn on_parts(&mut self, group: &Group<'_>, bodies: &[E], function: E) -> Result<Option<Found>> {
        for deep in [false, true] {
            let mut candidates = vec![];
            for which in 0..bodies.len() {
                let found = self.candidates(group, bodies, function, which, deep)?;
                if found.is_empty() { return Ok(None) }
                candidates.push(found);
            }
            let Some(chosen) = self.choose_places(&candidates)? else { continue };
            let mut plan = Plan {
                group, bodies, function, block: chosen[0].block.clone(), places: chosen.iter().map(|c| c.place.clone()).collect(),
                shared: chosen.iter().map(|c| c.shared.clone()).collect(), own: vec![], level: 0, padded: vec![], below: vec![],
            };
            self.universes(&mut plan, deep)?;
            if deep { plan.below = self.below(&plan)?; }
            return self.run(&plan).map(Some)
        }
        Ok(None)
    }

    /// One candidate for each function, such that every call is on a part.
    fn choose_places<'c>(&mut self, all: &'c [Vec<Candidate>]) -> Result<Option<Vec<&'c Candidate>>> {
        let choices = all.iter().try_fold(1, |n: usize, c| n.checked_mul(c.len()).filter(|&n| n <= CHOICES));
        'choices: for mut n in 0..choices.unwrap_or(CHOICES) {
            let mut chosen = vec![];
            for c in all { chosen.push(&c[n % c.len()]); n /= c.len(); }
            if !chosen.iter().all(|c| c.calls.iter().all(|(to, parts)| parts.contains(&chosen[*to].place.on))) { continue }
            for c in &chosen[1..] { if !self.same_block(&chosen[0].block, &c.block)? { continue 'choices } }
            return Ok(Some(chosen))
        }
        Ok(None)
    }

    fn same_block(&mut self, a: &Block, b: &Block) -> Result<bool> {
        if a.first.map(|f| f.0) != b.first.map(|f| f.0) { return Ok(false) }
        for (x, y) in a.params.iter().zip(&b.params) {
            let same = match (*x, *y) { (None, None) => true, (Some(x), Some(y)) => self.a.alike(x, y)?, _ => false };
            if !same { return Ok(false) }
        }
        Ok(true)
    }

    /// The parameters that a function can recur on.
    fn candidates(&mut self, group: &Group<'_>, bodies: &[E], function: E, which: usize, deep: bool) -> Result<Vec<Candidate>> {
        let S::Global(all, _) = self.a.get(function) else { return Err("expected a function".into()) };
        let params = &group.members[which].params;
        let mut found = vec![];
        for on in 0..params.len() {
            self.ctx.clear();
            self.ctx.extend(params[..on].iter().copied());
            let ty = self.a.whnf(self.module, params[on].1, 0)?;
            let ty = self.a.zonk(ty)?;
            let Some((block, place, shared)) = self.recurs_on(ty, on)? else { continue };
            let given = self.a.head_args(ty).1[..block.params.len()].to_vec();
            // With every parameter in the context, and then the fields.
            self.ctx.extend(params[on..].iter().copied());
            let mut calls = vec![];
            for ctor in 0..self.constructors_of(&block, place.ty) {
                let mut r = Reading { group, all, block: &block, params: (given.clone(), on), parts: vec![], deep, plan: None, calls: vec![], splits: vec![], memo: HashMap::default() };
                let here = self.params_now(&r)?;
                let built = self.built_by_case(&block, &here, place.ty, ctor, None)?;
                r.parts = self.field_parts(&built)?;
                let mut values = vec![];
                for i in 0..params.len() {
                    values.push(if i == on { built.value } else { self.a.put(S::Var((self.ctx.len() - 1 - i) as u32))? });
                }
                let x = self.a.instantiate(bodies[which], &values)?;
                self.read_body(x, &mut r)?;
                calls.append(&mut r.calls);
                self.ctx.truncate(params.len());
            }
            found.push(Candidate { place, block, shared, calls });
        }
        self.ctx.clear();
        Ok(found)
    }

    /// Whether a function can recur on its parameter `on`, which has this type.
    /// Then its indices are parameters too.
    #[allow(clippy::type_complexity)]
    fn recurs_on(&mut self, ty: E, on: usize) -> Result<Option<(Block, Place, Vec<usize>)>> {
        let (head, args) = self.a.head_args(ty);
        let (id, ls) = match head {
            S::Nat => return Ok(Some((Block { first: None, params: vec![] }, Place { on, ty: 0, indices: vec![] }, vec![]))),
            S::Global(id, ls) => (id, ls),
            _ => return Ok(None),
        };
        let Some(family) = self.module.families.get(&id) else { return Ok(None) };
        if family.co || !family.recursive() { return Ok(None) }
        let first = family.block().start;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let mut used = vec![];
        let mut variable = |a: &Arena, x| match a.get(x) {
            S::Var(i) if let i = on - 1 - i as usize && !used.contains(&i) => { used.push(i); Some(i) }
            _ => None,
        };
        let (mut given, mut shared) = (vec![], vec![]);
        for &x in params {
            if self.a.is_closed(x) { given.push(Some(x)); continue }
            let Some(i) = variable(self.a, x) else { return Ok(None) };
            given.push(None);
            shared.push(i);
        }
        let Some(indices) = indices.iter().map(|&x| variable(self.a, x)).collect() else { return Ok(None) };
        Ok(Some((Block { first: Some((first, ls)), params: given }, Place { on, ty: (id - first) as usize, indices }, shared)))
    }
}

/// The types of a block, and recursion over them.
/// Gives the type of the result for a value of one of the types, given its indices.
type Motive<'m, Elab> = &'m mut dyn FnMut(&mut Elab, usize, &[E], E) -> Result<E>;

impl Elab<'_, '_> {
    fn types_of(&self, block: &Block) -> usize { block.first.map_or(1, |f| self.module.families[&f.0].block().len()) }

    fn constructors_of(&self, block: &Block, ty: usize) -> usize {
        block.first.map_or(2, |f| self.module.families[&(f.0 + ty as u32)].ctors.len())
    }

    /// What a motive for this type is a function of: the indices, and a value.
    fn motive_domains(&mut self, block: &Block, params: &[E], ty: usize) -> Result<Vec<Bound>> {
        let Some((first, ls)) = block.first else { return Ok(vec![(None, E::NAT)]) };
        let id = first + ty as u32;
        let count = self.module.families[&id].indices;
        let mut on = self.a.index_domains(self.module, id, ls, params, count)?;
        let head = self.a.put(S::Global(id, ls))?;
        let head = self.a.apply(head, params)?;
        on.push((None, self.at_variables(head, count)?));
        Ok(on)
    }

    /// `f(x, …, y)`, for a function from outside of the last `count` variables.
    fn at_variables(&mut self, f: E, count: usize) -> Result<E> {
        let mut f = self.a.shift(f, count as u32)?;
        for i in (0..count as u32).rev() { let i = self.a.put(S::Var(i))?; f = self.a.put(S::App(f, i))?; }
        Ok(f)
    }

    /// The recursor for a type of the block, before its indices and the value.
    fn recursor_for(&mut self, block: &Block, params: &[E], ty: usize, level: u32, motives: &[E], arms: &[E]) -> Result<E> {
        let Some((first, ls)) = block.first else {
            let mut under = vec![];
            for x in [motives[0], arms[0], arms[1]] { under.push(self.a.shift(x, 1)?); }
            let n = self.a.put(S::Var(0))?;
            let x = self.a.put(S::ElimNat(under[0], under[1], under[2], n))?;
            return self.a.put(S::Lam(E::NAT, x))
        };
        let rec = self.a.levels.rec(self.module.families[&(first + ty as u32)].rec, ls, level)?;
        let mut x = self.a.put(rec)?;
        for of in [params, motives, arms] { x = self.a.apply(x, of)?; }
        Ok(x)
    }

    /// Enter the fields of a constructor, and what the recursion gives for them
    /// if its results are as `motives` say.
    fn built_by_case(&mut self, block: &Block, params: &[E], ty: usize, ctor: usize, motives: Option<&[E]>) -> Result<Built> {
        let start = self.ctx.len();
        let Some((first, ls)) = block.first else {
            if ctor == 0 { return Ok(Built { value: self.a.put(S::Zero)?, indices: vec![], fields: vec![] }) }
            self.ctx.push((None, E::NAT));
            if let Some(motives) = motives {
                let motive = self.a.shift(motives[0], 1)?;
                let k = self.a.put(S::Var(0))?;
                let result = self.applied_now(motive, &[k])?;
                self.ctx.push((None, result));
            }
            let k = self.a.put(S::Var((self.ctx.len() - start - 1) as u32))?;
            return Ok(Built { value: self.a.put(S::Succ(k))?, indices: vec![], fields: vec![Field { at: start, result: start + 1, ty: 0, arity: 0 }] })
        };
        let module = self.module;
        let family = &module.families[&(first + ty as u32)];
        let (shape, id) = (&family.ctors[ctor], family.first_ctor() + ctor as u32);
        let fields = self.a.fields(module, id, ls, params)?;
        let result = self.push_fields(fields, shape.fields)?;
        if let Some(motives) = motives {
            self.push_children(&shape.children, start, motives, params.len())?;
            for at in start + shape.fields..self.ctx.len() { self.ctx[at].1 = self.a.beta_inside(self.ctx[at].1, &mut HashMap::default(), 0)?; }
        }
        let added = self.ctx.len() - start;
        let mut value = self.a.put(S::Global(id, ls))?;
        value = self.a.apply(value, params)?;
        value = self.a.shift(value, added as u32)?;
        for i in 0..shape.fields {
            let x = self.variable_at(start + i)?;
            value = self.a.put(S::App(value, x))?;
        }
        let result = self.a.shift(result, (added - shape.fields) as u32)?;
        let indices = self.a.head_args(result).1.split_off(params.len());
        let fields = shape.children.iter().enumerate()
            .map(|(i, &(at, member, arity))| Field { at: start + at, result: start + shape.fields + i, ty: member as usize, arity }).collect();
        Ok(Built { value, indices, fields })
    }

    fn variable_at(&mut self, at: usize) -> Result<E> { self.a.put(S::Var((self.ctx.len() - 1 - at) as u32)) }

    /// Apply a function that is written out.
    fn applied_now(&mut self, f: E, args: &[E]) -> Result<E> {
        let x = self.a.apply(f, args)?;
        self.a.beta(x)
    }

    /// A recursion for each type of the block, as a function of the types'
    /// parameters, of the indices and of the value. `motive` gives the type of
    /// the result for a value, and `arm` the result for a constructor.
    fn recursion(&mut self, block: &Block, level: u32,
        motive: Motive<'_, Self>,
        arm: &mut dyn FnMut(&mut Self, usize, &Built) -> Result<E>) -> Result<Vec<E>>
    {
        self.ctx.clear();
        let mut params = vec![];
        if let Some((first, ls)) = block.first {
            let mut ty = self.a.fields(self.module, first, ls, &[])?;
            for &given in &block.params {
                let S::Pi(dom, rest) = self.a.get(ty) else { return Err("expected a parameter".into()) };
                let x = match given {
                    Some(x) => { ty = self.a.sub(rest, x)?; x }
                    None => {
                        self.ctx.push((None, dom));
                        for x in &mut params { *x = self.a.shift(*x, 1)?; }
                        ty = rest;
                        self.a.put(S::Var(0))?
                    }
                };
                params.push(x);
            }
        }
        let start = self.ctx.len();
        let (mut domains, mut motives, mut arms) = (vec![], vec![], vec![]);
        for ty in 0..self.types_of(block) {
            let on = self.motive_domains(block, &params, ty)?;
            self.ctx.extend(on.iter().copied());
            let mut at = vec![];
            for i in start..self.ctx.len() { at.push(self.variable_at(i)?); }
            let x = at.pop().unwrap();
            let body = motive(self, ty, &at, x)?;
            self.ctx.truncate(start);
            motives.push(self.a.bind(&on, body)?);
            domains.push(on);
        }
        for ty in 0..domains.len() {
            for ctor in 0..self.constructors_of(block, ty) {
                let built = self.built_by_case(block, &params, ty, ctor, Some(&motives))?;
                let x = arm(self, ty, &built)?;
                arms.push(self.a.bind(&self.ctx[start..], x)?);
                self.ctx.truncate(start);
            }
        }
        let mut found = vec![];
        for (ty, on) in domains.into_iter().enumerate() {
            let x = self.recursor_for(block, &params, ty, level, &motives, &arms)?;
            let x = self.at_variables(x, on.len())?;
            let x = if block.first.is_none() { self.a.beta(x)? } else { x };
            let x = self.a.bind(&on, x)?;
            found.push(self.a.bind(self.ctx, x)?);
        }
        Ok(found)
    }
}

/// What the recursion gives for a value: a tuple with the result of each
/// function on its type, and with what is below it if that is needed.
impl Elab<'_, '_> {
    /// Work out in which universes the results are.
    fn universes(&mut self, plan: &mut Plan<'_>, deep: bool) -> Result<()> {
        let group = plan.group;
        for (which, m) in group.members.iter().enumerate() {
            let (known, mut level) = (plan.known(which), group.result);
            self.ctx.clear();
            for (i, &p) in m.params.iter().enumerate() {
                if !known.contains(&i) { let l = self.carrier_level(p.1, 0)?; level = self.a.levels.max(level, l)?; }
                self.ctx.push(p);
            }
            plan.own.push(level);
            plan.level = self.a.levels.max(plan.level, level)?;
        }
        let whole = self.a.levels.closed(plan.level)?;
        for ty in 0..self.types_of(&plan.block) {
            let (mut here, mut none) = (0, true);
            for i in plan.on(ty) { here = self.a.levels.max(here, plan.own[i])?; none = false; }
            plan.padded.push(!deep && (none || self.a.levels.closed(here)? != whole));
        }
        Ok(())
    }

    /// The type of the results below a value, for each type of the block.
    fn below(&mut self, plan: &Plan<'_>) -> Result<Vec<E>> {
        let (sort, unit) = (self.a.put(S::Sort(plan.level))?, self.a.put(S::Unit(plan.level))?);
        let up = self.a.levels.add(plan.level, 1)?;
        self.recursion(&plan.block, up, &mut |_, _, _, _| Ok(sort), &mut |el, _, built| {
            let mut types = vec![];
            for f in &built.fields {
                let result = el.variable_at(f.result)?;
                types.push(el.under_inputs(f, plan.block.params.len(), |el, inputs, indices, x| {
                    let mut all = el.result_types(plan, f.ty, (indices, x))?;
                    let below = el.a.shift(result, inputs.len() as u32)?;
                    all.push(el.a.apply(below, inputs)?);
                    el.tuple_of(&all, None)
                }, true)?);
            }
            if types.is_empty() { Ok(unit) } else { el.tuple_of(&types, None) }
        })
    }

    /// A function of the arguments that a field takes, or the type of one, given
    /// these arguments, and the indices and the value of the field there.
    fn under_inputs(&mut self, f: &Field, params: usize, term: impl FnOnce(&mut Self, &[E], &[E], E) -> Result<E>, types: bool) -> Result<E> {
        let start = self.ctx.len();
        let mut ty = self.a.shift(self.ctx[f.at].1, (start - f.at) as u32)?;
        for _ in 0..f.arity {
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err("expected a function".into()) };
            self.ctx.push((None, dom));
            ty = rest;
        }
        let mut inputs = vec![];
        for i in start..self.ctx.len() { inputs.push(self.variable_at(i)?); }
        // `Nat` has no arguments.
        let indices = match self.a.head_args(ty).1 { args if args.len() > params => args[params..].to_vec(), _ => vec![] };
        let x = self.variable_at(f.at)?;
        let x = self.a.apply(x, &inputs)?;
        let x = term(self, &inputs, &indices, x)?;
        let inputs = self.ctx.split_off(start);
        if types { self.a.bind_pi(&inputs, x) } else { self.a.bind(&inputs, x) }
    }

    /// The types of the results for a value, without what is below it.
    fn result_types(&mut self, plan: &Plan<'_>, ty: usize, at: (&[E], E)) -> Result<Vec<E>> {
        let mut types = vec![];
        for i in plan.on(ty) { types.push(self.for_others(plan, i, at, true, |el, values| el.a.instantiate(plan.group.members[i].ret, values))?); }
        if plan.padded[ty] { types.push(self.a.put(S::Unit(plan.level))?); }
        Ok(types)
    }

    /// The type of what is below a value. The parameters of the types are the
    /// first entries of the context.
    fn below_at(&mut self, plan: &Plan<'_>, ty: usize, indices: &[E], x: E) -> Result<E> {
        let mut f = plan.below[ty];
        for i in 0..plan.shared[0].len() { let i = self.variable_at(i)?; f = self.a.put(S::App(f, i))?; }
        f = self.a.apply(f, indices)?;
        self.a.put(S::App(f, x))
    }

    /// The parameters of a member that aren't given, as variables of their own,
    /// and then what each parameter is.
    fn others(&mut self, group: &Group<'_>, which: usize, given: &[(usize, E)]) -> Result<(Vec<Bound>, Vec<E>)> {
        let (mut others, mut values): (Vec<Bound>, Vec<E>) = (vec![], vec![]);
        for (i, &(name, ty)) in group.members[which].params.iter().enumerate() {
            if let Some(&(_, x)) = given.iter().find(|g| g.0 == i) {
                values.push(self.a.shift(x, others.len() as u32)?);
                continue
            }
            others.push((name, self.a.instantiate(ty, &values)?));
            for x in &mut values { *x = self.a.shift(*x, 1)?; }
            values.push(self.a.put(S::Var(0))?);
        }
        Ok((others, values))
    }

    /// A function of what is left of a member's parameters when it recurs on `x`
    /// with these indices, or the type of one. The parameters of the types are
    /// the first entries of the context.
    fn for_others(&mut self, plan: &Plan<'_>, which: usize, (indices, x): (&[E], E), types: bool,
        term: impl FnOnce(&mut Self, &[E]) -> Result<E>) -> Result<E>
    {
        let place = &plan.places[which];
        let mut given = vec![(place.on, x)];
        given.extend(place.indices.iter().copied().zip(indices.iter().copied()));
        for (at, &i) in plan.shared[which].iter().enumerate() { given.push((i, self.variable_at(at)?)); }
        let (others, values) = self.others(plan.group, which, &given)?;
        let start = self.ctx.len();
        self.ctx.extend(others);
        let x = term(self, &values)?;
        let others = self.ctx.split_off(start);
        if types { self.a.bind_pi(&others, x) } else { self.a.bind(&others, x) }
    }

    /// The type of a tuple, or its value if there are any `values`.
    fn tuple_of(&mut self, types: &[E], values: Option<&[E]>) -> Result<E> {
        let mut ty = *types.last().unwrap();
        let mut x = values.map(|v| *v.last().unwrap());
        for (i, &first) in types.iter().enumerate().rev().skip(1) {
            let rest = self.a.shift(ty, 1)?;
            ty = self.a.put(S::Sigma(first, rest))?;
            if let Some(x) = &mut x { *x = self.a.put(S::Pair(ty, values.unwrap()[i], *x))?; }
        }
        Ok(x.unwrap_or(ty))
    }

    /// An entry of a tuple with `count` of them.
    fn entry(&mut self, mut x: E, at: usize, count: usize) -> Result<E> {
        for _ in 0..at { x = self.a.put(S::Snd(x))?; }
        if at + 1 < count { x = self.a.put(S::Fst(x))?; }
        Ok(x)
    }

    /// The recursion of a member, as a function of its own parameters. `part`
    /// takes what it wants from the result.
    fn at_own(&mut self, plan: &Plan<'_>, which: usize, runs: &[E], part: impl FnOnce(&mut Self, E) -> Result<E>) -> Result<E> {
        let params = &plan.group.members[which].params;
        self.ctx.clear();
        self.ctx.extend(params.iter().copied());
        let known = plan.known(which);
        let mut x = runs[plan.places[which].ty];
        for &i in &known { let i = self.variable_at(i)?; x = self.a.put(S::App(x, i))?; }
        x = part(self, x)?;
        for i in (0..params.len()).filter(|i| !known.contains(i)) { let i = self.variable_at(i)?; x = self.a.put(S::App(x, i))?; }
        self.a.bind(params, x)
    }

    fn run(&mut self, plan: &Plan<'_>) -> Result<Found> {
        let (group, deep) = (plan.group, !plan.below.is_empty());
        let S::Global(all, _) = self.a.get(plan.function) else { return Err("expected a function".into()) };
        let nothing = self.a.put(S::Triv(plan.level))?;
        let shared = plan.shared[0].len();
        let runs = self.recursion(&plan.block, plan.level,
            &mut |el, ty, indices, x| {
                let mut types = el.result_types(plan, ty, (indices, x))?;
                if deep { types.push(el.below_at(plan, ty, indices, x)?); }
                el.tuple_of(&types, None)
            },
            &mut |el, ty, built| {
                let at = (&built.indices[..], built.value);
                let (mut types, mut values) = (el.result_types(plan, ty, at)?, vec![]);
                let params = el.block_params(&plan.block, shared)?;
                for i in plan.on(ty) {
                    let parts = el.field_parts(built)?;
                    let mut r = Reading { group, all, block: &plan.block, params: (params.clone(), shared), parts, deep, plan: Some(plan), calls: vec![], splits: vec![], memo: HashMap::default() };
                    values.push(el.for_others(plan, i, at, false, |el, values| {
                        let x = el.a.instantiate(plan.bodies[i], values)?;
                        el.read_body(x, &mut r)
                    })?);
                }
                if plan.padded[ty] { values.push(nothing); }
                if deep {
                    types.push(el.below_at(plan, ty, &built.indices, built.value)?);
                    let (mut all, mut results) = (vec![], vec![]);
                    for f in &built.fields {
                        all.push(el.a.shift(el.ctx[f.result].1, (el.ctx.len() - f.result) as u32)?);
                        results.push(el.variable_at(f.result)?);
                    }
                    values.push(if all.is_empty() { nothing } else { el.tuple_of(&all, Some(&results))? });
                }
                el.tuple_of(&types, Some(&values))
            })?;

        let (mut arms, mut proofs) = (vec![], vec![]);
        for which in 0..group.members.len() {
            let ty = plan.places[which].ty;
            let at = plan.on(ty).position(|i| i == which).unwrap();
            arms.push(self.at_own(plan, which, &runs, |el, x| el.entry(x, at, plan.width(ty)))?);
            if group.theorem { continue }
            // The equation holds by computation for each case that the body has.
            let (unit, nothing) = (self.a.put(S::Unit(plan.own[which]))?, self.a.put(S::Triv(plan.own[which]))?);
            let runs = self.recursion(&plan.block, plan.own[which],
                &mut |el, on, indices, x| {
                    if on != ty { return Ok(unit) }
                    el.equation_type(plan, which, (indices, x))
                },
                &mut |el, on, built| {
                    if on != ty { return Ok(nothing) }
                    let parts = el.field_parts(built)?;
                    el.equation_at(plan, which, (&built.indices, built.value), parts)
                })?;
            proofs.push(self.at_own(plan, which, &runs, |_, x| Ok(x))?);
        }
        self.ctx.clear();
        Ok(Found { arms, proofs })
    }

    /// That a member at such a value is what its body says.
    fn equation_type(&mut self, plan: &Plan<'_>, which: usize, at: (&[E], E)) -> Result<E> {
        self.for_others(plan, which, at, true, |el, values| {
            let (ret, right) = (el.a.instantiate(plan.group.members[which].ret, values)?, el.a.instantiate(plan.bodies[which], values)?);
            let w = plan.group.packed(el.a, which, values)?;
            let left = el.a.put(S::App(plan.function, w))?;
            el.a.put(S::Id(ret, left, right))
        })
    }

    /// The proof of that. Where the body has a `match` with calls on one of
    /// these parts, there is a case for each constructor of it.
    fn equation_at(&mut self, plan: &Plan<'_>, which: usize, (indices, x): (&[E], E), parts: Vec<Part>) -> Result<E> {
        let S::Global(all, _) = self.a.get(plan.function) else { return Err("expected a function".into()) };
        let (block, start, shared) = (&plan.block, self.ctx.len(), plan.shared[0].len());
        let params = self.block_params(block, shared)?;
        let mut r = Reading { group: plan.group, all, block, params: (params, shared), parts, deep: !plan.below.is_empty(), plan: None, calls: vec![], splits: vec![], memo: HashMap::default() };
        let proof = self.for_others(plan, which, (indices, x), false, |el, values| {
            let (ret, right) = (el.a.instantiate(plan.group.members[which].ret, values)?, el.a.instantiate(plan.bodies[which], values)?);
            el.read_body(right, &mut r)?;
            el.a.put(S::Refl(ret, right))
        })?;
        let Some(&at) = r.splits.iter().find(|&&at| at < start) else { return Ok(proof) };
        let on = self.variable_at(at)?;
        let (ty, _) = self.smaller(on, &r)?.ok_or(NOT_A_PART)?;
        let params = self.params_now(&r)?;
        let given = self.a.shift(self.ctx[at].1, (start - at) as u32)?;
        let mut targets = match self.a.head_args(given).1 { args if args.len() > params.len() => args[params.len()..].to_vec(), _ => vec![] };
        targets.push(on);
        // What is said about the part, as a function of its indices and of it.
        let on = self.motive_domains(block, &params, ty)?;
        let open = |el: &mut Self, x: E| -> Result<E> { let x = el.a.abstract_vars(x, &targets)?; el.a.bind(&on, x) };
        let goal = self.equation_type(plan, which, (indices, x))?;
        let goal = open(self, goal)?;
        let mut before = vec![];
        for &x in indices.iter().chain([&x]) { before.push(open(self, x)?); }
        let level = plan.own[which];
        let (unit, nothing) = (self.a.put(S::Unit(level))?, self.a.put(S::Triv(level))?);
        let mut motives = vec![];
        for other in 0..self.types_of(block) {
            motives.push(if other == ty { goal } else { let on = self.motive_domains(block, &params, other)?; self.a.bind(&on, unit)? });
        }
        let mut arms = vec![];
        for other in 0..motives.len() {
            for ctor in 0..self.constructors_of(block, other) {
                let built = self.built_by_case(block, &params, other, ctor, Some(&motives))?;
                let x = if other != ty { nothing } else {
                    let by = (self.ctx.len() - start) as u32;
                    let at = [&built.indices[..], &[built.value]].concat();
                    let mut now = vec![];
                    for &x in &before { let x = self.a.shift(x, by)?; now.push(self.applied_now(x, &at)?); }
                    let x = now.pop().unwrap();
                    let parts = r.parts.iter().cloned().chain(self.field_parts(&built)?).collect();
                    self.equation_at(plan, which, (&now, x), parts)?
                };
                arms.push(self.a.bind(&self.ctx[start..], x)?);
                self.ctx.truncate(start);
            }
        }
        let x = self.recursor_for(block, &params, ty, level, &motives, &arms)?;
        self.applied_now(x, &targets)
    }

    /// The parameters of the types in a context that starts with those that
    /// aren't given, and has only them.
    fn block_params(&mut self, block: &Block, count: usize) -> Result<Vec<E>> {
        let mut next = count as u32;
        block.params.iter().map(|&x| Ok(match x {
            Some(x) => x,
            None => { next -= 1; self.a.put(S::Var(next))? }
        })).collect()
    }
}

/// Reading a body with a constructor in the place of the parameter. The context
/// has an entry for each binder on the way, whose type doesn't matter.
impl Elab<'_, '_> {
    fn field_parts(&mut self, built: &Built) -> Result<Vec<Part>> {
        let len = self.ctx.len();
        built.fields.iter().map(|f| {
            let x = self.variable_at(f.at)?;
            // There is none while the calls are only collected.
            let result = if f.result < len { self.variable_at(f.result)? } else { E::NAT };
            Ok(Part { x, result, len, ty: f.ty, arity: f.arity })
        }).collect()
    }

    fn params_now(&mut self, r: &Reading<'_>) -> Result<Vec<E>> {
        let by = (self.ctx.len() - r.params.1) as u32;
        r.params.0.iter().map(|&x| self.a.shift(x, by)).collect()
    }

    /// The type of a part, and its result here.
    fn smaller(&mut self, x: E, r: &Reading<'_>) -> Result<Option<(usize, E)>> {
        let mut inputs = vec![];
        let mut f = x;
        loop {
            for p in r.parts.iter().rev().filter(|p| p.arity == inputs.len()) {
                let by = (self.ctx.len() - p.len) as u32;
                let own = self.a.shift(p.x, by)?;
                let same = own == f || !matches!(self.a.get(own), S::Var(_)) && self.a.alike(own, f)?;
                if !same { continue }
                inputs.reverse();
                let result = self.a.shift(p.result, by)?;
                return Ok(Some((p.ty, self.a.apply(result, &inputs)?)))
            }
            let S::App(g, x) = self.a.get(f) else { return Ok(None) };
            inputs.push(x);
            f = g;
        }
    }

    /// What a body comes to when each `match` on a constructor takes its step,
    /// and each call is the result that the recursion has for it.
    fn read_body(&mut self, x: E, r: &mut Reading<'_>) -> Result<E> {
        let key = (x, self.ctx.len());
        if let Some(&y) = r.memo.get(&key) { return Ok(y) }
        self.a.tick(0)?;
        let y = self.read_open(x, r)?;
        r.memo.insert(key, y);
        Ok(y)
    }

    fn read_open(&mut self, x: E, r: &mut Reading<'_>) -> Result<E> {
        let (head, mut args) = self.a.head_args(x);
        // What a `match` on a constructor comes to, without the arguments after it.
        let mut next = None;
        match head {
            S::Global(id, _) if id == r.all && !args.is_empty() => {
                let (S::Global(ctor, _), mut inputs) = self.a.head_args(args[0]) else { return Err("expected a call".into()) };
                for x in &mut inputs { *x = self.read_body(*x, r)?; }
                let y = self.call_on_part((ctor - r.group.first_ctor) as usize, &inputs, r)?;
                return self.read_after(y, &args[1..], r)
            }
            S::Rec(rec, ls) if let Some(at) = Arena::major(self.module, rec) && at < args.len() => {
                args[at] = self.read_body(args[at], r)?;
                if matches!(self.a.head_of(args[at]), S::Global(c, _) if self.module.built_by(c).is_some()) {
                    let mut stack: Vec<_> = args.iter().rev().copied().collect();
                    next = self.a.iota(self.module, rec, ls, &mut stack, 0)?;
                    if next.is_some() { stack.reverse(); args = stack; }
                } else if r.deep && let Some((ty, result)) = self.smaller(args[at], r)? {
                    let level = *self.a.levels.args(ls).last().ok_or("expected a universe")?;
                    let (count, types) = (r.params.0.len(), self.types_of(r.block));
                    let arms = &args[count + types..at - self.module.families[&(r.block.first.ok_or(NOT_A_PART)?.0 + ty as u32)].indices];
                    // A `match` gives nothing for the other types of a block.
                    let mut gives = args[count + ty];
                    while let S::Lam(_, body) = self.a.get(gives) { gives = body; }
                    if let S::Unit(level) = self.a.get(gives) && args.len() == at + 1 { return self.a.put(S::Triv(level)) }
                    if let Some(f) = self.taken_along((&args[count..count + types], arms, level), (args[at], ty), r)? {
                        let from = count + types + arms.len();
                        let y = self.a.apply(f, &args[from..=at])?;
                        return self.after_below(y, result, ty, &args[at + 1..], r)
                    }
                }
            }
            S::ElimNat(motive, zero, step, n) => {
                let n = self.read_body(n, r)?;
                next = match self.a.get(n) {
                    S::Zero => Some(zero),
                    S::Succ(k) => {
                        let below = self.a.put(S::ElimNat(motive, zero, step, k))?;
                        Some(self.a.apply(step, &[k, below])?)
                    }
                    _ => None,
                };
                if next.is_none() && r.deep && let Some((ty, result)) = self.smaller(n, r)?
                    && let Some(f) = self.taken_along((&[motive], &[zero, step], 0), (n, ty), r)?
                {
                    let y = self.applied_now(f, &[n])?;
                    return self.after_below(y, result, ty, &args, r)
                }
            }
            _ => {}
        }
        if let Some(y) = next {
            let y = self.applied_now(y, &args)?;
            return self.read_body(y, r)
        }
        let node = self.a.get(x);
        let len = self.ctx.len();
        let new = node.map(|child, binds| {
            self.ctx.extend(std::iter::repeat_n((None, E::NAT), binds as usize));
            let y = self.read_body(child, r);
            self.ctx.truncate(len);
            y
        })?;
        match new {
            // `(a, b).1`, where a tuple was matched on.
            S::Fst(p) if let S::Pair(_, a, _) = self.a.get(p) => Ok(a),
            S::Snd(p) if let S::Pair(_, _, b) = self.a.get(p) => Ok(b),
            _ if new == node => Ok(x),
            _ => { let name = self.a.labelled(x); self.a.binder(new, name) }
        }
    }

    fn read_after(&mut self, mut y: E, args: &[E], r: &mut Reading<'_>) -> Result<E> {
        for &x in args { let x = self.read_body(x, r)?; y = self.a.put(S::App(y, x))?; }
        Ok(y)
    }

    /// A call of a member with these arguments.
    fn call_on_part(&mut self, to: usize, args: &[E], r: &mut Reading<'_>) -> Result<E> {
        let Some(plan) = r.plan else {
            let mut parts = vec![];
            for (i, &x) in args.iter().enumerate() { if self.smaller(x, r)?.is_some() { parts.push(i); } }
            r.calls.push((to, parts));
            return Ok(E::NAT)
        };
        let place = &plan.places[to];
        let (ty, result) = self.smaller(args[place.on], r)?.filter(|p| p.0 == place.ty).ok_or(NOT_A_PART)?;
        let mut x = self.entry(result, plan.on(ty).position(|i| i == to).unwrap(), plan.width(ty))?;
        let known = plan.known(to);
        for (i, &arg) in args.iter().enumerate() { if !known.contains(&i) { x = self.a.put(S::App(x, arg))?; } }
        Ok(x)
    }

    /// Give a `match` that takes `below` along that of its value, and then the
    /// arguments after it.
    fn after_below(&mut self, y: E, result: E, ty: usize, args: &[E], r: &mut Reading<'_>) -> Result<E> {
        let y = match r.plan {
            Some(plan) => { let below = self.entry(result, plan.width(ty) - 1, plan.width(ty))?; self.a.put(S::App(y, below))? }
            None => y,
        };
        self.read_after(y, args, r)
    }

    /// The recursor of a `match` on a part, where every arm is also a function of
    /// what is below the value. In there, the fields have their results.
    /// `None` if no arm calls anything, if the value isn't a field itself, or if
    /// it is a recursion over several types.
    fn taken_along(&mut self, (motives, arms, level): (&[E], &[E], u32), (on, own): (E, usize), r: &mut Reading<'_>) -> Result<Option<E>> {
        let mut calls = false;
        for &arm in arms { calls = calls || self.calls_in(arm, r.all)?; }
        let S::Var(at) = self.a.get(on) else { return Ok(None) };
        if !calls { return Ok(None) }
        let start = self.ctx.len();
        r.splits.push(start - 1 - at as usize);
        let params = self.params_now(r)?;
        let (memo, parts) = (std::mem::take(&mut r.memo), r.parts.len());
        let level = match r.plan { Some(plan) => self.a.levels.max(level, plan.level)?, None => level };
        let (unit, nothing) = (self.a.put(S::Unit(level))?, self.a.put(S::Triv(level))?);
        let mut all = vec![];
        for (ty, &old) in motives.iter().enumerate() {
            let on = self.motive_domains(r.block, &params, ty)?;
            let old = self.at_variables(old, on.len())?;
            let old = self.a.beta(old)?;
            self.ctx.extend(on.iter().copied());
            let body = if ty != own {
                if !matches!(self.a.get(old), S::Unit(_)) { return Ok(None) }
                unit
            } else if let Some(plan) = r.plan {
                let mut at = vec![];
                for i in start..self.ctx.len() { at.push(self.variable_at(i)?); }
                let x = at.pop().unwrap();
                let below = self.below_at(plan, ty, &at, x)?;
                let old = self.a.shift(old, 1)?;
                self.a.put(S::Pi(below, old))?
            } else { old };
            self.ctx.truncate(start);
            all.push(self.a.bind(&on, body)?);
        }
        let (mut new, mut old) = (vec![], arms.iter());
        for ty in 0..motives.len() {
            for ctor in 0..self.constructors_of(r.block, ty) {
                let built = self.built_by_case(r.block, &params, ty, ctor, r.plan.map(|_| &all[..]))?;
                let arm = *old.next().ok_or("expected an arm")?;
                let x = if ty != own { nothing } else { self.arm_with_below(arm, (on, start), ty, &built, r)? };
                new.push(self.a.bind(&self.ctx[start..], x)?);
                self.ctx.truncate(start);
                r.parts.truncate(parts);
            }
        }
        r.memo = memo;
        if r.plan.is_none() { return Ok(Some(E::NAT)) }
        self.recursor_for(r.block, &params, own, level, &all, &new).map(Some)
    }

    /// An arm of such a `match`, in the context of its fields and their results.
    /// It enters what is below the value. The `match` is on `on`, where the
    /// context has `start` entries.
    fn arm_with_below(&mut self, arm: E, (on, start): (E, usize), ty: usize, built: &Built, r: &mut Reading<'_>) -> Result<E> {
        let fields = built.value_fields(self.a, r.params.0.len());
        let (mut value, mut inputs, known) = (built.value, fields, r.parts.len());
        r.memo.clear();
        if let Some(plan) = r.plan {
            let below = self.below_at(plan, ty, &built.indices, value)?;
            self.ctx.push((None, below));
            for x in inputs.iter_mut().chain([&mut value]) { *x = self.a.shift(*x, 1)?; }
            let below = self.a.put(S::Var(0))?;
            for (i, f) in built.fields.iter().enumerate() {
                let (x, all) = (self.variable_at(f.at)?, self.entry(below, i, built.fields.len())?);
                r.parts.push(Part { x, result: all, len: self.ctx.len(), ty: f.ty, arity: f.arity });
                // The result of the `match` itself for a field, which now takes
                // what is below that.
                let own = self.variable_at(f.result)?;
                let width = plan.width(f.ty);
                inputs.push(if f.ty != ty { own } else { self.under_inputs(f, r.params.0.len(), |el, inputs, _, _| {
                    let (own, all) = (el.a.shift(own, inputs.len() as u32)?, el.a.shift(all, inputs.len() as u32)?);
                    let (own, all) = (el.a.apply(own, inputs)?, el.a.apply(all, inputs)?);
                    let below = el.entry(all, width - 1, width)?;
                    el.a.put(S::App(own, below))
                }, false)? });
            }
        } else {
            let mut parts = self.field_parts(built)?;
            r.parts.append(&mut parts);
            inputs.extend(built.fields.iter().map(|_| E::NAT));
        }
        // The arm has the constructor in the place of the field, also in what
        // was matched before.
        let len = self.ctx.len();
        let on = self.a.shift(on, (len - start) as u32)?;
        for i in 0..known {
            let p = r.parts[i].clone();
            let (x, result) = (self.a.shift(p.x, (len - p.len) as u32)?, self.a.shift(p.result, (len - p.len) as u32)?);
            let open = self.a.abstract_vars(x, &[on])?;
            let now = self.a.instantiate(open, &[value])?;
            if now != x { r.parts.push(Part { x: now, result, len, ..p }); }
        }
        let x = self.a.shift(arm, (len - start) as u32)?;
        let x = self.applied_now(x, &inputs)?;
        self.read_body(x, r)
    }

    /// Whether a function that is being defined is called in here.
    fn calls_in(&mut self, x: E, all: u32) -> Result<bool> {
        let (mut todo, mut seen) = (vec![x], heather_k1::hash::HashSet::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.a.tick(0)?;
            let node = self.a.get(x);
            if matches!(node, S::Global(id, _) if id == all) { return Ok(true) }
            todo.extend(node.children());
        }
        Ok(false)
    }
}

impl Built {
    /// The fields of the constructor. `Nat` has no parameters.
    fn value_fields(&self, a: &Arena, params: usize) -> Vec<E> {
        match a.get(self.value) {
            S::Zero => vec![],
            S::Succ(k) => vec![k],
            _ => a.head_args(self.value).1.split_off(params),
        }
    }
}
