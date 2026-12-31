use crate::{Module, Result};
use super::*;

impl Arena {
    /// Put several terms in for variables, or rename variables. What that does
    /// to a part is only remembered until it is done, unlike for a single term.
    pub(crate) fn rewrite(&mut self, x: ExprId, d: usize, op: Op<'_>) -> Result<ExprId> {
        self.rewritten.start();
        self.walk(x, 0, d, op)
    }

    // One traversal for shifting, substitution, pattern inversion and zonking.
    pub(crate) fn walk(&mut self, x: ExprId, cut: u32, d: usize, op: Op<'_>) -> Result<ExprId> {
        // Nothing here can change. Without this, a term with much sharing is
        // copied once for every path to it.
        let about = self.about[x.index()];
        if if matches!(op, Op::Zonk) { !about.holes } else { about.loose <= cut } { return Ok(x) }
        // If the variable isn't here, it doesn't matter what it stands for.
        let op = match op {
            Op::Sub(_) if about.lacks(cut, 1) => Op::Drop(1),
            Op::Apply(args) if about.lacks(cut, args.len()) => Op::Drop(args.len() as u32),
            op => op,
        };
        self.tick(d)?;
        if matches!(op, Op::Zonk)
            && let Some(y) = self.filled_before(x)
        {
            return Ok(y);
        }
        if matches!(op, Op::Zonk) && matches!(self.get(x), App(..) | Meta(_)) {
            return self.spine(x, d);
        }
        let original = self.get(x);
        // Looking up what a variable became takes longer than doing it.
        let sharing = !matches!(original, Var(_));
        let at = |kind: u64, n: u32| Some((kind << 32 | u64::from(n), u64::from(x.0) << 32 | u64::from(cut)));
        let key = match op {
            Op::Shift(n) if sharing => at(0, n),
            Op::Sub(a) if sharing => at(1, a.0),
            Op::Drop(n) if sharing => at(2, n),
            _ => None,
        };
        let once = sharing && matches!(op, Op::Prefix(_) | Op::Apply(_) | Op::Invert(_) | Op::Abstract(_) | Op::Move(..));
        if let Some(y) = if once { self.rewritten.get(x, cut) } else { key.and_then(|k| self.moved.get(k)) } { return Ok(y); }
        let mut go = |y, c| self.walk(y, c, d + 1, op);
        let node = match original {
            Var(i) if i >= cut => match op {
                Op::Shift(n) => Var(i.checked_add(n).ok_or("index overflow")?),
                Op::Sub(a) if i == cut && cut == 0 => return Ok(a),
                Op::Sub(a) if i == cut => return self.walk(a, 0, d + 1, Op::Shift(cut)),
                Op::Sub(_) => Var(i - 1),
                Op::Drop(n) => Var(i - n),
                Op::Prefix(args) => {
                    let value = *args.iter().rev().nth((i - cut) as usize).ok_or("invalid parameter index")?;
                    return if cut == 0 { Ok(value) } else { self.walk(value, 0, d + 1, Op::Shift(cut)) };
                }
                Op::Apply(args) => match args.iter().rev().nth((i - cut) as usize) {
                    Some(&value) if cut == 0 => return Ok(value),
                    Some(&value) => return self.walk(value, 0, d + 1, Op::Shift(cut)),
                    None => Var(i - args.len() as u32),
                },
                Op::Invert(xs) => Var(cut + xs.lookup(i - cut).ok_or("scope escape")?),
                Op::Abstract(vars) => Var(match vars.iter().rev().position(|&v| v == Some(i - cut)) {
                    Some(j) => cut + j as u32,
                    None => i.checked_add(vars.len() as u32).ok_or("index overflow")?,
                }),
                Op::Move(from, to, new) => {
                    let pos = from.checked_sub(i - cut + 1).ok_or("invalid context position")?;
                    match new.get(&(pos as usize)) {
                        Some(&value) if cut == 0 => return Ok(value),
                        Some(&value) => return self.walk(value, 0, d + 1, Op::Shift(cut)),
                        None => Var(cut + to - 1 - pos),
                    }
                }
                Op::Zonk => Var(i),
            },
            n => n.map(|y, bind| go(y, cut + bind))?,
        };
        let y = if original == node { x } else {
            let name = if !self.labels.is_empty() && matches!(node, Pi(..) | Lam(..) | Sigma(..)) { self.labelled(x) } else { None };
            self.binder(node, name)?
        };
        if matches!(op, Op::Zonk) {
            self.remember(x, y)
        }
        if once { self.rewritten.insert(x, cut, y); }
        if let Some(k) = key { self.moved.insert(k, y); }
        Ok(y)
    }
    pub(crate) fn remember(&mut self, x: ExprId, y: ExprId) {
        self.normal.insert(x, y);
        self.normal.insert(y, y);
    }
    pub(crate) fn filled_before(&self, x: ExprId) -> Option<ExprId> { self.normal.get(x, |y| self.about[y.index()].holes) }
    // Follow both kinds of function edge on one explicit stack. Cache a
    // bare solution before consuming any of its caller's arguments.
    pub(crate) fn spine(&mut self, x: ExprId, d: usize) -> Result<ExprId> {
        let start = self.stack.len();
        let result = self.reduce_spine(x, d, start);
        self.stack.truncate(start);
        result
    }
    pub(crate) fn reduce_spine(&mut self, mut x: ExprId, d: usize, start: usize) -> Result<ExprId> {
        let mut y = loop {
            self.tick(d)?;
            if let Some(y) = self.filled_before(x) { break y; }
            let next = match self.get(x) {
                App(f, _) => f,
                Meta(m) => match self.slots[m.0 as usize].solution {
                    Some(v) => v,
                    None => break x,
                },
                _ => break self.walk(x, 0, d, Op::Zonk)?,
            };
            self.stack.push(x);
            x = next;
        };
        self.remember(x, y);
        while self.stack.len() > start {
            let mut id = self.stack.pop().unwrap();
            if let App(f, arg) = self.get(id) {
                let a = self.walk(arg, 0, d + 1, Op::Zonk)?;
                y = if let Lam(_, body) = self.get(y)
                    && !matches!(self.get(f), Lam(..))
                {
                    // A solution takes every name in scope. Give it all of
                    // them at once, or each one rewrites the types of the rest.
                    let (mut body, mut args) = (body, vec![a]);
                    while let Lam(_, rest) = self.get(body) && self.stack.len() > start
                        && let next = self.stack[self.stack.len() - 1] && let App(_, arg) = self.get(next)
                    {
                        self.stack.pop();
                        args.push(self.walk(arg, 0, d + 1, Op::Zonk)?);
                        (id, body) = (next, rest);
                    }
                    let r = self.instantiate(body, &args)?;
                    self.walk(r, 0, d + 1, Op::Zonk)?
                } else if f == y && a == arg {
                    id
                } else {
                    self.put(App(y, a))?
                };
            }
            self.remember(id, y);
        }
        Ok(y)
    }
    /// A bound on the variables a term mentions, except through metavariables.
    pub fn bound(&self, x: ExprId) -> u32 { self.about[x.index()].loose }
    /// Whether a term mentions no variables, except through metavariables.
    pub fn is_closed(&self, x: ExprId) -> bool { self.loose(x) == 0 }
    /// One more than the largest index of a variable that is free in `x`, or 0.
    pub fn loose(&self, x: ExprId) -> u32 { self.about[x.index()].loose }

    pub fn depends_on(&mut self, x: ExprId, index: u32, d: usize) -> Result<bool> {
        let about = self.about[x.index()];
        if about.loose <= index { return Ok(false) }
        if index < 63 {
            let bit = (about.free >> index) & 1 != 0;
            if !bit || (about.free & (1 << 63)) == 0 { return Ok(bit) }
        }
        self.finds(x, index, d, &mut HashSet::default())
    }

    /// Whether `x` mentions any free variable with index `< depth`.
    pub fn has_free_below(&mut self, x: ExprId, depth: u32) -> Result<bool> {
        if depth == 0 { return Ok(false) }
        let about = self.about[x.index()];
        if about.loose == 0 { return Ok(false) }
        if depth <= 63 {
            let mask = (1u64 << depth) - 1;
            let hit = (about.free & mask) != 0;
            if !hit || (about.free & (1 << 63)) == 0 { return Ok(hit) }
        }
        for i in 0..depth {
            if self.depends_on(x, i, 0)? { return Ok(true) }
        }
        Ok(false)
    }

    /// Smallest free de Bruijn variable `>= under` (shifted down by `under`),
    /// when `About.free` has exact bits (`bit 63` clear). Returns `None` if
    /// bit 63 is set and the caller must walk the term.
    pub(crate) fn least_free(&self, x: ExprId, under: u32) -> Option<Option<u32>> {
        let about = self.about[x.index()];
        if about.loose <= under { return Some(None) }
        if (about.free & (1 << 63)) != 0 { return None }
        if under >= 63 { return Some(None) }
        let shifted = about.free >> under;
        Some(if shifted == 0 { None } else { Some(shifted.trailing_zeros()) })
    }

    /// `without` has the terms that don't mention the variable. A term that is
    /// used in many places is looked through once.
    pub(crate) fn finds(&mut self, x: ExprId, index: u32, d: usize, without: &mut HashSet<(ExprId, u32)>) -> Result<bool> {
        let about = self.about[x.index()];
        if about.loose <= index { return Ok(false) }
        if index < 63 {
            let bit = (about.free >> index) & 1 != 0;
            if !bit || (about.free & (1 << 63)) == 0 { return Ok(bit) }
        }
        if let Var(i) = self.get(x) { return Ok(i == index) }
        if without.contains(&(x, index)) { return Ok(false) }
        self.tick(d)?;
        let mut found = false;
        self.get(x).map(|child, bind| {
            found = found || self.finds(child, index + bind, d + 1, without)?;
            Ok(child)
        })?;
        if !found { without.insert((x, index)); }
        Ok(found)
    }

    /// Whether a variable is written in a term. What a hole could mention
    /// doesn't count.
    pub(crate) fn mentions(&mut self, x: ExprId, index: u32, d: usize) -> Result<bool> {
        // A term can have the same part many times.
        let mut seen = heather_k1::hash::HashSet::default();
        let mut todo = vec![(x, index)];
        while let Some((x, index)) = todo.pop() {
            if self.about[x.index()].loose <= index { continue }
            self.tick(d)?;
            if self.get(x) == Var(index) { return Ok(true) }
            if matches!(self.head_of(x), Meta(_)) || !seen.insert((x, index)) { continue }
            self.get(x).map(|child, bind| { todo.push((child, index + bind)); Ok(child) })?;
        }
        Ok(false)
    }

    /// Whether the type of a later argument mentions the one before `rest`.
    pub fn arguments_need(&mut self, mut rest: ExprId, d: usize) -> Result<bool> {
        let mut index = 0;
        while let Pi(domain, after) = self.get(rest) {
            if self.depends_on(domain, index, d)? { return Ok(true) }
            (rest, index) = (after, index + 1);
        }
        Ok(false)
    }

    // Abstract indices and the scrutinee simultaneously, respecting inner binders.
    pub fn abstract_vars(&mut self, body: ExprId, targets: &[ExprId]) -> Result<ExprId> {
        let vars: Vec<_> = targets.iter().map(|&t| match self.get(t) {
            Var(i) => Some(i),
            _ => None,
        }).collect();
        self.rewrite(body, 0, Op::Abstract(&vars))
    }

    /// Put a term of a context with `from` entries into one with `to`, which only
    /// adds some. `new` has what the entries at some positions became.
    pub(crate) fn transport(&mut self, x: ExprId, from: usize, to: usize, new: &HashMap<usize, ExprId>) -> Result<ExprId> {
        self.rewrite(x, 0, Op::Move(from as u32, to as u32, new))
    }

    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
        if n == 0 || matches!(self.get(x), Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..)) {
            return Ok(x);
        }
        self.walk(x, 0, 0, Op::Shift(n))
    }
    pub(crate) fn shift_at(&mut self, x: ExprId, by: u32, cut: u32) -> Result<ExprId> {
        if by == 0 || self.about[x.index()].loose <= cut {
            return Ok(x);
        }
        self.walk(x, cut, 0, Op::Shift(by))
    }
    pub(crate) fn replace_at(&mut self, x: ExprId, args: &[ExprId], cut: u32) -> Result<ExprId> {
        if args.is_empty() || self.about[x.index()].loose <= cut {
            return Ok(x);
        }
        self.rewritten.start();
        self.walk(x, cut, 0, Op::Apply(args))
    }
    // Parameter domains are open over exactly the preceding telescope.
    pub fn instantiate_domain(&mut self, dom: ExprId, args: &[ExprId]) -> Result<ExprId> {
        self.rewrite(dom, 0, Op::Prefix(args))
    }
    /// The body of a function of several arguments, with those put in. Other
    /// variables move down.
    pub(crate) fn instantiate(&mut self, body: ExprId, args: &[ExprId]) -> Result<ExprId> {
        let k = args.len() as u32;
        if self.about[body.index()].loose <= k
            && args.iter().enumerate().all(|(j, &a)| self.get(a) == Var(k - 1 - j as u32))
        {
            return Ok(body);
        }
        self.rewrite(body, 0, Op::Apply(args))
    }

    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        match self.get(x) {
            Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..) => Ok(x),
            Var(0) => Ok(a),
            _ => self.walk(x, 0, 0, Op::Sub(a)),
        }
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        if self.trail.is_empty() || !self.about[x.index()].holes { return Ok(x); }
        self.walk(x, 0, 0, Op::Zonk)
    }

    pub(crate) fn assign(&mut self, module: &Module, mut x: ExprId, mut rhs: ExprId) -> Result<bool> {
        // The outermost argument becomes de Bruijn index zero.
        let mut vars = Inverse::default();
        let mut whole = vec![];
        let mut domains = std::mem::take(&mut self.domains);
        domains.clear();
        while let App(f, a) = self.get(x) {
            self.tick(0)?;
            let i = match self.get(a) {
                Var(i) => i,
                // A field of a variable is as good as a variable, if the rest
                // of it isn't used. The only value of its type can't matter.
                _ => {
                    let own = ASIDE + vars.len;
                    let Some(of) = self.field_of_variable(module, a) else { return Ok(false) };
                    if let Some(of) = of { whole.push(of); rhs = self.set_aside(rhs, a, own, 0, &mut HashMap::default())?; }
                    own
                }
            };
            // The last arguments come first here.
            let i = if self.presuming && vars.lookup(i).is_some() { ASIDE + vars.len } else { i };
            if !vars.push(i) {
                return Ok(false);
            }
            x = f;
        }
        if whole.iter().any(|&i| vars.lookup(i).is_some()) { return Ok(false) }
        let Meta(m) = self.get(x) else {
            return Ok(false);
        };
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in 0..vars.len {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else {
                return Err("meta arity".into());
            };
            domains.push(a);
            ty = b;
        }
        let mut body = match self.rewrite(rhs, 0, Op::Invert(&vars)) {
            Err(e) if e.message == "scope escape" && self.prune(module, &vars, rhs)? => {
                let rhs = self.zonk(rhs)?;
                self.rewrite(rhs, 0, Op::Invert(&vars))?
            }
            Err(e) if e.message == "scope escape" && !whole.is_empty() => { self.domains = domains; return Ok(false) }
            body => body?,
        };
        // `f`, and not `λ x => f(x)`. A rewrite looks for what is written. With `g(a)` for
        // `λ x => g(a, x)` too, two proofs in lib/native don't go through.
        if domains.len() == self.slots[m.0 as usize].scope + 1 && let App(f, x) = self.get(body) && matches!(self.get(x), Var(0)) && let Var(i @ 1..) = self.get(f) {
            body = self.put(Var(i - 1))?;
            domains.pop();
        }
        for &a in domains.iter().rev() {
            body = self.put(Lam(a, body))?;
        }
        self.domains = domains;
        // Both the RHS and Pi domains were zonked before abstraction.
        // Check the actual candidate, including every new binder annotation.
        self.occurs(m, body)?;
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }
    /// The variable that `x` is a field of. `Some(None)` for a record without
    /// fields.
    pub(crate) fn field_of_variable(&self, module: &Module, mut x: ExprId) -> Option<Option<u32>> {
        let (mut fields, start) = (0, x);
        loop {
            match self.get(x) {
                Var(i) => return (fields > 0).then_some(Some(i)),
                Fst(y) | Snd(y) => x = y,
                Triv(_) if x == start => return Some(None),
                _ => {
                    let (h, args) = self.head_args(x);
                    let Global(id, _) = h else { return None };
                    if x == start && let Some(family) = module.built_by(id) {
                        let f = &module.families[&family];
                        return (f.eta && f.contents(0).0 == 0).then_some(None)
                    }
                    let &(family, _) = module.observations.get(&id)?;
                    let f = &module.families[&family];
                    if !f.eta || f.class || args.len() != f.params.len() + 1 { return None }
                    x = args[f.params.len()];
                }
            }
            fields += 1;
        }
    }

    /// `x` with the variable `own` in place of `part`.
    pub(crate) fn set_aside(&mut self, x: ExprId, part: ExprId, own: u32, depth: u32, memo: &mut HashMap<(ExprId, u32), ExprId>) -> Result<ExprId> {
        if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
        self.tick(0)?;
        let y = if x == self.shift(part, depth)? { self.put(Var(own + depth))? } else {
            let old = self.get(x);
            let node = old.map(|y, under| self.set_aside(y, part, own, depth + under, memo))?;
            if node == old { x } else { self.put(node)? }
        };
        memo.insert((x, depth), y);
        Ok(y)
    }

    /// The hole that a term is, what fills it, and the hole on its variables.
    /// One hole can be filled by another.
    pub(crate) fn filled(&self, mut x: ExprId) -> Option<(MetaId, ExprId, ExprId)> {
        loop {
            let m = self.flex(x)?;
            let solution = self.slots[m.0 as usize].solution?;
            if !matches!(self.get(solution), Meta(_)) { return Some((m, solution, x)) }
            x = solution;
        }
    }
    /// Whether a term is the same everywhere: it mentions no variables and has no holes.
    pub(crate) fn stands_alone(&self, x: ExprId) -> bool { self.about[x.index()].loose == 0 && !self.about[x.index()].holes }
    /// Whether a term has holes, filled or not.
    pub(crate) fn has_holes(&self, x: ExprId) -> bool { self.about[x.index()].holes }
    pub(crate) fn is_filled(&self, m: MetaId) -> bool { self.slots[m.0 as usize].solution.is_some() }
}

impl Arena {
    /// Apply every function that is written out where it is called.
    pub(crate) fn beta_inside(&mut self, x: ExprId, memo: &mut HashMap<ExprId, ExprId>, d: usize) -> Result<ExprId> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.tick(d)?;
        let old = self.get(x);
        let node = old.map(|c, _| self.beta_inside(c, memo, d + 1))?;
        // A binder keeps the name that the source gave it.
        let mut y = if node == old { x } else { let name = self.labelled(x); self.binder(node, name)? };
        if let App(f, _) = node && matches!(self.get(f), Lam(..)) {
            let done = self.beta(y)?;
            y = self.beta_inside(done, memo, d + 1)?;
        }
        memo.insert(x, y);
        Ok(y)
    }
}

