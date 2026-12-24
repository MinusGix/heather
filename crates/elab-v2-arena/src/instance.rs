//! Discriminate on class and rigid argument heads. Unknown heads on
//! either side broaden the search. Always recheck under a solver mark.
use heather_k1::hash::HashSet;
use super::*;
use std::{cell::Cell, collections::BinaryHeap};

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
pub(super) enum Head {
    Global(u32),
    Nat,
    Literal(u64),
    Any,
}
type Key = Vec<Head>;
/// How large a term is as it is written, and how many different parts it has.
type Size = (usize, usize);
#[derive(Clone, Default)]
struct Branch {
    edges: HashMap<Head, u32>,
    entries: Vec<usize>,
}
#[derive(Clone, Default)]
pub(super) struct Trie {
    nodes: Vec<Branch>,
    // (decl_id, modes, priority, specificity)
    entries: Vec<(u32, Vec<Mode>, i32, u8)>,
}
impl Trie {
    pub fn insert(&mut self, key: Key, id: u32, modes: Vec<Mode>) -> (i32, u8) {
        self.insert_with_priority(key, id, modes, 0)
    }
    pub fn insert_with_priority(&mut self, key: Key, id: u32, modes: Vec<Mode>, priority: i32) -> (i32, u8) {
        let specificity = key.iter().skip(1).filter(|&&h| h != Head::Any).count() as u8;
        if self.nodes.is_empty() {
            self.nodes.push(Branch::default())
        }
        let mut node = 0;
        for h in key {
            let next = self.nodes.len() as u32;
            node = *self.nodes[node].edges.entry(h).or_insert(next) as usize;
            if node == self.nodes.len() {
                self.nodes.push(Branch::default())
            }
        }
        self.nodes[node].entries.push(self.entries.len());
        self.entries.push((id, modes, priority, specificity));
        (priority, specificity)
    }
    pub fn ids(&self) -> impl Iterator<Item = u32> { self.entries.iter().map(|e| e.0) }

    pub(super) fn candidates(&self, key: Key) -> impl Iterator<Item = &(u32, Vec<Mode>, i32, u8)> {
        let mut frontier: Vec<u32> = (0..u32::from(!self.nodes.is_empty())).collect();
        let mut next = vec![];
        for h in key {
            for i in frontier.drain(..) {
                let edges = &self.nodes[i as usize].edges;
                if h == Head::Any {
                    next.extend(edges.values().copied())
                } else {
                    next.extend(edges.get(&h).copied());
                    next.extend(edges.get(&Head::Any).copied())
                }
            }
            std::mem::swap(&mut frontier, &mut next);
        }
        // The latest declaration goes first, whenever it was loaded.
        let mut heap = BinaryHeap::new();
        for i in frontier {
            let entries = &self.nodes[i as usize].entries;
            for &id in entries {
                let (decl, _, prio, spec) = self.entries[id];
                heap.push((prio, spec, decl, id));
            }
        }
        std::iter::from_fn(move || {
            let (.., id) = heap.pop()?;
            Some(&self.entries[id])
        })
    }
}
impl Module {
    /// Whether this takes a class instance to the one of a parent.
    fn is_part(&self, id: u32) -> bool {
        self.observations.get(&id).is_some_and(|&(of, _)| {
            let f = &self.families[&of];
            f.class && ((id - of - 2) as usize) < f.parents.len()
        })
    }
}
impl Arena {
    pub fn key(&mut self, module: &Module, t: E) -> Result<Key> {
        let t = self.whnf(module, t, 0)?;
        let (Global(class, _), args) = self.head_args(t) else {
            return Err("expected instance class".into());
        };
        let mut key = vec![Head::Global(class)];
        for arg in args.into_iter().take(7) {
            let arg = self.whnf(module, arg, 0)?;
            key.push(match self.head_of(arg) {
                // The part of an unknown instance can be that of any instance.
                Global(i, _) if module.is_part(i) => Head::Any,
                Global(i, _) => Head::Global(i),
                Nat => Head::Nat,
                Zero => Head::Literal(0),
                Lit(n) => Head::Literal(n),
                _ => Head::Any,
            })
        }
        Ok(key)
    }
    /// Whether a class says nothing about the type that it should be for: `Compare<?>`.
    fn is_vague(&mut self, module: &Module, t: E) -> Result<bool> {
        let t = self.zonk(t)?;
        let t = self.whnf(module, t, 0)?;
        let (Global(class, _), args) = self.head_args(t) else { return Ok(false) };
        let modes = module.modes.get(&class);
        let mut about = args.iter().enumerate().filter(|(i, _)| modes.and_then(|ps| ps.get(*i)).is_none_or(|p| p.mode != Mode::Inst)).peekable();
        Ok(about.peek().is_some() && about.all(|(_, &x)| self.open_head(x)))
    }

    /// How large a term is, for the search to end: a need can only lead to a smaller
    /// one of its kind. `parts` says what a term has besides its parts, and those.
    /// A part that is there many times is counted as often, but looked at once. If
    /// that is too many to count, the number of different parts tells terms apart.
    fn size_by(&mut self, t: E, mut parts: impl FnMut(&mut Self, E) -> Result<(usize, Vec<E>)>) -> Result<Size> {
        let mut sizes: HashMap<E, usize> = HashMap::default();
        let mut todo = vec![(t, None)];
        while let Some((e, seen)) = todo.pop() {
            if sizes.contains_key(&e) { continue }
            let (own, kids) = match seen {
                Some(seen) => seen,
                None => { self.tick(0)?; parts(self, e)? }
            };
            let mut size = own;
            let mut missing = vec![];
            for k in &kids {
                match sizes.get(k) { Some(&n) => size = size.saturating_add(n), None => missing.push((*k, None)) }
            }
            if missing.is_empty() { sizes.insert(e, size); continue }
            todo.push((e, Some((own, kids))));
            todo.extend(missing);
        }
        Ok((sizes[&t], sizes.len()))
    }

    fn weight(&mut self, t: E) -> Result<Size> {
        self.size_by(t, |a, e| Ok((1, if let App(f, x) | Pi(f, x) = a.get(e) { vec![f, x] } else { vec![] })))
    }

    // An alias is as large as what it stands for, wherever it occurs.
    fn unfolded_weight(&mut self, module: &Module, t: E) -> Result<Size> {
        self.size_by(t, |a, e| {
            let e = a.whnf(module, e, 0)?;
            if let Pi(x, y) = a.get(e) { return Ok((1, vec![x, y])) }
            let (_, args) = a.head_args(e);
            Ok((1 + args.len(), args))
        })
    }

    /// Take the first goal about a type that is known, or else the first one. In
    /// `F: Write, D: Files<F>` the instance for `D` can tell what `F` is, and
    /// without that any instance of `Write` would do.
    fn next_known<T>(&mut self, goals: &mut std::collections::VecDeque<T>, ty: impl Fn(&T) -> E) -> Result<Option<T>> {
        for i in 0..goals.len() {
            let (_, args) = self.head_args(ty(&goals[i]));
            let known = match args.first() {
                Some(&of) if self.unsolved(of)? != 0 => { let of = self.zonk(of)?; !matches!(self.head_of(of), Meta(_)) }
                _ => true,
            };
            if known { return Ok(goals.remove(i)) }
        }
        Ok(goals.pop_front())
    }
}
#[derive(Clone)]
pub(super) struct Goal {
    hole: E,
    ty: E,
    ctx: Vec<(Option<SymId>, E)>,
    locals: Vec<usize>,
    /// The call that needs it, and an argument there that is a number.
    call: Option<(Index, Option<Index>)>,
}
impl Elab<'_, '_> {
    // Tactic and operator lookup is immediate. Keep unrelated implicit
    // arguments in the pending queue until ordinary elaboration resolves them.
    pub(super) fn algebra_instance(&mut self, ty: E) -> Result<E> {
        Search::new(self.ctx, &self.locals).run(self.module, self.a, ty)
    }

    pub fn defer(&mut self, ty: E) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        self.pending.push(Goal {
            hole,
            ty,
            ctx: self.ctx.clone(),
            locals: self.locals.clone(),
            call: None,
        });
        Ok(hole)
    }
    /// The same for the function `h`, called with these arguments.
    pub(super) fn defer_for(&mut self, ty: E, h: Index, args: &[s::Node<s::Arg>]) -> Result<E> {
        let hole = self.defer(ty)?;
        let number = args.iter().map(|a| a.kind.value).find(|&i| matches!(self.ast[i].kind, X::Nat(_)));
        self.pending.last_mut().unwrap().call = Some((h, number));
        Ok(hole)
    }
    /// Nothing gives what `goal` asks for, or it was too deep to tell.
    fn no_instance(&mut self, goal: Goal, deep: bool) -> Box<Error> {
        let ty = self.a.zonk(goal.ty).unwrap_or(goal.ty);
        let counts = self.a.head_args(ty).1.first() == Some(&E::NAT);
        let mut ctx = goal.ctx;
        std::mem::swap(self.ctx, &mut ctx);
        let shown = self.format_local(ty, self.ctx.len());
        std::mem::swap(self.ctx, &mut ctx);
        let mut text = if deep { format!("no instance of `{shown}` was found: {DEEP}") } else { format!("there is no instance of `{shown}`") };
        if counts && let Some((_, Some(number))) = goal.call && let X::Nat(n) = self.ast[number].kind {
            let n = self.ast[n];
            text.push_str(&format!(". Nothing says which type `{n}` has here, so it is a `Nat`. Write the type, as in `({n}: T)`"));
        }
        if !deep && let Ok(key) = self.a.key(self.module, ty)
            && let Some(home) = self.module.instances.candidates(key).find_map(|x| self.module.keeper(x.0))
        {
            text.push_str(&format!(". There is one in `{home}`, but it is private to that module"));
        }
        let error = tactics::err(text);
        if let Some((h, _)) = goal.call { error.at(self.ast[h].span) } else { error }
    }
    pub fn implicit(&mut self, ty: E) -> Result<E> {
        let term = self.a.fresh(self.ctx, ty)?;
        if let Sort(level) = self.a.get(ty) && (level != 0 || self.a.levels.any()) {
            self.inferred.push(InferredType { term, level, ctx: std::rc::Rc::new(self.ctx.clone()) });
        }
        Ok(term)
    }
    /// Find the instances whose classes are known already. A comparison may
    /// need the operations they supply. Tells whether there were any.
    pub fn resolve_known(&mut self) -> Result<bool> {
        let (mut ready, mut waiting) = (vec![], vec![]);
        for goal in std::mem::take(&mut self.pending) {
            if self.a.unsolved(goal.ty)? == 0 || self.finds_rest(&goal)? { ready.push(goal) } else { waiting.push(goal) }
        }
        self.pending = ready;
        let found = !self.pending.is_empty();
        let inferred = std::mem::take(&mut self.inferred);
        let result = self.resolve();
        self.inferred = inferred;
        self.pending = waiting;
        result.map(|()| found)
    }

    // Whether the instance says what the other arguments of the class are. It
    // does for `Operator::Source<R, A>` and a known `R`. For another class, it
    // does if `R` is a parameter and only one bound in scope is about it.
    fn finds_rest(&mut self, goal: &Goal) -> Result<bool> {
        let (Global(id, _), args) = self.a.head_args(goal.ty) else { return Ok(false) };
        if args.len() < 2 || self.a.unsolved(args[0])? != 0 { return Ok(false) }
        if args.len() == 2 && self.module.library(super::loops::SOURCE, "Operator::Source") == Some(id) { return Ok(true) }
        let Var(of) = self.a.zonk(args[0]).map(|x| self.a.get(x))? else { return Ok(false) };
        let mut found = 0;
        for &i in &goal.locals {
            let (Global(class, _), given) = self.a.head_args(goal.ctx[i].1) else { continue };
            // From where the bound stands, `R` is nearer.
            let lift = (goal.ctx.len() - i) as u32;
            if class == id && of >= lift && given.first().is_some_and(|&x| self.a.get(x) == Var(of - lift)) { found += 1; }
        }
        Ok(found == 1)
    }

    /// The instances that aren't found yet.
    pub(super) fn waiting_instances(&self) -> HashSet<E> { self.pending.iter().map(|goal| goal.hole).collect() }

    /// Find the instances for the arguments of a tactic that takes rules, all
    /// but those in `outer`. One whose type isn't known stays a
    /// hole, and each use of the rule tells which it is.
    pub(super) fn resolve_rules(&mut self, outer: &HashSet<E>) -> Result<()> {
        let (kept, mut waiting) = std::mem::take(&mut self.pending).into_iter().partition(|goal| outer.contains(&goal.hole));
        self.pending = kept;
        loop {
            for goal in std::mem::take(&mut waiting) {
                if self.a.is_vague(self.module, goal.ty)? { waiting.push(goal) } else { self.pending.push(goal) }
            }
            // What was found can tell what the others are about.
            let done = self.pending.is_empty() || waiting.is_empty();
            self.resolve()?;
            if done { return Ok(()) }
        }
    }
    pub fn resolve(&mut self) -> Result<()> {
        let (mut found, mut goals) = (vec![], std::collections::VecDeque::from(std::mem::take(&mut self.pending)));
        while let Some(goal) = goals.front() {
            // What waited for the others can tell which class this is.
            if !found.is_empty() && self.a.unsolved(goal.ty)? != 0 { self.a.fill(self.module, &std::mem::take(&mut found))?; }
            let Some(goal) = self.a.next_known(&mut goals, |g| g.ty)? else { break };
            match Search::new(&goal.ctx, &goal.locals).run(self.module, self.a, goal.ty) {
                Ok(value) => found.push((goal.hole, value)),
                Err(e) if e.message == NONE || e.message == DEEP => return Err(self.no_instance(goal, e.message == DEEP)),
                Err(e) => return Err(e),
            }
        }
        self.a.fill(self.module, &found)?;
        // Type holes can be solved after leaving the binder that created
        // them. Recover their universe in the original context.
        while let Some(goal) = self.inferred.pop() {
            let mut ctx = std::rc::Rc::unwrap_or_clone(goal.ctx);
            std::mem::swap(self.ctx, &mut ctx);
            let level = self.carrier_level(goal.term, 0);
            std::mem::swap(self.ctx, &mut ctx);
            self.a.levels.unify(goal.level, level?)?;
        }
        Ok(())
    }
}
const NONE: &str = "no instance";
/// How many instances may need one another in a row.
const DEPTH: usize = 24;
pub(super) const DEEP: &str = "the search stops after 24 instances that need one another";
struct Search<'a> {
    ctx: &'a [(Option<SymId>, E)],
    locals: &'a [usize],
    /// Whether it stopped somewhere because of `DEPTH`.
    deep: Cell<bool>,
}
impl<'a> Search<'a> {
    fn new(ctx: &'a [(Option<SymId>, E)], locals: &'a [usize]) -> Self { Self { ctx, locals, deep: Cell::new(false) } }

    fn run(&self, module: &Module, a: &mut Arena, ty: E) -> Result<E> {
        let found = self.search(module, a, ty, &mut vec![], &mut HashSet::default(), &mut false);
        if self.deep.get() && found.as_ref().is_err_and(|e| e.message == NONE) { return Err(DEEP.into()) }
        found
    }

    /// A class at its type, with holes for the instances that it needs.
    fn without_needs(&self, module: &Module, a: &mut Arena, ty: E) -> Result<Option<E>> {
        let ty = a.whnf(module, ty, 0)?;
        let (head, mut args) = a.head_args(ty);
        let Global(class, ls) = head else { return Ok(None) };
        let Some(modes) = module.modes.get(&class).filter(|ps| ps.iter().any(|p| p.mode == Mode::Inst)) else { return Ok(None) };
        let mut kind = a.import(module, module.db.borrow().decl_type(class).map_err(|_| "invalid class")?, ls, 0)?;
        for (i, arg) in args.iter_mut().enumerate() {
            let Pi(dom, rest) = a.get(kind) else { return Ok(None) };
            if modes.get(i).is_some_and(|p| p.mode == Mode::Inst) { *arg = a.fresh(self.ctx, dom)?; }
            kind = a.sub(rest, *arg)?;
        }
        let head = a.put(head)?;
        a.apply(head, &args).map(Some)
    }

    fn search(
        &self,
        module: &Module,
        a: &mut Arena,
        ty: E,
        path: &mut Vec<(Head, Size, E)>,
        failed: &mut HashSet<Vec<u64>>,
        hit_cycle: &mut bool,
    ) -> Result<E> {
        a.tick(path.len())?;
        let ty = a.zonk(ty)?;
        let key = a.key(module, ty)?;
        module.request_instances(&key);
        module.reads.borrow_mut().record_class(module.head_name(key[0]));
        // Check local dictionary hypotheses before consulting negative memoization.
        for &i in self.locals.iter().rev() {
            let lift = (self.ctx.len() - i) as u32;
            let t = a.shift(self.ctx[i].1, lift)?;
            match a.attempt(module, t, ty, false) {
                Ok(()) => return a.put(Var(lift - 1)),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => (),
            }
        }
        // An inherited local dictionary outranks a global default.
        if module.has_parents {
            for &i in self.locals.iter().rev() {
                let lift = (self.ctx.len() - i) as u32;
                let t = a.shift(self.ctx[i].1, lift)?;
                let x = a.put(Var(lift - 1))?;
                if let Some((parent, dom)) = a.inherited(module, x, t, |id, _| key[0] == Head::Global(id))? {
                    match a.attempt(module, dom, ty, false) {
                        Ok(()) => return Ok(parent),
                        Err(e) if e.is_resource_error() => return Err(e),
                        Err(_) => (),
                    }
                }
            }
        }
        // Every instance fits a need such as `Compare<?>`, also `Compare<List<?>>`,
        // which has the same need again, without end.
        if path.iter().any(|&(head, ..)| head == key[0]) && a.is_vague(module, ty)? { return Err("the type of an instance isn't known".into()) }
        let memo_key = a.pattern_key(ty);
        if let Some(ref mk) = memo_key && failed.contains(mk) {
            return Err(NONE.into());
        }
        let weight = a.weight(ty)?;
        let mut decreases = path.len() < DEPTH;
        if !decreases { self.deep.set(true); }
        for &(head, w, outer) in path.iter() {
            if !decreases { break }
            decreases = head != key[0] || weight < w
                || a.unfolded_weight(module, ty)? < a.unfolded_weight(module, outer)?;
        }
        if !decreases {
            *hit_cycle = true;
            return Err("non-decreasing instance search".into());
        }
        let parent = (key[0], weight, ty);
        let mut local_cycle = false;
        for (id, modes, _, _) in module.instances.candidates(key.clone()).filter(|x| module.knows(x.0)) {
            a.tick(0)?;
            let mark = a.mark();
            path.push(parent);
            let mut sub_cycle = false;
            let result: Result<E> = (|| {
                let ls = a.levels.fresh_args(module.arity(*id))?;
                let mut x = a.put(Global(*id, ls))?;
                let mut t = a.import(
                    module,
                    module.db.borrow().decl_type(*id).map_err(|_| "missing instance")?,
                    ls, 0,
                )?;
                let mut subgoals = std::collections::VecDeque::new();
                for mode in modes {
                    let Pi(dom, cod) = a.get(t) else {
                        return Err("instance arity".into());
                    };
                    let arg = a.fresh(self.ctx, dom)?;
                    if *mode == Mode::Inst {
                        subgoals.push_back((arg, dom))
                    }
                    x = a.put(App(x, arg))?;
                    t = a.sub(cod, arg)?;
                }
                // A candidate says `Order<K>(the ≈ of K's ring)`, and which ring
                // that is can't be read off an `≈` that is given by its fields.
                // So find the ring first, and then compare.
                let late = match a.attempt(module, t, ty, false) {
                    Ok(()) => None,
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(e) => {
                        let Some(open) = self.without_needs(module, a, ty)? else { return Err(e) };
                        a.attempt(module, t, open, false)?;
                        Some(open)
                    }
                };
                while let Some((hole, dom)) = a.next_known(&mut subgoals, |g| g.1)? {
                    let value = self.search(module, a, dom, path, failed, &mut sub_cycle)?;
                    a.attempt(module, hole, value, false)?;
                }
                if let Some(open) = late { a.attempt(module, open, ty, false)?; }
                ensure(a.solved_since(&mark), "incomplete candidate")?;
                Ok(x)
            })();
            path.pop();
            if result.is_ok() || result.as_ref().is_err_and(|e| e.is_resource_error()) {
                return result;
            }
            local_cycle |= sub_cycle;
            a.rollback(mark);
        }
        if local_cycle {
            *hit_cycle = true;
        } else if let Some(mk) = memo_key {
            failed.insert(mk);
        }
        Err(NONE.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ordered_matches_agree_with_scan() {
        let mut trie = Trie::default();
        let mut all = vec![];
        let heads = [Head::Any, Head::Nat, Head::Literal(1), Head::Global(2)];
        for x in heads {
            for y in heads {
                let key = vec![Head::Global(0), x, y];
                for _ in 0..2 {
                    trie.insert(key.clone(), all.len() as u32, vec![]);
                    all.push(key.clone());
                }
            }
        }
        for query in &all {
            let mut expected: Vec<_> = all
                .iter()
                .enumerate()
                .filter(|(_, key)| {
                    key.iter()
                        .zip(query)
                        .all(|(&x, &y)| x == Head::Any || y == Head::Any || x == y)
                })
                .map(|(i, key)| {
                    let spec = key.iter().skip(1).filter(|&&h| h != Head::Any).count() as u8;
                    (0i32, spec, i, i as u32)
                })
                .collect();
            expected.sort_by_key(|b| std::cmp::Reverse((b.0, b.1, b.2)));
            let expected: Vec<_> = expected.into_iter().map(|x| x.3).collect();
            let actual: Vec<_> = trie.candidates(query.clone()).map(|x| x.0).collect();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn priority_and_specificity_ordering() {
        let mut trie = Trie::default();
        // Generic inserted AFTER specific: specific must still win at equal priority.
        trie.insert_with_priority(vec![Head::Global(0), Head::Nat], 10, vec![], 0);
        trie.insert_with_priority(vec![Head::Global(0), Head::Any], 20, vec![], 0);
        // Higher priority wins even when less specific.
        trie.insert_with_priority(vec![Head::Global(0), Head::Any], 30, vec![], 5);
        let order: Vec<_> = trie.candidates(vec![Head::Global(0), Head::Nat]).map(|x| x.0).collect();
        assert_eq!(order, vec![30, 10, 20]);
    }
}
