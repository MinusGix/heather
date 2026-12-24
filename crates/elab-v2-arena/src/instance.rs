//! Discriminate on class and rigid argument heads. Unknown heads on
//! either side broaden the search. Always recheck under a solver mark.
use heather_k1::hash::HashSet;
use super::*;
use std::{cell::{Cell, RefCell}, collections::BinaryHeap};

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
        self.size_by(t, |a, e| Ok((1, if let App(f, x) | Pi(f, x) | Lam(f, x) = a.get(e) { vec![f, x] } else { vec![] })))
    }

    // An alias is as large as what it stands for, wherever it occurs.
    fn unfolded_weight(&mut self, module: &Module, t: E) -> Result<Size> {
        self.size_by(t, |a, e| {
            let e = a.whnf(module, e, 0)?;
            if let Pi(x, y) | Lam(x, y) = a.get(e) { return Ok((1, vec![x, y])) }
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

    /// The next of the `ways` to decide something. There may be no more.
    pub(super) fn next_way(&mut self, goal: E, ways: &RefCell<Ways>) -> Result<E> {
        ways.borrow_mut().begin();
        let mut search = Search::new(self.ctx, &self.locals);
        search.ways = Some(ways);
        search.run(self.module, self.a, goal)
    }

    pub fn defer(&mut self, ty: E) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        self.a.asked_about(ty)?;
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
    /// If it isn't enough to find one instance.
    ways: Option<&'a RefCell<Ways>>,
}

/// All ways to decide some propositions, one after another. Which one comes first
/// doesn't depend on what else is imported.
///
/// Each proposition has its own choices, also one that another needs for its
/// decision. So `P ∧ Q` takes as many tries as `P` and `Q` one after the other.
#[derive(Default)]
pub(super) struct Ways {
    class: Option<u32>,
    known: HashMap<Vec<u64>, Way>,
    /// The propositions that are being decided, from the outside in.
    open: Vec<Choices>,
    /// Those that are decided. What one needs comes before it.
    made: Vec<Decided>,
}
#[derive(Clone)]
enum Way {
    /// These choices, or the next ones that lead somewhere.
    From(Vec<usize>),
    /// These work.
    Good(Vec<usize>),
    None,
}
/// Which candidate each goal takes, in the order in which they are met.
#[derive(Default)]
struct Choices { first: Vec<usize>, taken: Vec<usize> }
/// A decision with its type, and the choices that led there.
#[derive(Clone)]
pub(super) struct Decided { pub value: E, pub ty: E, claim: Vec<u64>, taken: Vec<usize> }

impl Ways {
    pub fn new(class: u32) -> Self { Self { class: Some(class), ..Self::default() } }
    fn begin(&mut self) { self.open.clear(); self.made.clear(); }

    /// What the last search decided, without what is known to work.
    pub fn untested(&self) -> Vec<Decided> {
        self.made.iter().filter(|d| !matches!(self.known.get(&d.claim), Some(Way::Good(_)))).cloned().collect()
    }
    /// Whether this decision is of use. If not, the next search makes another one.
    pub fn tested(&mut self, d: Decided, good: bool) {
        let mut taken = d.taken;
        let way = match taken.last_mut() {
            _ if good => Way::Good(taken),
            Some(last) => { *last += 1; Way::From(taken) }
            None => Way::None,
        };
        self.known.insert(d.claim, way);
    }

    /// Where to start with the candidates for the next goal, if not every way is
    /// open there.
    fn start(&self) -> Option<usize> {
        let Choices { first, taken } = self.open.last()?;
        if first.starts_with(taken) { first.get(taken.len()).copied() } else { None }
    }
    fn size(&self) -> (usize, usize) { (self.made.len(), self.open.last().map_or(0, |c| c.taken.len())) }
    fn back(&mut self, (made, taken): (usize, usize)) {
        self.made.truncate(made);
        if let Some(c) = self.open.last_mut() { c.taken.truncate(taken); }
    }
}
impl<'a> Search<'a> {
    fn new(ctx: &'a [(Option<SymId>, E)], locals: &'a [usize]) -> Self { Self { ctx, locals, deep: Cell::new(false), ways: None } }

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

    /// The candidates for a goal, the best one first. With `ways`, those of the
    /// library come first, and before those the ones of `std::core` and of the
    /// modules that declare what the goal is about. So an import can't get ahead
    /// of an instance that was always there.
    fn candidates<'m>(&self, module: &'m Module, a: &Arena, ty: E, key: Key) -> Vec<&'m (u32, Vec<Mode>, i32, u8)> {
        let mut found: Vec<_> = module.instances.candidates(key).filter(|x| module.knows(x.0)).collect();
        if self.ways.is_none() { return found }
        let (mut homes, mut todo) = (HashSet::default(), vec![ty]);
        while let Some(x) = todo.pop() {
            if let Global(id, _) = a.get(x) { homes.insert(module.origin(id)); }
            todo.extend(a.get(x).children());
        }
        found.sort_by_cached_key(|&&(id, _, priority, specific)| {
            let home = module.origin(id);
            let within = |root: &str| home.is_some_and(|name| name.strip_prefix(root).is_some_and(|rest| rest.starts_with("::")));
            (!homes.contains(&home) && !within("std::core"), !within("std"), std::cmp::Reverse((priority, specific)), home, module.global_name(id))
        });
        found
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
        let claim = match self.ways {
            Some(ways) if matches!(key[0], Head::Global(id) if Some(id) == ways.borrow().class) && a.unsolved(ty)? == 0 => a.pattern_key(ty),
            _ => None,
        };
        let (Some(ways), Some(claim)) = (self.ways, claim) else { return self.search_with(module, a, (ty, key), path, failed, hit_cycle) };
        let first = match ways.borrow().known.get(&claim).cloned() {
            Some(Way::None) => return Err(NONE.into()),
            Some(Way::From(first) | Way::Good(first)) => first,
            None => vec![],
        };
        ways.borrow_mut().open.push(Choices { first, taken: vec![] });
        let mut cycle = false;
        let found = self.search_with(module, a, (ty, key), path, failed, &mut cycle);
        *hit_cycle |= cycle;
        let mut ways = ways.borrow_mut();
        let taken = ways.open.pop().unwrap().taken;
        match &found {
            Ok(value) => ways.made.push(Decided { value: *value, ty, claim, taken }),
            Err(e) if e.message == NONE && !cycle => { ways.known.insert(claim, Way::None); }
            Err(_) => {}
        }
        found
    }

    fn search_with(
        &self,
        module: &Module,
        a: &mut Arena,
        (ty, key): (E, Key),
        path: &mut Vec<(Head, Size, E)>,
        failed: &mut HashSet<Vec<u64>>,
        hit_cycle: &mut bool,
    ) -> Result<E> {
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
        // Those before this one were tried in an earlier search.
        let start = self.ways.and_then(|ways| ways.borrow().start());
        for (at, (id, modes, _, _)) in self.candidates(module, a, ty, key.clone()).into_iter().enumerate().skip(start.unwrap_or(0)) {
            a.tick(0)?;
            let (mark, size) = (a.mark(), self.ways.map(|ways| ways.borrow().size()));
            if let Some(ways) = self.ways && let Some(c) = ways.borrow_mut().open.last_mut() { c.taken.push(at); }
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
                    } else if matches!(a.get(dom), Pi(..)) { a.is_asked(arg); }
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
            if let (Some(ways), Some(size)) = (self.ways, size) { ways.borrow_mut().back(size); }
        }
        if local_cycle {
            *hit_cycle = true;
        } else if let Some(mk) = memo_key && start.is_none() {
            failed.insert(mk);
        }
        module.missing.no_instance(&key);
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
