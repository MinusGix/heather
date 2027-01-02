//! Discriminate on class and rigid argument heads. Unknown heads on
//! either side broaden the search. Always recheck under a solver mark.
use heather_k1::hash::HashSet;
use super::*;
use std::{cell::{Cell, RefCell}, cmp::Reverse, collections::BinaryHeap};

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, PartialOrd, Ord)]
pub(super) enum Head {
    Global(u32),
    Fst(u32),
    Nat,
    Literal(u64),
    Any,
}
type Key = Vec<Head>;
/// How large a term is as it is written, and how many different parts it has.
type Size = (usize, usize);
/// The declaration, its parameters, its priority, and how many heads it names.
type Entry = (u32, Vec<Mode>, i32, u8);
#[derive(Clone, Default)]
struct Branch {
    /// Sorted by `Head`; `Head::Any` (if present) is always the last element.
    edges: Vec<(Head, u32)>,
    entries: Vec<usize>,
}
#[derive(Clone, Default)]
pub(super) struct Trie {
    nodes: Vec<Branch>,
    /// Secondary WHNF trie for entries whose surface key differs from their WHNF key.
    fallback_nodes: Vec<Branch>,
    entries: Vec<Entry>,
    /// Per `(class, arg_pos)`, registered reducible non-type surface heads `head_id -> inst_ids`.
    surface_heads: HashMap<(u32, usize), HashMap<u32, Vec<u32>>>,
    surface_classes: HashSet<u32>,
}
impl Trie {
    fn insert_path(nodes: &mut Vec<Branch>, key: &[Head], entry_idx: usize) {
        if nodes.is_empty() {
            nodes.push(Branch::default())
        }
        let mut node = 0;
        for &h in key {
            let next = nodes.len() as u32;
            let edges = &mut nodes[node].edges;
            node = match edges.binary_search_by_key(&h, |&(k, _)| k) {
                Ok(pos) => edges[pos].1 as usize,
                Err(pos) => {
                    edges.insert(pos, (h, next));
                    nodes.push(Branch::default());
                    next as usize
                }
            };
        }
        nodes[node].entries.push(entry_idx);
    }

    pub fn insert(&mut self, key: Key, id: u32, modes: Vec<Mode>) -> (i32, u8) {
        self.insert_with_surface(key, None, id, modes)
    }
    pub fn insert_with_surface(&mut self, whnf_key: Key, surface_key: Option<Key>, id: u32, modes: Vec<Mode>) -> (i32, u8) {
        self.insert_all(whnf_key, surface_key, id, modes, 0)
    }
    #[cfg(test)]
    pub fn insert_with_priority(&mut self, key: Key, id: u32, modes: Vec<Mode>, priority: i32) -> (i32, u8) {
        self.insert_all(key, None, id, modes, priority)
    }
    fn insert_all(&mut self, whnf_key: Key, surface_key: Option<Key>, id: u32, modes: Vec<Mode>, priority: i32) -> (i32, u8) {
        let specificity = whnf_key.iter().skip(1).filter(|&&h| h != Head::Any).count() as u8;
        let entry_idx = self.entries.len();
        self.entries.push((id, modes, priority, specificity));
        if let Some(skey) = surface_key {
            if let Some(&Head::Global(class)) = whnf_key.first() {
                for (pos, (&sh, &wh)) in skey.iter().skip(1).zip(whnf_key.iter().skip(1)).enumerate() {
                    if sh != wh && let Head::Global(h) = sh {
                        self.surface_heads.entry((class, pos)).or_default().entry(h).or_default().push(id);
                        self.surface_classes.insert(class);
                    }
                }
            }
            Self::insert_path(&mut self.nodes, &skey, entry_idx);
            Self::insert_path(&mut self.fallback_nodes, &whnf_key, entry_idx);
        } else {
            Self::insert_path(&mut self.nodes, &whnf_key, entry_idx);
        }
        (priority, specificity)
    }
    pub fn ids(&self) -> impl Iterator<Item = u32> { self.entries.iter().map(|e| e.0) }

    pub(super) fn has_surface_class(&self, module: &Module, class: u32) -> bool {
        if !self.surface_classes.contains(&class) { return false }
        self.surface_heads.iter().any(|(&(c, _), heads)| {
            c == class && heads.values().any(|ids| ids.iter().any(|&id| module.knows(id)))
        })
    }

    pub(super) fn surface_heads_for(&self, class: u32, pos: usize) -> Option<&HashMap<u32, Vec<u32>>> {
        self.surface_heads.get(&(class, pos))
    }

    fn collect_into(
        nodes: &[Branch],
        key: &[Head],
        entries: &[Entry],
        mut seen: Option<&mut HashSet<usize>>,
        heap: &mut BinaryHeap<(i32, u8, u32, usize)>,
    ) {
        if nodes.is_empty() { return }
        let mut frontier: Vec<u32> = vec![0];
        let mut next = vec![];
        for &h in key {
            for i in frontier.drain(..) {
                let edges = &nodes[i as usize].edges;
                if h == Head::Any {
                    next.extend(edges.iter().map(|&(_, dst)| dst));
                } else {
                    if let Ok(pos) = edges.binary_search_by_key(&h, |&(k, _)| k) {
                        next.push(edges[pos].1);
                    }
                    if let Some(&(Head::Any, dst)) = edges.last() {
                        next.push(dst);
                    }
                }
            }
            std::mem::swap(&mut frontier, &mut next);
        }
        for i in frontier {
            for &id in &nodes[i as usize].entries {
                if seen.as_mut().is_none_or(|s| s.insert(id)) {
                    let (decl, _, prio, spec) = entries[id];
                    heap.push((prio, spec, decl, id));
                }
            }
        }
    }

    pub(super) fn candidates(&self, key: Key) -> impl Iterator<Item = &Entry> {
        // The latest declaration goes first, whenever it was loaded.
        let mut heap = BinaryHeap::new();
        Self::collect_into(&self.nodes, &key, &self.entries, None, &mut heap);
        std::iter::from_fn(move || {
            let (.., id) = heap.pop()?;
            Some(&self.entries[id])
        })
    }

    pub(super) fn whnf_candidates(&self, key: Key) -> impl Iterator<Item = &Entry> {
        let mut heap = BinaryHeap::new();
        if self.fallback_nodes.is_empty() {
            Self::collect_into(&self.nodes, &key, &self.entries, None, &mut heap);
        } else {
            let mut seen = HashSet::default();
            Self::collect_into(&self.nodes, &key, &self.entries, Some(&mut seen), &mut heap);
            Self::collect_into(&self.fallback_nodes, &key, &self.entries, Some(&mut seen), &mut heap);
        }
        std::iter::from_fn(move || {
            let (.., id) = heap.pop()?;
            Some(&self.entries[id])
        })
    }
}
/// The operators of a class that make a proposition.
const RELATIONS: [&str; 7] = ["<", "<=", "≈", "#", "∣", "∈", "⊆"];

impl Module {
    fn sort_candidates<'a>(&self, mut found: Vec<&'a Entry>) -> Vec<&'a Entry> {
        if found.len() > 1 { found.sort_by_cached_key(|x| (!self.names.own(x.0), Reverse((x.2, x.3, self.names.age(self.names.origin(x.0).unwrap_or_default()))))); }
        found
    }

    /// What a search tries, in this order: what this module declares, and then
    /// the most special first. Of those, the youngest module and its last one.
    pub(super) fn candidates(&self, key: Key) -> Vec<&Entry> {
        self.sort_candidates(self.instances.candidates(key).filter(|x| self.knows(x.0)).collect())
    }

    pub(super) fn whnf_candidates(&self, key: Key) -> Vec<&Entry> {
        self.sort_candidates(self.instances.whnf_candidates(key).filter(|x| self.knows(x.0)).collect())
    }

    /// The instances that are about a relation such as `x < y` in any order, where
    /// the key has something else last. It can be what `<` is somewhere.
    fn about_relations(&self, key: &[Head]) -> Vec<&Entry> {
        let [before @ .., Head::Global(_) | Head::Fst(_) | Head::Any] = key else { return vec![] };
        if before.is_empty() { return vec![] }
        let mut found = vec![];
        for &class in self.operator_classes.iter().filter(|&&id| self.knows(id)) {
            for (_, field) in self.families[&class].operators.iter().filter(|o| RELATIONS.contains(&&*o.0)) {
                let relation = Head::Global(class + 2 + *field as u32);
                let key = [before, &[relation]].concat();
                self.request_instances(&key);
                // They name a head at every place, so the relation too.
                found.extend(self.instances.whnf_candidates(key).filter(|x| x.3 as usize == before.len() && self.knows(x.0)));
            }
        }
        found.sort_by_cached_key(|x| (!self.names.own(x.0), Reverse((x.2, self.names.age(self.names.origin(x.0).unwrap_or_default()))), self.global_name(x.0)));
        found
    }

    /// The modules that these instances are from.
    fn homes(&self, ids: &[u32]) -> Vec<&str> {
        let mut found: Vec<_> = ids.iter().map(|&id| self.names.origin(id).unwrap_or_default()).collect();
        found.sort_unstable();
        found.dedup();
        found
    }

    /// Whether whoever imports the ones has the others too, if they have all that
    /// the type is `about`. Then no import can come between them.
    fn come_together(&self, about: &[&str], a: &[&str], b: &[&str]) -> bool {
        let brings = |x: &[&str], y: &[&str]| y.iter().all(|m| self.names.brings(x, m) || self.names.brings(about, m));
        brings(a, b) && brings(b, a)
    }

    /// Whether whoever has the ones has the others too.
    pub(super) fn bring(&self, ids: &[u32], others: &[u32]) -> bool {
        let homes = self.homes(ids);
        self.homes(others).iter().all(|m| self.names.brings(&homes, m))
    }

    /// How old something is that is made of these instances.
    pub(super) fn age_of(&self, ids: &[u32]) -> (usize, &str) {
        self.homes(ids).into_iter().map(|m| self.names.age(m)).max().unwrap_or_default()
    }

    /// Whether this takes a class instance to the one of a parent.
    fn is_part(&self, id: u32) -> bool {
        self.observations.get(&id).is_some_and(|&(of, _)| {
            let f = &self.families[&of];
            f.class && ((id - of - 2) as usize) < f.parents.len()
        })
    }

    /// Whether `id` is a type or type family (its codomain is a `Sort`).
    fn is_type_head(&self, id: u32) -> bool {
        let db = self.db.borrow();
        let Ok(mut d) = db.decl_type(id) else { return false };
        while let Some(n) = db.view(d) {
            if n.tag != k1_arena::Tag::Pi { return n.tag == k1_arena::Tag::Sort }
            d = n.children().nth(1).unwrap();
        }
        false
    }
}
impl Arena {
    fn head_of_reduced(&mut self, module: &Module, arg: E) -> Result<Head> {
        Ok(match self.head_of(arg) {
            // The part of an unknown instance can be that of any instance.
            Global(i, _) if module.is_part(i) => Head::Any,
            Global(i, _) => Head::Global(i),
            Fst(x) => {
                let x = self.whnf(module, x, 0)?;
                match self.head_of(x) {
                    Global(i, _) if !module.is_part(i)
                        && !module.observations.contains_key(&i)
                        && !module.recurses_along_proof(i)
                        && (module.declared_name(i).is_some() || module.nat_head_name(i).is_some())
                    => Head::Fst(i),
                    _ => Head::Any,
                }
            }
            Nat => Head::Nat,
            Zero => Head::Literal(0),
            Lit(n) => Head::Literal(n),
            _ => Head::Any,
        })
    }

    pub fn key(&mut self, module: &Module, t: E) -> Result<Key> {
        let t = self.whnf(module, t, 0)?;
        let (Global(class, _), args) = self.head_args(t) else {
            return Err(if matches!(self.get(t), Pi(..)) { tactics::err("an instance is for a class, and this is a function type. Leave the `∀` out, and take its variables as \
                parameters: `inst fn f({ x, y: T }) → Decide<R(x, y)>` is a test for every `x` and `y`, and so gives `Decidable<T>(R)`") } else { "expected instance class".into() });
        };
        let mut key = vec![Head::Global(class)];
        for arg in args.into_iter().take(7) {
            let arg = self.whnf(module, arg, 0)?;
            key.push(self.head_of_reduced(module, arg)?)
        }
        Ok(key)
    }

    /// Compute the WHNF key and, when any non-type argument has a reducible
    /// rigid surface head whose WHNF collapses to a different rigid head, the
    /// surface-head key for fine-grained value-argument discrimination.
    pub fn registration_keys(&mut self, module: &Module, t: E) -> Result<(Key, Option<Key>)> {
        let t = self.whnf(module, t, 0)?;
        let (Global(class, _), args) = self.head_args(t) else {
            return Err(if matches!(self.get(t), Pi(..)) { tactics::err("an instance is for a class, and this is a function type. Leave the `∀` out, and take its variables as \
                parameters: `inst fn f({ x, y: T }) → Decide<R(x, y)>` is a test for every `x` and `y`, and so gives `Decidable<T>(R)`") } else { "expected instance class".into() });
        };
        let mut whnf_key = vec![Head::Global(class)];
        let mut surface_key: Option<Key> = None;
        for arg in args.into_iter().take(7) {
            let arg = self.zonk(arg)?;
            let beta_arg = self.beta(arg)?;
            let surface_id = match self.head_of(beta_arg) {
                Global(i, _) if !module.is_part(i) && !module.observations.contains_key(&i) => Some(i),
                _ => None,
            };
            let reduced = self.whnf(module, beta_arg, 0)?;
            let whead = self.head_of_reduced(module, reduced)?;
            let shead = match surface_id {
                Some(i) if !module.is_type_head(i) && whead != Head::Any && whead != Head::Global(i) => Head::Global(i),
                Some(i) if module.is_type_head(i) && matches!(self.get(reduced), Var(_)) => Head::Global(i),
                _ => whead,
            };
            if shead != whead && surface_key.is_none() {
                surface_key = Some(whnf_key.clone());
            }
            whnf_key.push(whead);
            if let Some(sk) = &mut surface_key { sk.push(shead); }
        }
        Ok((whnf_key, surface_key))
    }

    /// Build a query key for `shown` by exposing non-type arguments only until
    /// they reach a registered surface head for `(class, arg_pos)` not in `excluded`.
    fn surface_query_key(&mut self, module: &Module, shown: E, excluded: &[(usize, u32)]) -> Result<(Key, Vec<(usize, u32)>)> {
        let (Global(class, _), args) = self.head_args(shown) else { return Err("expected instance class".into()) };
        let mut key = vec![Head::Global(class)];
        let mut stopped = vec![];
        for (pos, arg) in args.into_iter().take(7).enumerate() {
            if let Some(heads) = module.instances.surface_heads_for(class, pos)
                && heads.values().any(|ids| ids.iter().any(|&id| module.knows(id)))
            {
                let exposed = self.expose(module, arg, &|id| {
                    !excluded.contains(&(pos, id))
                        && heads.get(&id).is_some_and(|ids| ids.iter().any(|&inst| module.knows(inst)))
                }, 0)?;
                if let Global(id, _) = self.head_of(exposed)
                    && !excluded.contains(&(pos, id))
                    && heads.get(&id).is_some_and(|ids| ids.iter().any(|&inst| module.knows(inst)))
                {
                    key.push(Head::Global(id));
                    stopped.push((pos, id));
                    continue;
                }
                let reduced = self.whnf(module, exposed, 0)?;
                key.push(self.head_of_reduced(module, reduced)?);
            } else {
                let reduced = self.whnf(module, arg, 0)?;
                key.push(self.head_of_reduced(module, reduced)?);
            }
        }
        Ok((key, stopped))
    }
    /// The declarations that a term names.
    pub(super) fn mentioned(&mut self, t: E) -> Result<Vec<u32>> {
        let (mut todo, mut seen, mut found) = (vec![t], HashSet::default(), vec![]);
        while let Some(e) = todo.pop() {
            let e = self.solved(e);
            if !seen.insert(e) { continue }
            self.tick(0)?;
            let node = self.get(e);
            if let Global(id, _) = node { found.push(id); }
            node.map(|child, _| { todo.push(child); Ok(child) })?;
        }
        Ok(found)
    }

    /// `t` is about `?x < ?y` in some order, and `ty` about `List::Lt(a, b)`. If that is
    /// the `<` of an order, `?x` is `a`, `?y` is `b`, and their type tells which order.
    /// Whether it is, is seen by comparing the two once the order is found.
    fn is_relation(&mut self, module: &Module, t: E, ty: E) -> Result<bool> {
        let [(f, xs), (g, ys)] = [t, ty].map(|x| self.head_args(x));
        let ([xs @ .., x], [ys @ .., y]) = (&xs[..], &ys[..]) else { return Ok(false) };
        if !matches!((f, g), (Global(f, _), Global(g, _)) if f == g) || xs.len() != ys.len() { return Ok(false) }
        let [(relation, given), (claim, claimed)] = [*x, *y].map(|x| self.head_args(x));
        let (Global(relation, ls), Global(claim, claim_ls)) = (relation, claim) else { return Ok(false) };
        let Some(&(class, _)) = module.observations.get(&relation) else { return Ok(false) };
        let (instance, operands) = given.split_at(given.len().min(module.families[&class].params.len() + 1));
        let Some(before) = claimed.len().checked_sub(operands.len()) else { return Ok(false) };
        let related = [self.fields(module, relation, ls, instance)?, self.fields(module, claim, claim_ls, &claimed[..before])?];
        let [Pi(open, _), Pi(of, _)] = related.map(|x| self.get(x)) else { return Ok(false) };
        for (x, y) in [(open, of)].into_iter().chain(xs.iter().copied().zip(ys.iter().copied())).chain(operands.iter().copied().zip(claimed[before..].iter().copied())) {
            self.attempt(module, x, y, false)?;
        }
        Ok(true)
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
        self.size_by(t, |a, e| Ok((1, a.get(e).children().collect())))
    }

    /// The same with all that is known by now. After a loop, a variable stands for the whole
    /// loop, and that has the ones before it in it many times.
    fn whole_weight(&mut self, t: E) -> Result<usize> { let t = self.zonk(t)?; Ok(self.weight(t)?.0) }

    /// Whether two goals are the same but for what isn't known in them.
    fn looks_like(&mut self, x: E, y: E) -> Result<bool> {
        let (mut todo, mut seen) = (vec![(self.zonk(x)?, self.zonk(y)?)], HashSet::default());
        while let Some((x, y)) = todo.pop() {
            if x == y || !seen.insert((x, y)) || self.open_head(x) && self.open_head(y) { continue }
            self.tick(0)?;
            match (self.get(x), self.get(y)) {
                (App(f, a), App(g, b)) | (Pi(f, a), Pi(g, b)) | (Lam(f, a), Lam(g, b)) => todo.extend([(f, g), (a, b)]),
                (Global(f, _), Global(g, _)) | (Rec(f, _), Rec(g, _)) if f == g => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether the head of `t` is a name for types, as in `Text` or `Buffer(u8, n)`.
    fn is_named_type(&mut self, module: &Module, t: E) -> Result<bool> {
        let Global(id, ls) = self.head_of(t) else { return Ok(false) };
        let ty = module.db.borrow().decl_type(id).map_err(|_| "missing definition")?;
        let mut ty = self.import(module, ty, ls, 0)?;
        while let Pi(_, b) = self.get(ty) { ty = b; }
        Ok(matches!(self.get(ty), Sort(_)))
    }

    // An alias is as large as what it stands for, wherever it occurs. Only a type has one. A value can
    // open to a whole program, and `1000000 * n + 1` to one `Succ` after another.
    fn unfolded_weight(&mut self, module: &Module, t: E) -> Result<Size> {
        self.size_by(t, |a, e| {
            let e = if a.is_named_type(module, e)? { a.whnf(module, e, 0)? } else { e };
            if let Pi(x, y) | Lam(x, y) | Sigma(x, y) = a.get(e) { return Ok((1, vec![x, y])) }
            let (_, args) = a.head_args(e);
            Ok((1 + args.len(), args))
        })
    }

    fn is_about_a_hole(&self, class: E) -> bool { self.head_args(class).1.first().is_some_and(|&of| self.open_head(of)) }

    /// Whether every non-instance argument of `class` is completely solved.
    fn is_settled(&mut self, module: &Module, class: E) -> Result<bool> {
        let class = self.zonk(class)?;
        let (Global(id, _), args) = self.head_args(class) else { return Ok(self.unsolved(class)? == 0) };
        let modes = module.modes.get(&id);
        for (i, &x) in args.iter().enumerate() {
            if modes.and_then(|ps| ps.get(i)).is_some_and(|p| p.mode == Mode::Inst) { continue }
            if self.unsolved(x)? != 0 { return Ok(false) }
        }
        Ok(true)
    }

    /// Whether any non-instance argument of `class` still has an open head.
    fn has_open_arg(&mut self, module: &Module, class: E) -> Result<bool> {
        let class = self.zonk(class)?;
        let class = self.whnf(module, class, 0)?;
        let (Global(id, _), args) = self.head_args(class) else { return Ok(false) };
        let modes = module.modes.get(&id);
        for (i, &x) in args.iter().enumerate() {
            if modes.and_then(|ps| ps.get(i)).is_some_and(|p| p.mode == Mode::Inst) { continue }
            if self.open_head(x) { return Ok(true) }
        }
        Ok(false)
    }

    /// Take the first completely settled goal, then the first goal about a type
    /// that is known, or else the first one. In `F: Write, D: Files<F>` the
    /// instance for `D` can tell what `F` is, and without that any instance of
    /// `Write` would do.
    fn next_known<T>(&mut self, module: &Module, goals: &mut std::collections::VecDeque<T>, ty: impl Fn(&T) -> E) -> Result<Option<T>> {
        for i in 0..goals.len() {
            if self.is_settled(module, ty(&goals[i]))? { return Ok(goals.remove(i)) }
        }
        for i in 0..goals.len() {
            if self.is_known(ty(&goals[i]))? { return Ok(goals.remove(i)) }
        }
        Ok(goals.pop_front())
    }
    fn is_known(&mut self, class: E) -> Result<bool> {
        let (_, args) = self.head_args(class);
        Ok(match args.first() {
            Some(&of) if self.unsolved(of)? != 0 => { let of = self.zonk(of)?; !matches!(self.head_of(of), Meta(_)) }
            _ => true,
        })
    }
    fn any_known<T>(&mut self, goals: &std::collections::VecDeque<T>, ty: impl Fn(&T) -> E) -> Result<bool> {
        for goal in goals { if self.is_known(ty(goal))? { return Ok(true) } }
        Ok(false)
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
    pub(super) fn algebra_instance(&mut self, ty: E) -> Result<E> { self.instance_from(ty).map(|found| found.0) }

    /// The same, with the instances that it is made of.
    pub(super) fn instance_from(&mut self, ty: E) -> Result<(E, Vec<u32>)> {
        let mut alike = vec![];
        loop {
            let mark = self.a.mark();
            let mut search = Search::new(self.ctx, &self.locals);
            search.alike = &alike;
            let found = search.run(self.module, self.a, ty);
            let (used, conflict) = (search.used.into_inner(), search.conflict.into_inner());
            let Some(Conflict { class, ids, terms, under }) = conflict else { return found.map(|x| (x, used)) };
            // The search can have dropped the part where they met. Then the message shows what was looked for.
            let (class, under) = if self.a.holds(class) && under.iter().all(|&x| self.a.holds(x)) { (class, under) } else { (ty, vec![]) };
            let outer = self.ctx.len();
            self.ctx.extend(under.into_iter().map(|ty| (None, ty)));
            let same = match terms { Some([x, y]) => self.differ_in_proofs(class, x, y, 0), None => Ok(false) };
            let shown = if matches!(same, Ok(false)) { self.format_local(class, self.ctx.len()) } else { String::new() };
            self.ctx.truncate(outer);
            if same? {
                self.a.rollback(mark);
                alike.push(ids);
                continue
            }
            let [first, second] = ids.map(|id| self.instance_name(id));
            let mut e = two_meanings(match terms {
                Some(_) => format!("two instances of `{shown}` fit here, {first} and {second}, and they aren't equal by computing. To choose one, declare an instance in this file"),
                None => format!("two instances fit here, {first} and {second}, because nothing says yet which type is meant in `{shown}`. Write the type"),
            });
            if terms.is_none() && self.waiting { e.resource = false; }
            return Err(e)
        }
    }

    /// An instance and the module that it is from.
    pub(super) fn instance_name(&self, id: u32) -> String {
        let name = self.module.global_name(id);
        let name = if name.starts_with(['$', '#']) { "one".into() } else { format!("`{name}`") };
        match self.module.origin(id) {
            Some(home) if !self.module.names.own(id) => format!("{name} from `{home}`"),
            _ => format!("{name} from this file"),
        }
    }

    /// Whether two instances of a class do the same, and only prove their laws
    /// in different ways.
    fn differ_in_proofs(&mut self, class: E, x: E, y: E, d: usize) -> Result<bool> {
        self.a.tick(d)?;
        if self.a.equal_within(self.module, x, y) || self.only_proves(class, &mut vec![], d)? { return Ok(true) }
        let class = self.a.whnf(self.module, class, d)?;
        if let Pi(dom, cod) = self.a.get(class) {
            self.ctx.push((None, dom));
            let v = self.a.put(Var(0))?;
            let sx = self.a.shift(x, 1)?;
            let sy = self.a.shift(y, 1)?;
            let x1 = self.a.put(App(sx, v))?;
            let y1 = self.a.put(App(sy, v))?;
            let ok = self.differ_in_proofs(cod, x1, y1, d + 1);
            self.ctx.pop();
            return ok;
        }
        // Try structural spine congruence before unfolding so identical heads
        // (e.g. `List::eq_bit_by(d1, a, b)` vs `List::eq_bit_by(d2, a, b)`)
        // whose arguments differ only in proof fields match directly.
        if self.same_head_differ_in_proofs(x, y, d)? { return Ok(true) }
        let x = self.a.whnf(self.module, x, d)?;
        let y = self.a.whnf(self.module, y, d)?;
        if self.a.equal_within(self.module, x, y) { return Ok(true) }
        self.same_head_differ_in_proofs(x, y, d)
    }

    fn same_head_differ_in_proofs(&mut self, x: E, y: E, d: usize) -> Result<bool> {
        let (f, xs) = self.a.head_args(x);
        let (g, ys) = self.a.head_args(y);
        let (id, ls, jd, rs) = match (f, g) {
            (Global(id, ls), Global(jd, rs)) | (Rec(id, ls), Rec(jd, rs)) => (id, ls, jd, rs),
            _ => return Ok(false),
        };
        if id != jd || xs.len() != ys.len() { return Ok(false) }
        if ls != rs {
            let hf = self.a.put(f)?;
            let hg = self.a.put(g)?;
            if !self.a.equal_within(self.module, hf, hg) { return Ok(false) }
        }
        let Ok(raw_ty) = self.module.db.borrow().decl_type(id) else { return Ok(false) };
        let mut rest = self.a.import(self.module, raw_ty, ls, 0)?;
        for (&ax, &ay) in xs.iter().zip(&ys) {
            let ty = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, next) = self.a.get(ty) else { return Ok(false) };
            if !self.differ_in_proofs(dom, ax, ay, d + 1)? { return Ok(false) }
            rest = self.a.sub(next, ax)?;
        }
        Ok(true)
    }

    /// Whether a type has nothing but laws, so that its values do nothing. An
    /// `∨` says which side holds, so that isn't one.
    fn only_proves(&mut self, ty: E, seen: &mut Vec<u32>, d: usize) -> Result<bool> {
        self.a.tick(d)?;
        let orders = self.orders();
        let prop_projs = &self.module.prop_projections;
        let ty = self.a.expose(self.module, ty, &|id| orders.contains(&id) || prop_projs.contains(&id), d)?;
        let (head, args) = self.a.head_args(ty);
        Ok(match head {
            Id(..) | SEq(..) | Empty(_) | SEmpty(_) | Unit(_) | Squash(_) => true,
            Pi(_, rest) => self.only_proves(rest, seen, d + 1)?,
            Global(id, _) if orders.contains(&id) || prop_projs.contains(&id) => true,
            Global(id, ls) => {
                let Some(f) = self.module.families.get(&id) else { return Ok(false) };
                let ctors: Vec<_> = f.constructors().collect();
                let [ctor] = ctors[..] else { return Ok(false) };
                if f.co || seen.contains(&id) { return Ok(false) }
                let mut rest = self.a.fields(self.module, ctor, ls, &args[..args.len().min(f.params.len())])?;
                seen.push(id);
                while let Pi(field, next) = self.a.get(rest) {
                    if !self.only_proves(field, seen, d + 1)? { return Ok(false) }
                    rest = next;
                }
                seen.pop();
                true
            }
            _ => false,
        })
    }

    /// The next of the `ways` to decide something. There may be no more.
    pub(super) fn next_way(&mut self, goal: E, ways: &RefCell<Ways>) -> Result<E> {
        ways.borrow_mut().begin();
        let mut search = Search::new(self.ctx, &self.locals);
        search.ways = Some(ways);
        search.run(self.module, self.a, goal)
    }

    pub fn defer(&mut self, ty: E) -> Result<E> {
        if self.locals.is_empty()
            && self.a.is_closed(ty)
            && self.a.is_ground(ty)
            && !self.module.lacks_import()
            && let Some(ck) = self.a.closed_kernel_expr(ty)?
            && let Some(Some((val_k, _))) = self.a.questions.instances.get(&ck).cloned()
        {
            return self.a.proof(self.module, &val_k, &mut HashMap::default(), 0);
        }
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
        let before = self.pending.len();
        let hole = self.defer(ty)?;
        if self.pending.len() > before {
            let number = args.iter().map(|a| a.kind.value).find(|&i| matches!(self.ast[i].kind, X::Nat(_)));
            self.pending.last_mut().unwrap().call = Some((h, number));
        }
        Ok(hole)
    }
    /// Nothing gives what `goal` asks for, or it was too deep to tell.
    fn no_instance(&mut self, goal: &mut Goal, deep: bool) -> Box<Error> {
        let ty = self.a.zonk(goal.ty).unwrap_or(goal.ty);
        let counts = self.a.head_args(ty).1.first() == Some(&E::NAT);
        let shown = self.in_scope(goal, |el| el.format_local(ty, el.ctx.len()));
        let mut text = if deep { format!("no instance of `{shown}` was found: {DEEP}") } else { format!("there is no instance of `{shown}`") };
        if counts && let Some((_, Some(number))) = goal.call && let X::Nat(n) = self.ast[number].kind {
            let n = self.ast[n];
            text.push_str(&format!(". Nothing says which type `{n}` has here, so it is a `Nat`. Write the type, as in `({n}: T)`"));
        }
        if let (Global(id, _), args) = self.a.head_args(ty) && let [of, relation] = args[..] && self.module.is_for_all(id, 2) {
            let advice = self.in_scope(goal, |el| {
                let advice = el.bound_for(of, relation);
                advice.or_else(|| Some(format!("Nothing decides `{}` on `{}`", el.format_sign(relation)?, el.format_local(of, el.ctx.len()))))
            });
            if let Some(advice) = advice { text.push_str(&format!(". {advice}")); }
        }
        if !deep && let Ok(key) = self.a.key(self.module, ty)
            && let Some(home) = self.module.instances.whnf_candidates(key).find_map(|x| self.module.keeper(x.0))
        {
            text.push_str(&format!(". There is one in `{home}`, but it is private to that module"));
        }
        let error = tactics::err(text);
        if let Some((h, _)) = goal.call { error.at(self.ast[h].span) } else { error }
    }
    /// Do something in the scope of a goal.
    fn in_scope<T>(&mut self, goal: &mut Goal, run: impl FnOnce(&mut Self) -> T) -> T {
        let mut swap = |el: &mut Self| {
            std::mem::swap(el.ctx, &mut goal.ctx);
            std::mem::swap(&mut el.locals, &mut goal.locals);
        };
        swap(self);
        let result = run(self);
        swap(self);
        result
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
        let _phase = trace::phase_of("elab", "instances");
        let mut found = false;
        loop {
            let (mut ready, mut waiting) = (vec![], vec![]);
            for goal in std::mem::take(&mut self.pending) {
                if self.a.unsolved(goal.ty)? == 0 || self.finds_rest(&goal)? { ready.push(goal) } else { waiting.push(goal) }
            }
            if ready.is_empty() {
                self.pending = waiting;
                return Ok(found);
            }
            found = true;
            self.pending = ready;
            let inferred = std::mem::take(&mut self.inferred);
            let result = self.resolve();
            (self.pending, self.inferred) = (waiting, inferred);
            result?;
            // What was found can tell what the others are about.
            if self.pending.is_empty() { return Ok(true); }
        }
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

    /// Find the instances in what a theorem says, before its proof is read. In
    /// `size(disk) = 1`, only an instance may tell which files `disk` has. One
    /// whose type isn't known stays open.
    pub(super) fn settle_statement(&mut self) -> Result<()> {
        loop {
            let (mut known, mut vague) = (vec![], vec![]);
            for goal in std::mem::take(&mut self.pending) {
                if self.a.is_vague(self.module, goal.ty)? { vague.push(goal) } else { known.push(goal) }
            }
            let done = known.is_empty();
            self.pending = known;
            let inferred = std::mem::take(&mut self.inferred);
            let result = self.resolve();
            (self.pending, self.inferred) = (vague, inferred);
            result?;
            // What was found can tell what the others are about.
            if done || self.pending.is_empty() { return Ok(()) }
        }
    }

    /// Unify the universes of inferred type arguments that are already known.
    pub(super) fn settle_inferred(&mut self) -> Result<()> {
        let mut later = vec![];
        for goal in std::mem::take(&mut self.inferred) {
            let term = self.a.zonk(goal.term)?;
            if self.a.open_head(term) { later.push(goal); continue }
            let mut ctx = std::rc::Rc::unwrap_or_clone(goal.ctx);
            std::mem::swap(self.ctx, &mut ctx);
            let level = self.carrier_level(term, 0);
            std::mem::swap(self.ctx, &mut ctx);
            match level {
                Ok(level) => self.a.levels.unify(goal.level, level)?,
                Err(e) if !e.is_resource_error() && self.a.unsolved(term)? != 0 => {
                    later.push(InferredType { term: goal.term, level: goal.level, ctx: std::rc::Rc::new(ctx) });
                }
                Err(e) => return Err(e),
            }
        }
        self.inferred = later;
        Ok(())
    }

    /// The instances that aren't found yet.
    pub(super) fn waiting_instances(&self) -> HashSet<E> { self.pending.iter().map(|goal| goal.hole).collect() }

    /// Take out the instances that a tactic for `goal` has nothing to do with. In
    /// `xs[0] + ys[0]`, a proof that `0` is in range runs before anything says
    /// which `+` this is, and mustn't choose one.
    pub(super) fn set_aside(&mut self, goal: E) -> Result<(Vec<Goal>, Vec<InferredType>)> {
        let (mut known, mut vague) = (vec![], vec![]);
        for goal in std::mem::take(&mut self.pending) {
            if self.a.is_vague(self.module, goal.ty)?
                || (self.a.has_open_arg(self.module, goal.ty)? && !self.finds_rest(&goal)?)
            { vague.push(goal) } else { known.push(goal) }
        }
        self.pending = known;
        if vague.is_empty() { return Ok(Default::default()) }
        let inferred = std::mem::take(&mut self.inferred);
        self.resolve()?;
        let mut open = self.a.unsolved(goal)?;
        for i in 0..self.ctx.len() { open += self.a.unsolved(self.ctx[i].1)?; }
        for i in 0..self.lets.len() { open += self.a.unsolved(self.lets[i].3)?; }
        if open == 0 { return Ok((vague, inferred)) }
        (self.pending, self.inferred) = (vague, inferred);
        Ok(Default::default())
    }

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
    /// A theorem says `?x ≈ ?y` of any structure, and it is used for `a = b` or `a ≈ b`.
    /// If nothing else says which structure is meant, it is one on the type of `a`, and
    /// `?x` is `a`. Tells whether there was such a use.
    fn guess_structure(&mut self) -> Result<bool> {
        for (scope, [x, y]) in self.a.still_open() {
            let outer = std::mem::replace(self.ctx, scope.iter().map(|&ty| (None, ty)).collect());
            let found = self.structure_from(x, y).and_then(|found| if found { Ok(true) } else { self.structure_from(y, x) });
            *self.ctx = outer;
            if found? { return Ok(true) }
        }
        Ok(false)
    }
    fn structure_from(&mut self, open: E, known: E) -> Result<bool> {
        let (open, known) = (self.a.zonk(open)?, self.a.zonk(known)?);
        let (&[.., x, y], Some((relation, a, b))) = (&self.a.head_args(open).1[..], self.sides(known)?) else { return Ok(false) };
        let Ok(of) = self.neutral_type(x, 0) else { return Ok(false) };
        let of = self.a.zonk(of)?;
        if !self.a.open_head(of) { return Ok(false) }
        let ty = if let Lam(ty, _) = self.a.get(relation) { ty } else {
            let ty = self.neutral_type(relation, 0)?;
            let Pi(ty, _) = self.a.whnf(self.module, ty, 0).map(|ty| self.a.get(ty))? else { return Ok(false) };
            ty
        };
        let ty = self.a.zonk(ty)?;
        if self.a.open_head(ty) { return Ok(false) }
        self.equate(of, ty)?;
        for (x, a) in [(x, a), (y, b)] { let _ = self.tried(|el| el.equate(x, a))?; }
        Ok(true)
    }

    fn fill_found(&mut self, found: &mut Vec<(E, E)>) -> Result<()> {
        if found.is_empty() { return Ok(()) }
        let holes = std::mem::take(found);
        if let Err(e) = self.a.fill(self.module, &holes) {
            let about = self.a.failed.take().filter(|_| e.message == "type mismatch" && self.module.tells_all());
            return Err(match about { Some(about) => self.mismatch_at(e, &about), None => e })
        }
        Ok(())
    }

    pub fn resolve(&mut self) -> Result<()> {
        let _phase = trace::phase_of("elab", "instances");
        let (mut found, mut goals) = (vec![], std::collections::VecDeque::from(std::mem::take(&mut self.pending)));
        let mut reads = vec![];
        let mut all_settled = false;
        while !goals.is_empty() {
            // What waited for the others can tell which class this is.
            if !all_settled && !found.is_empty() {
                let mut any_open = false;
                for g in &goals { if self.a.unsolved(g.ty)? != 0 { any_open = true; break } }
                if any_open { self.fill_found(&mut found)?; } else { all_settled = true; }
            }
            // Before any instance is taken for a type that nothing tells.
            if !all_settled && !self.a.waiting.is_empty() && goals.iter().any(|g| self.a.is_about_a_hole(g.ty)) {
                self.a.types_from_equations(self.module)?;
            }
            let mut goal = if all_settled || self.a.is_ground(goals[0].ty) {
                goals.pop_front().unwrap()
            } else {
                if !self.a.any_known(&goals, |g| g.ty)? && self.guess_structure()? { continue }
                let Some(goal) = self.a.next_known(self.module, &mut goals, |g| g.ty)? else { break };
                goal
            };
            let ty = goal.ty;
            if let Some(list) = self.in_scope(&mut goal, |el| el.open_list(ty))? { reads.push((list, goal)); continue }
            match self.in_scope(&mut goal, |el| el.algebra_instance(ty)) {
                Ok(value) => found.push((goal.hole, value)),
                Err(e) if e.message == NONE || e.message == DEEP => return Err(self.no_instance(&mut goal, e.message == DEEP)),
                Err(e) => return Err(match goal.call { Some((h, _)) => e.at(self.ast[h].span), None => e }),
            }
        }
        self.fill_found(&mut found)?;
        while let Some(&((list, element), _)) = reads.first() {
            let (mut same, rest): (Vec<_>, _) = reads.into_iter().partition(|x| x.0.0 == list);
            reads = rest;
            let terms: Vec<_> = same.iter().map(|x| (x.1.hole, x.1.ty)).collect();
            self.in_scope(&mut same[0].1, |el| el.collect_unknowns(list, element, &terms))?;
        }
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
pub(super) const NONE: &str = "no instance";
/// How many instances may need one another in a row.
const DEPTH: usize = 24;
pub(super) const DEEP: &str = "the search stops after 24 instances that need one another";
pub(super) const TWO: &str = "this has two meanings";

/// Something has two meanings that differ. Nothing else is tried after this:
/// a line would then mean something new because of an import, without a word.
pub(super) fn two_meanings(message: String) -> Box<Error> { Box::new(Error { message, resource: true, ..TWO.into() }) }

struct Search<'a> {
    ctx: &'a [(Option<SymId>, E)],
    locals: &'a [usize],
    /// Whether it stopped somewhere because of `DEPTH`.
    deep: Cell<bool>,
    /// If it isn't enough to find one instance.
    ways: Option<&'a RefCell<Ways>>,
    /// The instances in what it has found so far.
    used: RefCell<Vec<u32>>,
    /// Whether it only looks for what else would fit.
    asking: Cell<bool>,
    /// Instances that differ in their proofs alone.
    alike: &'a [[u32; 2]],
    conflict: RefCell<Option<Conflict>>,
    /// Whether the candidate that is tried next is from [Module::about_relations].
    relation: Cell<bool>,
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
/// Two instances that fit and differ. Without the terms, they would say
/// different things about a type that isn't known. `under` has the types of the
/// variables that the search itself went under.
struct Conflict { class: E, ids: [u32; 2], terms: Option<[E; 2]>, under: Vec<E> }

/// An instance `x` as it `says` what a goal asks for, and what it still `needs`. If the goal could
/// only be compared without its own instances, that is `late`.
struct Concluded { x: E, says: E, needs: std::collections::VecDeque<(E, E)>, late: Option<E> }

/// The searches that a search is part of.
type Path = Vec<Within>;
/// A goal with its class and its size, and what the candidate that is tried for it says.
/// That can be larger than the goal, if the goal has a name for something long. The goal
/// is `under` so many variables.
struct Within { class: Head, size: Cell<Option<Size>>, goal: E, said: Option<E>, under: usize }

impl<'a> Search<'a> {
    fn new(ctx: &'a [(Option<SymId>, E)], locals: &'a [usize]) -> Self {
        Self { ctx, locals, deep: Cell::new(false), ways: None, used: RefCell::default(), asking: Cell::new(false), alike: &[], conflict: RefCell::default(), relation: Cell::new(false) }
    }

    fn run(&self, module: &Module, a: &mut Arena, ty: E) -> Result<E> {
        let found = self.search(module, a, ty, &mut vec![], &mut HashSet::default(), &mut false);
        if self.deep.get() && found.as_ref().is_err_and(|e| e.message == NONE) { return Err(DEEP.into()) }
        found
    }

    /// What decides whether instance `id` fits: the type, and the instances in
    /// scope. Only for a type without variables and holes, since for others it
    /// also matters what those are.
    fn question(&self, a: &mut Arena, ty: E, id: u32) -> Result<Option<Vec<u64>>> {
        if !a.is_closed(ty) || a.unsolved(ty)? != 0 { return Ok(None) }
        let Some(mut question) = a.pattern_key(ty) else { return Ok(None) };
        question.push(id as u64);
        question.push(self.relation.get() as u64);
        for &i in self.locals {
            let ty = a.zonk(self.ctx[i].1)?;
            let Some(key) = a.pattern_key(ty) else { return Ok(None) };
            question.push(key.len() as u64);
            question.extend(key);
        }
        Ok(Some(question))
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

    fn start(&self) -> Option<usize> { self.ways.and_then(|ways| ways.borrow().start()) }

    fn order_for_ways<'m>(&self, module: &'m Module, a: &Arena, ty: E, mut found: Vec<&'m Entry>) -> Vec<&'m Entry> {
        if self.ways.is_none() { return found }
        let (mut homes, mut seen, mut todo) = (HashSet::default(), HashSet::default(), vec![ty]);
        while let Some(x) = todo.pop() {
            // A claim about a value has its whole computation in it, and each step can be there twice.
            if !seen.insert(x) { continue }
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

    /// The candidates for a goal, the best one first. With `ways`, those of the
    /// library come first, and before those the ones of `std::core` and of the
    /// modules that declare what the goal is about. So an import can't get ahead
    /// of an instance that was always there.
    fn candidates<'m>(&self, module: &'m Module, a: &Arena, ty: E, key: Key) -> Vec<&'m Entry> {
        self.order_for_ways(module, a, ty, module.candidates(key))
    }

    fn whnf_candidates<'m>(&self, module: &'m Module, a: &Arena, ty: E, key: Key) -> Vec<&'m Entry> {
        self.order_for_ways(module, a, ty, module.whnf_candidates(key))
    }

    fn search(
        &self,
        module: &Module,
        a: &mut Arena,
        ty: E,
        path: &mut Path,
        failed: &mut HashSet<Vec<u64>>,
        hit_cycle: &mut bool,
    ) -> Result<E> {
        a.tick(path.len())?;
        let ty = a.zonk(ty)?;
        let shown = a.whnf(module, ty, 0)?;
        if matches!(a.get(shown), Pi(..)) {
            let can_cache = self.locals.is_empty()
                && self.ways.is_none()
                && self.alike.is_empty()
                && !self.asking.get()
                && !module.lacks_import()
                && a.is_closed(ty)
                && a.is_ground(ty);
            let cache_key = if can_cache { a.closed_kernel_expr(ty)? } else { None };
            if let Some(ref ck) = cache_key && let Some(cached) = a.questions.instances.get(ck).cloned() {
                return match cached {
                    Some((val_k, used_ids)) => {
                        let val = a.proof(module, &val_k, &mut HashMap::default(), 0)?;
                        self.used.borrow_mut().extend(used_ids);
                        Ok(val)
                    }
                    None => Err(NONE.into()),
                };
            }
            let used_start = self.used.borrow().len();
            let was_deep = self.deep.get();
            let mut local_cycle = false;
            let res = self.below(module, a, (ty, shown), path, &mut local_cycle);
            *hit_cycle |= local_cycle;
            match &res {
                Ok(val) if !module.lacks_import() && self.conflict.borrow().is_none() => {
                    if let Some(ck) = cache_key && let Some(val_k) = a.closed_kernel_expr(*val)? {
                        let used_ids = self.used.borrow()[used_start..].to_vec();
                        a.questions.instances.insert(ck, Some((val_k, used_ids)));
                    }
                }
                Err(e) if e.message == NONE && !local_cycle && self.deep.get() == was_deep && !module.lacks_import() => {
                    if let Some(ck) = cache_key {
                        a.questions.instances.insert(ck, None);
                    }
                }
                _ => {}
            }
            return res;
        }
        let key = a.key(module, shown)?;
        let claim = match self.ways {
            Some(ways) if matches!(key[0], Head::Global(id) if Some(id) == ways.borrow().class) && a.unsolved(ty)? == 0 => a.pattern_key(ty),
            _ => None,
        };
        let (Some(ways), Some(claim)) = (self.ways, claim) else { return self.search_with(module, a, (ty, shown, key), path, failed, hit_cycle) };
        let first = match ways.borrow().known.get(&claim).cloned() {
            Some(Way::None) => return Err(NONE.into()),
            Some(Way::From(first) | Way::Good(first)) => first,
            None => vec![],
        };
        ways.borrow_mut().open.push(Choices { first, taken: vec![] });
        let mut cycle = false;
        let found = self.search_with(module, a, (ty, shown, key), path, failed, &mut cycle);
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

    /// Whether a goal is smaller than the first one of these, if names count as what they stand
    /// for. A name was unfolded to what an instance says, and so a part of that can be much
    /// larger than the name.
    ///
    /// An instance about `mark(P)`, where that is `P`, fits any `P` too. It says more than the
    /// goal and leads back to it, so a goal that was there before is never smaller.
    fn is_part_of(&self, a: &mut Arena, goal: E, path: &[Within]) -> Result<bool> {
        for w in path {
            let before = a.shift(w.goal, (self.ctx.len() - w.under) as u32)?;
            if a.looks_like(before, goal)? { return Ok(false) }
        }
        let mut room = a.whole_weight(path[0].goal)?;
        for w in path {
            let Some(said) = w.said else { continue };
            room = room.saturating_add(a.whole_weight(said)?.saturating_sub(a.whole_weight(w.goal)?));
        }
        Ok(a.whole_weight(goal)? < room)
    }

    /// An instance for each `x` and `y`, for a goal such as `∀ x, y: A, Decide<x < y>`,
    /// which `Decidable<A>(<)` stands for. `shown` is the goal with the `∀` in front.
    fn below(&self, module: &Module, a: &mut Arena, (ty, shown): (E, E), path: &mut Path, hit_cycle: &mut bool) -> Result<E> {
        if let Some(x) = self.given(module, a, ty)? { return Ok(x) }
        let mut ctx = self.ctx.to_vec();
        let mut rest = shown;
        while let Pi(dom, body) = a.get(rest) {
            ctx.push((None, dom));
            rest = a.whnf(module, body, 0)?;
        }
        let under: Vec<_> = ctx[self.ctx.len()..].iter().map(|x| x.1).collect();
        let inner = Search { ctx: &ctx, deep: Cell::new(false), used: RefCell::default(), asking: self.asking.clone(), conflict: RefCell::default(), relation: self.relation.clone(), ..*self };
        let found = inner.search(module, a, rest, path, &mut HashSet::default(), hit_cycle);
        self.deep.set(self.deep.get() | inner.deep.get());
        self.used.borrow_mut().extend(inner.used.into_inner());
        if let Some(mut conflict) = inner.conflict.into_inner() {
            conflict.under.splice(0..0, under.iter().copied());
            self.conflict.replace(Some(conflict));
        }
        let mut found = a.zonk(found?)?;
        for dom in under.into_iter().rev() {
            // `λ x => f(x)` is `f`.
            found = if let App(f, x) = a.get(found) && a.get(x) == Var(0) && !a.depends_on(f, 0, 0)? { a.sub(f, E::NAT)? }
                else { a.put(Lam(dom, found))? };
        }
        Ok(found)
    }

    /// The nearest instance in scope with this type.
    fn given(&self, module: &Module, a: &mut Arena, ty: E) -> Result<Option<E>> {
        for &i in self.locals.iter().rev() {
            let lift = (self.ctx.len() - i) as u32;
            let t = a.shift(self.ctx[i].1, lift)?;
            match a.attempt(module, t, ty, false) {
                Ok(()) => return a.put(Var(lift - 1)).map(Some),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => (),
            }
        }
        Ok(None)
    }

    /// An instance in scope that is for all `x` and `y`, at those in the goal.
    fn given_for_all(&self, module: &Module, a: &mut Arena, ty: E) -> Result<Option<E>> {
        for &i in self.locals.iter().rev() {
            if let Global(id, _) = a.head_of(self.ctx[i].1) && module.families.contains_key(&id) { continue }
            let lift = (self.ctx.len() - i) as u32;
            let mark = a.mark();
            let mut x = a.put(Var(lift - 1))?;
            let mut t = a.shift(self.ctx[i].1, lift)?;
            loop {
                t = a.whnf(module, t, 0)?;
                let Pi(dom, rest) = a.get(t) else { break };
                let arg = a.fresh(self.ctx, dom)?;
                x = a.put(App(x, arg))?;
                t = a.sub(rest, arg)?;
            }
            match a.attempt(module, t, ty, false) {
                Ok(()) if a.solved_since(&mark) => return a.zonk(x).map(Some),
                Err(e) if e.is_resource_error() => return Err(e),
                _ => a.rollback(mark),
            }
        }
        Ok(None)
    }

    fn search_with(
        &self,
        module: &Module,
        a: &mut Arena,
        (ty, shown, key): (E, E, Key),
        path: &mut Path,
        failed: &mut HashSet<Vec<u64>>,
        hit_cycle: &mut bool,
    ) -> Result<E> {
        module.request_instances(&key);
        module.reads.borrow_mut().record_class(module.head_name(key[0]));
        // Check local dictionary hypotheses before consulting negative memoization.
        if let Some(x) = self.given(module, a, ty)? { return Ok(x) }
        if let Some(x) = self.given_for_all(module, a, ty)? { return Ok(x) }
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
        let can_cache = self.locals.is_empty()
            && self.ways.is_none()
            && self.alike.is_empty()
            && !self.asking.get()
            && !module.lacks_import()
            && a.is_closed(ty)
            && a.is_ground(ty);
        let cache_key = if can_cache { a.closed_kernel_expr(ty)? } else { None };
        if let Some(ref ck) = cache_key && let Some(cached) = a.questions.instances.get(ck).cloned() {
            return match cached {
                Some((val_k, used_ids)) => {
                    let val = a.proof(module, &val_k, &mut HashMap::default(), 0)?;
                    self.used.borrow_mut().extend(used_ids);
                    Ok(val)
                }
                None => {
                    module.missing.no_instance(&key);
                    Err(NONE.into())
                }
            };
        }
        // Every instance fits a need such as `Compare<?>`, also `Compare<List<?>>`,
        // which has the same need again, without end.
        let same_class_in_path = path.iter().any(|w| w.class == key[0]);
        if same_class_in_path && a.is_vague(module, ty)? {
            *hit_cycle = true;
            return Err("the type of an instance isn't known".into())
        }
        let memo_key = if path.is_empty() { None } else { a.pattern_key(ty) };
        if let Some(ref mk) = memo_key && failed.contains(mk) {
            return Err(NONE.into());
        }
        let mut my_weight: Option<Size> = None;
        let mut decreases = path.len() < DEPTH;
        if !decreases { self.deep.set(true); }
        if decreases && same_class_in_path {
            let weight = a.weight(ty)?;
            my_weight = Some(weight);
            for i in 0..path.len() {
                if !decreases { break }
                let &Within { class, goal, .. } = &path[i];
                if class != key[0] { continue }
                let size = match path[i].size.get() {
                    Some(s) => s,
                    None => {
                        let s = a.weight(goal)?;
                        path[i].size.set(Some(s));
                        s
                    }
                };
                decreases = weight < size
                    || a.unfolded_weight(module, ty)? < a.unfolded_weight(module, goal)?
                    || self.is_part_of(a, ty, &path[i..])?;
            }
        }
        if !decreases {
            *hit_cycle = true;
            return Err("non-decreasing instance search".into());
        }
        let start = self.start();
        let used_start = self.used.borrow().len();
        let was_deep = self.deep.get();
        path.push(Within { class: key[0], size: Cell::new(my_weight), goal: ty, said: None, under: self.ctx.len() });
        let (mut found, direct_len) = if self.ways.is_none()
            && let Head::Global(class) = key[0]
            && module.instances.has_surface_class(module, class)
        {
            let mut excluded: Vec<(usize, u32)> = vec![];
            let mut tried_ids: HashSet<u32> = HashSet::default();
            let mut result: Result<(Option<E>, bool)> = Ok((None, false));
            for _ in 0..8 {
                let (skey, stopped) = a.surface_query_key(module, shown, &excluded)?;
                if stopped.is_empty() { break }
                let mut cands = self.candidates(module, a, ty, skey);
                if !tried_ids.is_empty() { cands.retain(|e| !tried_ids.contains(&e.0)); }
                if !cands.is_empty() {
                    for e in &cands { tried_ids.insert(e.0); }
                    match self.first(module, a, ty, &cands, None, path, failed) {
                        Ok((Some(x), cycle)) => {
                            let prev = result.as_ref().is_ok_and(|(_, c)| *c);
                            result = Ok((Some(x), prev | cycle));
                            break
                        }
                        Ok((None, cycle)) => {
                            if let Ok((_, prev)) = &mut result { *prev |= cycle; }
                        }
                        Err(e) => { result = Err(e); break }
                    }
                }
                if let &[(pos, head)] = stopped.as_slice() {
                    excluded.push((pos, head));
                } else {
                    break
                }
            }
            if let Ok((None, prev_cycle)) = result {
                let mut direct = self.whnf_candidates(module, a, ty, key.clone());
                let total = direct.len();
                if !tried_ids.is_empty() { direct.retain(|e| !tried_ids.contains(&e.0)); }
                let fallback = self.first(module, a, ty, &direct, None, path, failed)
                    .map(|(x, cycle)| (x, prev_cycle | cycle));
                (fallback, total)
            } else {
                (result, tried_ids.len())
            }
        } else {
            let direct = self.whnf_candidates(module, a, ty, key.clone());
            let total = direct.len();
            (self.first(module, a, ty, &direct, None, path, failed), total)
        };
        if let Ok((None, cycle)) = found && a.unsolved(ty)? == 0 && let others = module.about_relations(&key) && !others.is_empty() {
            found = self.first(module, a, ty, &others, Some(direct_len), path, failed).map(|(x, again)| (x, cycle | again));
        }
        path.pop();
        // With one in this file, two others would be no trouble.
        if found.as_ref().is_err_and(|e| e.message == TWO) { module.missing.no_instance(&key); }
        let (found, local_cycle) = found?;
        if let Some(x) = found {
            if let Some(ck) = cache_key && !module.lacks_import() && self.conflict.borrow().is_none()
                && let Some(val_k) = a.closed_kernel_expr(x)?
            {
                let used_ids = self.used.borrow()[used_start..].to_vec();
                a.questions.instances.insert(ck, Some((val_k, used_ids)));
            }
            return Ok(x);
        }
        if local_cycle {
            *hit_cycle = true;
        } else {
            if let Some(mk) = memo_key && start.is_none() {
                failed.insert(mk);
            }
            if let Some(ck) = cache_key && start.is_none() && self.deep.get() == was_deep && !module.lacks_import() {
                a.questions.instances.insert(ck, None);
            }
        }
        module.missing.no_instance(&key);
        Err(NONE.into())
    }

    /// The first candidate that fits, or an older one that is the same. The flag
    /// says whether one failed because it needed itself. Those about a relation come
    /// `after` so many others.
    #[allow(clippy::too_many_arguments)]
    fn first(&self, module: &Module, a: &mut Arena, ty: E, candidates: &[&Entry], after: Option<usize>, path: &mut Path, failed: &mut HashSet<Vec<u64>>)
        -> Result<(Option<E>, bool)>
    {
        let (relation, after) = (after.is_some(), after.unwrap_or(0));
        // Whoever asks for all ways to decide something takes any.
        let several = !self.asking.get() && self.ways.is_none() && candidates.len() > 1;
        // What was found says which type this is. So ask before that.
        let open = if several && a.unsolved(ty)? != 0 { Some(self.fitting(module, a, ty, candidates, relation, path)?) } else { None };
        let mut cycle = false;
        // Those before this one were tried in an earlier search.
        for (i, entry) in candidates.iter().enumerate().skip(self.start().unwrap_or(0).saturating_sub(after)) {
            a.tick(0)?;
            let (mark, used, size) = (a.mark(), self.used.borrow().len(), self.ways.map(|ways| ways.borrow().size()));
            if let Some(ways) = self.ways && let Some(c) = ways.borrow_mut().open.last_mut() { c.taken.push(after + i); }
            let mut own_cycle = false;
            self.relation.set(relation);
            match self.fit(module, a, ty, entry, path, failed, &mut own_cycle) {
                Ok(x) => {
                    if !several || module.names.own(entry.0) { return Ok((Some(x), cycle)) }
                    let oldest = match self.oldest(module, a, (ty, x), candidates, relation, i, open.as_deref(), used, path) {
                        Ok(oldest) => oldest,
                        Err(e) => {
                            // Show an unknown type as it was, and not as the first one that fits.
                            if self.conflict.borrow().as_ref().is_some_and(|c| c.terms.is_none()) { a.rollback(mark); }
                            return Err(e)
                        }
                    };
                    if oldest == i { return Ok((Some(x), cycle)) }
                    a.rollback(mark);
                    self.used.borrow_mut().truncate(used);
                    self.relation.set(relation);
                    return self.fit(module, a, ty, candidates[oldest], path, &mut HashSet::default(), &mut false).map(|x| (Some(x), cycle))
                }
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
            cycle |= own_cycle;
            a.rollback(mark);
            if let (Some(ways), Some(size)) = (self.ways, size) { ways.borrow_mut().back(size); }
            self.used.borrow_mut().truncate(used);
        }
        Ok((None, cycle))
    }

    /// Whether an instance fits, with those that it needs in turn.
    #[allow(clippy::too_many_arguments)]
    fn fit(&self, module: &Module, a: &mut Arena, ty: E, entry: &Entry, path: &mut Path, failed: &mut HashSet<Vec<u64>>, cycle: &mut bool)
        -> Result<E>
    {
        let question = self.question(a, ty, entry.0)?;
        if question.as_ref().is_some_and(|q| a.misfits.contains(q)) { return Err(NONE.into()) }
        let mut own_cycle = false;
        let relation = self.relation.take();
        let found = self.fit_once(module, a, ty, entry, relation, path, failed, &mut own_cycle);
        if !own_cycle && found.as_ref().is_err_and(|e| !e.is_resource_error()) { a.misfits.extend(question); }
        *cycle |= own_cycle;
        found
    }

    /// Take an instance for a goal by what it says, without what it needs for that.
    fn conclude(&self, module: &Module, a: &mut Arena, ty: E, (id, modes, ..): &Entry, relation: bool) -> Result<Concluded> {
        let ls = a.levels.fresh_args(module.arity(*id))?;
        let mut x = a.put(Global(*id, ls))?;
        let mut says = a.import(module, module.db.borrow().decl_type(*id).map_err(|_| "missing instance")?, ls, 0)?;
        let mut needs = std::collections::VecDeque::new();
        for mode in modes {
            let Pi(dom, cod) = a.get(says) else { return Err("instance arity".into()) };
            let arg = a.fresh(self.ctx, dom)?;
            if *mode == Mode::Inst { needs.push_back((arg, dom)) } else if matches!(a.get(dom), Pi(..)) { a.is_asked(arg); }
            x = a.put(App(x, arg))?;
            says = a.sub(cod, arg)?;
        }
        // A candidate says `Order<K>(the ≈ of K's ring)`, and which ring
        // that is can't be read off an `≈` that is given by its fields.
        // So find the ring first, and then compare.
        let late = match a.attempt(module, says, ty, false) {
            Ok(()) => None,
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) if relation && a.is_relation(module, says, ty)? => Some(says),
            Err(e) => {
                let Some(open) = self.without_needs(module, a, ty)? else { return Err(e) };
                a.attempt(module, says, open, false)?;
                Some(open)
            }
        };
        Ok(Concluded { x, says, needs, late })
    }

    #[allow(clippy::too_many_arguments)]
    fn fit_once(&self, module: &Module, a: &mut Arena, ty: E, entry: &Entry, relation: bool, path: &mut Path, failed: &mut HashSet<Vec<u64>>, cycle: &mut bool)
        -> Result<E>
    {
        let mark = a.mark();
        let Concluded { x, says, mut needs, late } = self.conclude(module, a, ty, entry, relation)?;
        self.used.borrow_mut().push(entry.0);
        if let Some(within) = path.last_mut() { within.said = Some(says); }
        while let Some((hole, dom)) = a.next_known(module, &mut needs, |g| g.1)? {
            let value = self.search(module, a, dom, path, failed, cycle)?;
            a.attempt(module, hole, value, false)?;
        }
        if let Some(open) = late { a.attempt(module, open, ty, false)?; }
        ensure(a.solved_since(&mark), "incomplete candidate")?;
        Ok(x)
    }

    /// Ask what a candidate comes to, and leave no trace of it.
    #[allow(clippy::too_many_arguments)]
    fn ask<T>(&self, module: &Module, a: &mut Arena, ty: E, entry: &Entry, path: &mut Path, read: impl FnOnce(&mut Arena, E, &[u32]) -> Result<T>)
        -> Result<Option<T>>
    {
        let (mark, used) = (a.mark(), self.used.borrow().len());
        self.asking.set(true);
        let found = self.fit(module, a, ty, entry, path, &mut HashSet::default(), &mut false);
        self.asking.set(false);
        let found = match found {
            Ok(x) => Some(read(a, x, &self.used.borrow()[used..])?),
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => None,
        };
        a.rollback(mark);
        self.used.borrow_mut().truncate(used);
        Ok(found)
    }

    /// The candidates that fit a type that isn't known, and how much each leaves
    /// open. One that comes with an earlier one in any case isn't counted.
    fn fitting(&self, module: &Module, a: &mut Arena, ty: E, candidates: &[&Entry], relation: bool, path: &mut Path) -> Result<Vec<(usize, usize)>> {
        // Whether one fits can take a long search for what it needs. What it says is quickly
        // compared, and mostly there is only one that says the right thing.
        let mut said = vec![];
        for (i, entry) in candidates.iter().enumerate() {
            let mark = a.mark();
            match self.conclude(module, a, ty, entry, relation) {
                Err(e) if e.is_resource_error() => return Err(e),
                found => if found.is_ok() { said.push(i) },
            }
            a.rollback(mark);
        }
        if said.len() < 2 { return Ok(vec![]) }
        let about = module.homes(&a.mentioned(ty)?);
        let (mut found, mut homes) = (vec![], Vec::<Vec<&str>>::new());
        for i in said {
            let entry = candidates[i];
            let Some((left, home)) = self.ask(module, a, ty, entry, path, |a, _, used| Ok((a.unsolved(ty)?, module.homes(used))))? else { continue };
            if homes.iter().any(|h| module.come_together(&about, h, &home)) { continue }
            homes.push(home);
            found.push((i, left));
        }
        Ok(found)
    }

    /// Candidate `i` fits, as `x`. What else fits has to be equal to it, unless it
    /// comes with it in any case. Tells which one is the oldest.
    #[allow(clippy::too_many_arguments)]
    fn oldest(&self, module: &Module, a: &mut Arena, (ty, x): (E, E), candidates: &[&Entry], relation: bool, i: usize, open: Option<&[(usize, usize)]>,
        used: usize, path: &mut Path) -> Result<usize>
    {
        let mut about: Option<Vec<&str>> = None;
        let mut homes = vec![module.homes(&self.used.borrow()[used..])];
        let mut best = (module.age_of(&self.used.borrow()[used..]), i);
        let conflict = |other: usize, terms| {
            self.conflict.replace(Some(Conflict { class: ty, ids: [candidates[i].0, candidates[other].0], terms, under: vec![] }));
            // This ends the search. If it went on, it would take back the terms in the conflict.
            two_meanings(TWO.into())
        };
        let left = if open.is_some() { a.unsolved(ty)? } else { 0 };
        let others: Vec<_> = match open {
            Some(open) => open.iter().copied().filter(|o| o.0 != i).collect(),
            None => (i + 1..candidates.len()).map(|j| (j, 0)).collect(),
        };
        for (j, leaves) in others {
            let ids = [candidates[i].0, candidates[j].0];
            self.relation.set(relation);
            let found = self.ask(module, a, ty, candidates[j], path, |a, y, used| {
                let home = module.homes(used);
                let about = match &about {
                    Some(ab) => ab,
                    None => about.insert(module.homes(&a.mentioned(ty)?)),
                };
                if homes.iter().any(|h| module.come_together(about, h, &home)) { return Ok(()) }
                if !self.alike.contains(&ids) && !a.equal_within(module, x, y) { return Err(conflict(j, Some([x, y]))) }
                homes.push(home);
                best = best.min((module.age_of(used), j));
                Ok(())
            })?;
            if open.is_some() && (found.is_none() || leaves != left) { return Err(conflict(j, None)) }
        }
        Ok(best.1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ordered_matches_agree_with_scan() {
        let mut trie = Trie::default();
        let mut all = vec![];
        let heads = [Head::Any, Head::Nat, Head::Literal(1), Head::Global(2), Head::Fst(3)];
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

    /// That an instance doesn't fit is remembered, together with the instances in
    /// scope, since another one there can change it.
    #[test]
    fn what_does_not_fit_is_tried_once() -> Result<()> {
        let mut module = Module::default();
        module.extend_with(&s::parse_file("class Named<A> { name: A -> Nat }
            class Shown<A> { show: A -> Nat }
            inst fn by_name(implicit A: Sort, inst d: Named<A>) -> Shown<A> { Shown(show = λ x => 0) }"), drop)?;
        let [named, shown] = ["Named", "Shown"].map(|c| module.names.get(c).unwrap());
        let mut a = Arena::default();
        a.reset();
        a.levels.raise(GAS as usize);
        let class = |a: &mut Arena, id| -> Result<E> {
            let levels = a.levels.list(vec![0; module.arity(id) as usize])?;
            let class = a.put(Global(id, levels))?;
            a.put(App(class, E::NAT))
        };
        let goal = class(&mut a, shown)?;
        let mut tries = vec![];
        for _ in 0..2 {
            let before = a.levels.steps();
            assert_eq!(Search::new(&[], &[]).run(&module, &mut a, goal).map_err(|e| e.message), Err(NONE.into()));
            tries.push(a.levels.steps() - before);
        }
        assert!(2 * tries[1] < tries[0], "{tries:?} steps");
        let ctx = [(None, class(&mut a, named)?)];
        assert!(Search::new(&ctx, &[0]).run(&module, &mut a, goal).is_ok());
        Ok(())
    }

    #[test]
    fn surface_head_discriminates_and_falls_back_to_unfold() -> Result<()> {
        let mut module = Module::default();
        module.extend_with(&s::parse_file("
            struct Box { n: Nat }
            fn make_a(n: Nat) -> Box { Box { n: n } }
            fn make_b(n: Nat) -> Box { Box { n: n } }
            fn only_zero(n: Nat) -> Box { make_a(n) }
            fn wrap(n: Nat) -> Box { make_b(n) }
            class Tag(b: Box) { tag: Nat }
            inst fn tag_a({ n: Nat }) -> Tag(make_a(n)) { Tag { tag: 1 } }
            inst fn tag_b({ n: Nat }) -> Tag(make_b(n)) { Tag { tag: 2 } }
            inst fn tag_zero -> Tag(only_zero(0)) { Tag { tag: 3 } }
            fn tag_of(b: Box, inst t: Tag(b)) -> Nat { t.tag }
            theorem t_a: tag_of(make_a(5)) = 1 { Refl() }
            theorem t_b: tag_of(make_b(5)) = 2 { Refl() }
            theorem t_wrap: tag_of(wrap(5)) = 2 { Refl() }
            theorem t_zero: tag_of(only_zero(0)) = 3 { Refl() }
            theorem t_fallback: tag_of(only_zero(1)) = 1 { Refl() }
            theorem t_whnf: tag_of(Box { n: 7 }) = 2 { Refl() }
            fn MyNat -> Type { Nat }
            class TyTag<A> { val: Nat }
            inst fn ty_nat -> TyTag<Nat> { TyTag { val: 9 } }
            fn ty_val<A>(inst t: TyTag<A>) -> Nat { t.val }
            theorem t_alias: ty_val<MyNat>() = 9 { Refl() }
        "), drop)?;
        let tag_class = module.names.get("Tag").unwrap();
        let make_a = module.names.get("make_a").unwrap();
        let make_b = module.names.get("make_b").unwrap();
        let only_zero = module.names.get("only_zero").unwrap();
        assert!(module.instances.has_surface_class(&module, tag_class));
        let heads = module.instances.surface_heads_for(tag_class, 0).expect("surface heads for Tag arg 0");
        assert!(heads.contains_key(&make_a));
        assert!(heads.contains_key(&make_b));
        assert!(heads.contains_key(&only_zero));
        // Type-head classes must stay purely on WHNF.
        let ty_tag = module.names.get("TyTag").unwrap();
        assert!(!module.instances.has_surface_class(&module, ty_tag));
        Ok(())
    }

    #[test]
    fn sealed_fst_projection_gets_fst_head() -> Result<()> {
        let mut module = Module::default();
        module.extend_with(&s::parse_file("
            axiom pkg_a: Sigma(λ (_: Nat) => Nat);
            axiom pkg_b: Sigma(λ (_: Nat) => Nat);
            class On(n: Nat) { v: Nat }
            inst fn on_a -> On(pkg_a.0) { On { v: 1 } }
            inst fn on_b -> On(pkg_b.0) { On { v: 2 } }
            fn val_of(n: Nat, inst o: On(n)) -> Nat { o.v }
            theorem check_a: val_of(pkg_a.0) = 1 { Refl() }
            theorem check_b: val_of(pkg_b.0) = 2 { Refl() }
        "), drop)?;
        let on = module.names.get("On").unwrap();
        let pkg_a = module.names.get("pkg_a").unwrap();
        let pkg_b = module.names.get("pkg_b").unwrap();
        let cands_a: Vec<_> = module.whnf_candidates(vec![Head::Global(on), Head::Fst(pkg_a)]).into_iter().map(|e| e.0).collect();
        let cands_b: Vec<_> = module.whnf_candidates(vec![Head::Global(on), Head::Fst(pkg_b)]).into_iter().map(|e| e.0).collect();
        assert_eq!(cands_a, vec![module.names.get("on_a").unwrap()]);
        assert_eq!(cands_b, vec![module.names.get("on_b").unwrap()]);
        assert_eq!(module.head_name(Head::Fst(pkg_a)), ".0:pkg_a");
        Ok(())
    }
}
