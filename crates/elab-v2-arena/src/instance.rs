//! Discriminate on class and rigid argument heads. Unknown heads on
//! either side broaden the search. Always recheck under a solver mark.
use super::*;
use std::collections::BinaryHeap;

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
pub(super) enum Head {
    Global(u32),
    Nat,
    Literal(u64),
    Any,
}
type Key = Vec<Head>;
#[derive(Default)]
struct Branch {
    edges: HashMap<Head, u32>,
    entries: Vec<usize>,
}
#[derive(Default)]
pub(super) struct Trie {
    nodes: Vec<Branch>,
    entries: Vec<(u32, Vec<Mode>)>,
}
impl Trie {
    pub fn insert(&mut self, key: Key, id: u32, modes: Vec<Mode>) {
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
        self.entries.push((id, modes));
    }
    fn candidates(&self, key: Key) -> impl Iterator<Item = &(u32, Vec<Mode>)> {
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
        let mut heap = BinaryHeap::new();
        for i in frontier {
            let entries = &self.nodes[i as usize].entries;
            if let Some(&last) = entries.last() {
                heap.push((last, i, entries.len() - 1))
            }
        }
        std::iter::from_fn(move || {
            let (id, i, j) = heap.pop()?;
            if j > 0 {
                heap.push((self.nodes[i as usize].entries[j - 1], i, j - 1))
            }
            Some(&self.entries[id])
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
            key.push(match self.head_args(arg).0 {
                Global(i, _) => Head::Global(i),
                Nat => Head::Nat,
                Zero => Head::Literal(0),
                Lit(n) => Head::Literal(n),
                _ => Head::Any,
            })
        }
        Ok(key)
    }
    fn weight(&mut self, t: E) -> Result<usize> {
        let mut todo = vec![t];
        let mut size = 0;
        while let Some(e) = todo.pop() {
            self.tick(0)?;
            size += 1;
            if let App(f, a) = self.get(e) {
                todo.extend([f, a])
            }
        }
        Ok(size)
    }
}
pub(super) struct Goal {
    hole: E,
    ty: E,
    ctx: Vec<(Option<SymId>, E)>,
    locals: Vec<usize>,
}
impl Elab<'_, '_> {
    pub fn defer(&mut self, ty: E) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        self.pending.push(Goal {
            hole,
            ty,
            ctx: self.ctx.clone(),
            locals: self.locals.clone(),
        });
        Ok(hole)
    }
    pub fn implicit(&mut self, ty: E) -> Result<E> {
        let term = self.a.fresh(self.ctx, ty)?;
        if let Sort(level) = self.a.get(ty) && level != 0 {
            self.inferred.push(InferredType { term, level, ctx: self.ctx.clone() });
        }
        Ok(term)
    }
    pub fn resolve(&mut self) -> Result<()> {
        for goal in self.pending.drain(..) {
            let value = goal.search(self.module, self.a, goal.ty, &mut vec![])?;
            self.a.attempt(self.module, goal.hole, value, false)?;
        }
        // Type holes can be solved after leaving the binder that created
        // them. Recover their universe in the original context.
        while let Some(mut goal) = self.inferred.pop() {
            std::mem::swap(self.ctx, &mut goal.ctx);
            let level = self.carrier_level(goal.term, 0);
            std::mem::swap(self.ctx, &mut goal.ctx);
            self.a.levels.unify(goal.level, level?)?;
        }
        Ok(())
    }
}
impl Goal {
    fn search(
        &self,
        module: &Module,
        a: &mut Arena,
        ty: E,
        path: &mut Vec<(Head, usize)>,
    ) -> Result<E> {
        a.tick(path.len())?;
        let ty = a.zonk(ty)?;
        let key = a.key(module, ty)?;
        for &i in self.locals.iter().rev() {
            let lift = (self.ctx.len() - i) as u32;
            let t = a.shift(self.ctx[i].1, lift)?;
            match a.attempt(module, t, ty, false) {
                Ok(()) => return a.put(Var(lift - 1)),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => (),
            }
        }
        let weight = a.weight(ty)?;
        ensure(
            path.len() < 24 && path.iter().all(|&(h, w)| h != key[0] || weight < w),
            "non-decreasing instance search",
        )?;
        let parent = (key[0], weight);
        for (id, modes) in module.instances.candidates(key) {
            a.tick(0)?;
            let mark = a.mark();
            path.push(parent);
            let result: Result<E> = (|| {
                let ls = a.levels.fresh_args(module.arity(*id))?;
                let mut x = a.put(Global(*id, ls))?;
                let mut t = a.import(
                    module,
                    module.db.decl_type(*id).map_err(|_| "missing instance")?,
                    ls, 0,
                )?;
                let mut subgoals = vec![];
                for mode in modes {
                    let Pi(dom, cod) = a.get(t) else {
                        return Err("instance arity".into());
                    };
                    let arg = a.fresh(&self.ctx, dom)?;
                    if *mode == Mode::Inst {
                        subgoals.push((arg, dom))
                    }
                    x = a.put(App(x, arg))?;
                    t = a.sub(cod, arg)?;
                }
                a.attempt(module, t, ty, false)?;
                for (hole, dom) in subgoals {
                    let value = self.search(module, a, dom, path)?;
                    a.attempt(module, hole, value, false)?;
                }
                ensure(a.solved_since(&mark), "incomplete candidate")?;
                Ok(x)
            })();
            path.pop();
            if result.is_ok() || result.as_ref().is_err_and(|e| e.is_resource_error()) {
                return result;
            }
            a.rollback(mark);
        }
        Err("no instance".into())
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
            let expected: Vec<_> = all
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, key)| {
                    key.iter()
                        .zip(query)
                        .all(|(&x, &y)| x == Head::Any || y == Head::Any || x == y)
                })
                .map(|(i, _)| i as u32)
                .collect();
            let actual: Vec<_> = trie.candidates(query.clone()).map(|x| x.0).collect();
            assert_eq!(actual, expected);
        }
    }
}
