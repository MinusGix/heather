//! Let the kernel evaluate finished terms. The elaborator's own evaluator
//! copies terms and repeats work, which is fine for the few steps most types
//! need. Sums and programs can need millions. So once a term has cost a lot,
//! or nested too deeply, and has no holes or free variables, ask the kernel.
//!
//! This only affects what the elaborator tries. The kernel still checks the
//! finished declaration.
use super::*;
use heather_k1::hash::HashSet;

/// Steps to spend on a term before asking.
const PATIENCE: usize = 1000;
/// Ask at once for a term nested this deeply inside others. Nesting stops at
/// 160, and every level may repeat the ones below it.
const DEEP: usize = 32;
/// Give up on finding out whether a larger term is finished.
const NODES: usize = 4096;

impl Arena {
    /// Whether to ask now, having started on this term with `start` steps left.
    pub(super) fn impatient(&self, start: usize, d: usize) -> bool {
        (start - self.levels.fuel >= PATIENCE || d >= DEEP) && self.levels.fuel <= self.next_ask
    }

    /// The weak head normal form of `x`, if the kernel can tell.
    pub(super) fn ask_head(&mut self, module: &Module, x: E) -> Result<Option<E>> {
        let Some(t) = self.finished(module, &[x])? else { return Ok(None) };
        let params = self.levels.tactic_params();
        let Some(t) = self.lend(|fuel| module.db.borrow_mut().evaluate(params, &t[0], fuel)) else { return Ok(None) };
        self.proof(module, &t, &mut HashMap::default(), 0).map(Some)
    }
    /// Whether `x` and `y` are equal, if the kernel can tell.
    pub(super) fn ask_same(&mut self, module: &Module, x: E, y: E) -> Result<Option<bool>> {
        let Some(t) = self.finished(module, &[x, y])? else { return Ok(None) };
        let params = self.levels.tactic_params();
        Ok(self.lend(|fuel| module.db.borrow_mut().agree(params, &t[0], &t[1], fuel)))
    }

    // Keep half the steps, so that a term too slow for the kernel can still
    // be compared some other way.
    fn lend<T>(&mut self, run: impl FnOnce(&mut k::Fuel) -> k::Result<T>) -> Option<T> {
        let half = self.levels.fuel / 2;
        let mut fuel = k::Fuel::new(half as u64);
        let answer = run(&mut fuel).ok();
        let spent = half - fuel.remaining() as usize;
        self.levels.fuel -= spent;
        // The kernel's steps are no reason for the terms around this one to ask too.
        self.next_ask = self.next_ask.saturating_sub(spent);
        answer
    }

    /// Export terms that have no holes and no free variables.
    fn finished(&mut self, module: &Module, roots: &[E]) -> Result<Option<Vec<k::Expr>>> {
        let start = self.levels.fuel;
        let mut seen = HashSet::default();
        let mut todo: Vec<_> = roots.iter().map(|&x| (x, 0)).collect();
        let mut closed = true;
        while let Some((x, depth)) = todo.pop() {
            let x = self.solved(x);
            if !seen.insert((x, depth)) { continue; }
            self.tick(0)?;
            let node = self.get(x);
            closed = seen.len() <= NODES && !matches!(node, Meta(_)) && !matches!(node, Var(i) if i >= depth);
            if !closed { break; }
            node.map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
        }
        // Looking may cost at most a quarter of the work done in between, and
        // small terms are quicker to evaluate than to send.
        let gap = (4 * (start - self.levels.fuel)).max(PATIENCE);
        self.next_ask = self.levels.fuel.saturating_sub(gap);
        if !closed { return Ok(None); }
        let mut memo = HashMap::default();
        let mut out = vec![];
        for &root in roots {
            // Values under evaluation can nest far deeper than source terms,
            // so convert the parts of each term before the term itself.
            let mut todo = vec![(self.solved(root), false)];
            while let Some((x, ready)) = todo.pop() {
                if memo.contains_key(&x) { continue; }
                if ready {
                    let node = self.get(x).map(|y, _| Ok(self.solved(y)))?;
                    let y = self.put(node)?;
                    // Unsolved universes also leave a term unfinished.
                    let Ok(t) = self.kernel_expr(y, &mut memo, 0) else { return Ok(None) };
                    memo.insert(x, t);
                } else {
                    todo.push((x, true));
                    todo.extend(self.get(x).children().map(|y| (self.solved(y), false)));
                }
            }
            out.push(memo[&self.solved(root)].clone());
        }
        // The kernel may unfold any of these. If a cached import left out its
        // body, the file has to be checked again with it.
        for (x, _) in seen {
            if let Global(id, _) = self.get(x) { module.request_body(id); }
        }
        Ok(Some(out))
    }
}
