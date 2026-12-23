//! Let the kernel evaluate finished terms. The elaborator's own evaluator
//! copies terms and repeats work, which is fine for the few steps most types
//! need. Sums and programs can need millions. So once a term has cost a lot,
//! or nested too deeply, ask the kernel. Local variables and holes go along as
//! variables, so the kernel stops where their values would matter.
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

/// What a term can mention that the kernel has no definition of.
#[derive(Clone, Copy, PartialEq)]
enum Unknown {
    /// A variable, counted from the outermost.
    Local(u32),
    Hole(super::solve::MetaId),
}
/// The types of the unknowns, the terms, and the unknowns.
type Export = (Vec<k::Expr>, Vec<k::Expr>, Vec<Unknown>);

impl Arena {
    /// Whether to ask now, having started on this term with `start` steps left.
    pub(super) fn impatient(&self, start: usize, d: usize) -> bool {
        (start - self.levels.fuel >= PATIENCE || d >= DEEP) && self.levels.fuel <= self.next_ask
    }

    /// The weak head normal form of `x`, if the kernel can tell. Local
    /// variables and holes in it stand for themselves.
    pub(super) fn ask_head(&mut self, module: &Module, x: E) -> Result<Option<E>> {
        let Some((ctx, t, unknowns)) = self.finished(&[x])? else { return Ok(None) };
        let params = self.levels.tactic_params();
        let asked = trace::watched().then(|| (self.a_question(module, x), t[0].structural_hash()));
        let Some(t) = self.lend(module, asked, |fuel| module.db.borrow_mut().evaluate(params, &ctx, &t[0], fuel)) else { return Ok(None) };
        let head = self.proof(module, &t, &mut HashMap::default(), 0)?;
        if unknowns.is_empty() { return Ok(Some(head)); }
        let n = self.scope.len() as u32;
        let args = unknowns.iter().map(|u| self.put(match *u {
            Unknown::Local(p) => Var(n - 1 - p),
            Unknown::Hole(m) => Meta(m),
        })).collect::<Result<Vec<_>>>()?;
        self.instantiate_domain(head, &args).map(Some)
    }
    /// Whether `x` and `y` are equal, if the kernel can tell.
    pub(super) fn ask_same(&mut self, module: &Module, x: E, y: E) -> Result<Option<bool>> {
        let Some((ctx, t, unknowns)) = self.finished(&[x, y])? else { return Ok(None) };
        // Terms that differ may still agree once their holes are filled.
        if unknowns.iter().any(|u| matches!(u, Unknown::Hole(_))) { return Ok(None); }
        let params = self.levels.tactic_params();
        let asked = trace::watched().then(|| {
            let sides = [x, y].map(|x| self.a_question(module, x));
            (sides.join(" =? "), t[0].structural_hash().rotate_left(1) ^ t[1].structural_hash())
        });
        Ok(self.lend(module, asked, |fuel| module.db.borrow_mut().agree(params, &ctx, &t[0], &t[1], fuel)))
    }

    /// The outside of a term, for someone who asks what the kernel is asked.
    fn a_question(&self, module: &Module, x: E) -> String {
        fn write(a: &Arena, module: &Module, x: E, depth: usize, out: &mut String) {
            let mut args = vec![];
            let mut head = a.solved(x);
            while let App(f, x) = a.get(head) { args.push(x); head = a.solved(f); }
            match a.get(head) {
                Global(id, _) => out.push_str(&module.display_name(id).unwrap_or_else(|| format!("#{id}"))),
                Meta(_) => out.push('?'),
                Var(_) => out.push('_'),
                Lam(..) => out.push('λ'),
                Zero => out.push('0'),
                Lit(n) => out.push_str(&n.to_string()),
                _ => out.push('…'),
            }
            if args.is_empty() { return }
            if depth == 0 || out.len() > 200 { return out.push_str("(…)") }
            out.push('(');
            for (i, &x) in args.iter().rev().enumerate() {
                if i != 0 { out.push_str(", ") }
                write(a, module, x, depth - 1, out);
            }
            out.push(')');
        }
        let mut out = String::new();
        write(self, module, x, 3, &mut out);
        out
    }

    // Keep half the steps, so that a term too slow for the kernel can still
    // be compared some other way.
    fn lend<T>(&mut self, module: &Module, asked: Option<(String, u64)>, run: impl FnOnce(&mut k::Fuel) -> k::Result<T>) -> Option<T> {
        let _kernel = trace::phase_of(trace::KERNEL, "questions");
        let half = self.levels.fuel / 2;
        let mut fuel = k::Fuel::new(half as u64);
        let answer = run(&mut fuel).ok();
        if let Some((detail, key)) = asked {
            module.count_opened("questions");
            let outcome = if answer.is_none() { trace::Outcome::Failed } else { trace::Outcome::Done };
            trace::annotate(detail, key, outcome, 0);
        }
        self.levels.fuel -= half - fuel.remaining() as usize;
        answer
    }

    /// Export terms, with the types of the variables and holes they mention.
    fn finished(&mut self, roots: &[E]) -> Result<Option<Export>> {
        let start = self.levels.fuel;
        let base = self.scope.len() as u32;
        let mut seen = HashSet::default();
        let mut unknowns = vec![];
        let mut known = true;
        for &x in roots {
            known = known && self.collect(x, base, &mut seen, &mut unknowns)?;
        }
        // Looking may cost at most a quarter of the work done in between, and
        // small terms are quicker to evaluate than to send.
        let gap = (4 * (start - self.levels.fuel)).max(PATIENCE);
        self.next_ask = self.levels.fuel.saturating_sub(gap);
        if !known { return Ok(None); }
        let mut ctx = vec![];
        for (i, &u) in unknowns.iter().enumerate() {
            let (ty, base) = self.type_of_unknown(u);
            let Some(ty) = self.send(ty, base, &unknowns[..i])? else { return Ok(None) };
            ctx.push(ty);
        }
        let mut out = vec![];
        for &root in roots {
            let Some(t) = self.send(root, base, &unknowns)? else { return Ok(None) };
            out.push(t);
        }
        Ok(Some((ctx, out, unknowns)))
    }

    /// The type of a variable or hole, and how many variables it can mention.
    fn type_of_unknown(&self, u: Unknown) -> (E, u32) {
        match u {
            Unknown::Local(p) => (self.scope[p as usize], p),
            Unknown::Hole(m) => (self.hole_type(m), 0),
        }
    }

    /// Add the variables and holes of `root` to `out`, each after those that
    /// its type mentions. `root` stands under the first `base` variables.
    fn collect(&mut self, root: E, base: u32, seen: &mut HashSet<(E, u32, u32)>, out: &mut Vec<Unknown>) -> Result<bool> {
        let mut todo = vec![(root, 0)];
        while let Some((x, depth)) = todo.pop() {
            let x = self.solved(x);
            if !seen.insert((x, depth, base)) { continue; }
            self.tick(0)?;
            if seen.len() > NODES { return Ok(false); }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Unknown::Hole(m),
                Var(i) if i >= depth => match base.checked_sub(i - depth + 1) {
                    Some(p) => Unknown::Local(p),
                    None => return Ok(false),
                },
                _ => {
                    node.map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
                    continue;
                }
            };
            if out.contains(&unknown) { continue; }
            let (ty, base) = self.type_of_unknown(unknown);
            if !self.collect(ty, base, seen, out)? { return Ok(false); }
            out.push(unknown);
        }
        Ok(true)
    }

    /// Export `root`, which stands under `base` variables, to where only
    /// `unknowns` are in scope.
    fn send(&mut self, root: E, base: u32, unknowns: &[Unknown]) -> Result<Option<k::Expr>> {
        // Values under evaluation can nest far deeper than source terms, so
        // convert the parts of each term before the term itself.
        let mut renamed: HashMap<(E, u32), E> = HashMap::default();
        let mut memo = HashMap::default();
        let mut todo = vec![(self.solved(root), 0, false)];
        while let Some((x, depth, ready)) = todo.pop() {
            if renamed.contains_key(&(x, depth)) { continue; }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Some(Unknown::Hole(m)),
                Var(i) if i >= depth => Some(Unknown::Local(base - 1 - (i - depth))),
                _ => None,
            };
            let y = if let Some(u) = unknown {
                let i = unknowns.iter().rev().position(|&v| v == u).ok_or("unknown is not in scope")?;
                self.put(Var(depth + i as u32))?
            } else if ready {
                let node = node.map(|y, binds| Ok(renamed[&(self.solved(y), depth + binds)]))?;
                self.put(node)?
            } else {
                todo.push((x, depth, true));
                node.map(|y, binds| { todo.push((self.solved(y), depth + binds, false)); Ok(y) })?;
                continue;
            };
            // Unsolved universes also leave a term unfinished.
            if !memo.contains_key(&y) {
                let Ok(t) = self.kernel_expr(y, &mut memo, 0) else { return Ok(None) };
                memo.insert(y, t);
            }
            renamed.insert((x, depth), y);
        }
        Ok(Some(memo[&renamed[&(self.solved(root), 0)]].clone()))
    }
}
