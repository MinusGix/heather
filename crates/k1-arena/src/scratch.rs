//! Caller-owned IDs precede the checkpoint. Only generated signatures
//! and the shared Nat types escape it. Reduction metadata references the original field syntax.
use super::*;

fn reset<T>(v: &mut Vec<T>, len: usize) {
    v.truncate(len);
    // Avoid a reallocation per declaration, but release large reductions.
    if v.capacity() > len.saturating_mul(2).max(4096) {
        v.shrink_to(len + 32);
    }
}

impl Arena {
    // The result must not contain scratch IDs. Published declarations are
    // the only roots that require remapping.
    pub(super) fn transaction<T>(
        &mut self,
        params: u16,
        fuel: u64,
        run: impl FnOnce(&mut Checker<'_>) -> Result<T>,
    ) -> Result<T> {
        let base = self.prefix.len();
        let start = self.nodes.len();
        let (levels, offsets, args) = (self.levels.len(), self.offsets.len(), self.args.len());
        self.undo = Some(Vec::new());
        let mut checker = self.checker(params, fuel);
        let result = run(&mut checker);
        let used_nat = checker.nat_types.is_some();
        let undo = self.undo.take().unwrap();
        if result.is_err() {
            for i in base..self.prefix.len() {
                self.kinds.remove(&word(i));
            }
            self.prefix.truncate(base);
        }

        if self.nodes.len() == start && self.levels.len() == levels {
            return result;
        }
        self.finish(base, start, levels, offsets, args, undo);
        // Keep the two shared closed types only after a successful declaration.
        // Recreate them after rollback so the cache never holds scratch IDs.
        if used_nat && self.nat_types.is_none() && self.prefix.len() > base {
            self.nat_types = Some(self.make_nat_types());
        }
        result
    }

    fn finish(
        &mut self,
        base: usize,
        start: usize,
        levels: usize,
        offsets: usize,
        args: usize,
        undo: Vec<Probe>,
    ) {
        // Save the live suffix in topological order. Ordinary declarations
        // already point into the permanent prefix and skip this pass.
        let mut live = Vec::new();
        if self.prefix[base..].iter().any(|e| e.ty.0 as usize >= start) {
            let mut needed = vec![false; self.nodes.len() - start];
            for entry in &self.prefix[base..] {
                if let Some(i) = (entry.ty.0 as usize).checked_sub(start) {
                    needed[i] = true;
                }
            }
            for i in (start..self.nodes.len()).rev() {
                if !needed[i - start] {
                    continue;
                }
                let n = self.nodes[i];
                for child in n.children() {
                    if let Some(j) = (child.0 as usize).checked_sub(start) {
                        needed[j] = true;
                    }
                }
                let ls = match n.tag {
                    Const => self
                        .arguments(n)
                        .iter()
                        .map(|&l| self.export_level(l))
                        .collect(),
                    Sort | Unit | Empty | SEmpty | Triv => vec![self.export_level(n.operands[0])],
                    _ => vec![],
                };
                live.push((E(word(i)), n, ls));
            }
        }
        for probe in undo {
            match probe {
                Probe::Level(key) => {
                    self.level_ids.remove(&key);
                }
                Probe::Expr(key) => {
                    self.intern.as_mut().unwrap().remove(&key);
                }
            }
        }
        reset(&mut self.nodes, start);
        reset(&mut self.hashes, start);
        reset(&mut self.levels, levels);
        reset(&mut self.offsets, offsets);
        reset(&mut self.args, args);
        if let Some(map) = &mut self.intern
            && map.capacity() > map.len().saturating_mul(4).max(4096)
        {
            map.shrink_to_fit();
        }
        if self.level_ids.capacity() > levels.saturating_mul(4).max(4096) {
            self.level_ids.shrink_to_fit();
        }

        let mut moved = HashMap::<E, E>::new();
        for (old, mut n, ls) in live.into_iter().rev() {
            for x in &mut n.operands[..n.tag.arity()] {
                if *x as usize >= start {
                    *x = moved[&E(*x)].0;
                }
            }
            let args: Vec<_> = ls.iter().map(|l| self.intern_level(l).0).collect();
            if n.tag != Const && !args.is_empty() {
                n.operands[0] = args[0];
            }
            moved.insert(old, self.push(n.tag, n.operands, &args));
        }
        for entry in &mut self.prefix[base..] {
            if entry.ty.0 as usize >= start {
                entry.ty = moved[&entry.ty];
            }
        }
    }
}
