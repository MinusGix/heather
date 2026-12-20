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
        self.transaction_metered(params, &mut Fuel::new(fuel), run)
    }

    pub(super) fn transaction_metered<T>(
        &mut self,
        params: u16,
        fuel: &mut Fuel,
        run: impl FnOnce(&mut Checker<'_>) -> Result<T>,
    ) -> Result<T> {
        // Scratch and promotion use private logs. Only publication can
        // retain new roots (including kinds and shared Nat types).
        let inputs = self.undo.take();
        let base = self.prefix.len();
        let result = self.check_transaction(params, fuel, run);
        if self.prefix.len() == base {
            self.undo = inputs;
        } else {
            self.checkpoint = None;
        }
        result
    }

    fn check_transaction<T>(
        &mut self,
        params: u16,
        fuel: &mut Fuel,
        run: impl FnOnce(&mut Checker<'_>) -> Result<T>,
    ) -> Result<T> {
        let base = self.prefix.len();
        let start = self.nodes.len();
        let levels = self.levels.len();
        let offsets = self.offsets;
        let args = self.args.len();
        self.undo = Some(Vec::new());
        let mut checker = self.checker(params, std::mem::replace(fuel, Fuel::new(0)));
        let result = run(&mut checker);
        let used_nat = checker.nat_types.is_some();
        *fuel = checker.f.fuel;
        // Invalidate every judgment before scratch IDs can be reused,
        // including on error and the no-scratch fast return.
        self.context = checker.ctx;
        reset(&mut self.context, 0);
        self.inferred.clear();
        self.converted.clear();
        if self.inferred.capacity() > 256 {
            self.inferred = HashMap::new();
        }
        if self.converted.capacity() > 256 {
            self.converted = HashSet::new();
        }
        let result = result.and_then(|value| {
            for entry in &self.prefix[base..] {
                if entry.ty.0 as usize >= self.nodes.len()
                    || entry.body.is_some_and(|b| b.0 as usize >= start)
                {
                    return Err(Error::InvalidBlock);
                }
            }
            Ok(value)
        });
        let scratch = self.nodes.len() != start || self.levels.len() != levels;
        if !scratch && result.is_ok() {
            self.undo = None;
            return result;
        }
        let live = if result.is_ok() {
            self.live(base, start, fuel)
        } else {
            Ok(vec![])
        };
        let rollback = |db: &mut Self| {
            let undo = db.undo.take().unwrap();
            db.reset_scratch(start, levels, offsets, args, undo);
        };
        rollback(self);
        let result = result.and_then(|value| {
            let live = live?;
            if !live.is_empty()
                || (used_nat && self.nat_types.is_none() && self.prefix.len() > base)
            {
                // Promotion can fail too. Keep its probes separate from scratch.
                self.undo = Some(vec![]);
                let promoted = self.promote(base, start, live).and_then(|()| {
                    if used_nat && self.nat_types.is_none() {
                        self.nat_types = Some(self.make_nat_types()?);
                    }
                    Ok(())
                });
                if let Err(e) = promoted {
                    rollback(self);
                    return Err(e);
                }
                self.undo = None;
            }
            Ok(value)
        });
        if result.is_err() {
            for i in base..self.prefix.len() {
                self.kinds.remove(&(i as u32));
            }
            self.prefix.truncate(base);
        }
        result
    }

    fn live(&self, base: usize, start: usize, fuel: &mut Fuel) -> Result<Vec<Live>> {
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
                    Const => {
                        fuel.charge(self.arguments(n).len())?;
                        self.arguments(n)
                            .iter()
                            .map(|&l| self.level_ref(l, fuel).cloned())
                            .collect::<Result<_>>()?
                    }
                    Sort | Unit | Empty | SEmpty | Triv => {
                        vec![self.level_ref(n.operands[0], fuel)?.clone()]
                    }
                    _ => vec![],
                };
                live.push((E(word(i)?), n, ls));
            }
        }
        Ok(live)
    }
    fn reset_scratch(
        &mut self,
        start: usize,
        levels: usize,
        offsets: u32,
        args: usize,
        undo: Vec<Probe>,
    ) {
        self.remove_probes(undo);
        reset(&mut self.nodes, start);
        reset(&mut self.hashes, start);
        reset(&mut self.levels, levels);
        self.offsets = offsets;
        reset(&mut self.args, args);
        if let Some(map) = &mut self.intern
            && map.capacity() > map.len().saturating_mul(4).max(4096)
        {
            map.shrink_to_fit();
        }
        if self.level_ids.capacity() > levels.saturating_mul(4).max(4096) {
            self.level_ids.shrink_to_fit();
        }
    }
    fn promote(&mut self, base: usize, start: usize, live: Vec<Live>) -> Result<()> {
        // Live is reverse topological. Only scratch IDs need remapping.
        let len = live.first().map_or(0, |(e, ..)| e.0 as usize - start + 1);
        let mut moved: Vec<Option<E>> = vec![None; len];
        for (old, mut n, ls) in live.into_iter().rev() {
            for x in &mut n.operands[..n.tag.arity()] {
                if *x as usize >= start {
                    *x = moved[*x as usize - start].ok_or(Error::InvalidBlock)?.0;
                }
            }
            let args: Vec<_> = ls
                .iter()
                .map(|l| Ok(self.intern_level(l)?.0))
                .collect::<Result<_>>()?;
            if n.tag != Const && !args.is_empty() {
                n.operands[0] = args[0];
            }
            moved[old.0 as usize - start] = Some(self.push(n.tag, n.operands, &args)?);
        }
        for entry in &mut self.prefix[base..] {
            if entry.ty.0 as usize >= start {
                entry.ty = moved[entry.ty.0 as usize - start].ok_or(Error::InvalidBlock)?;
                if entry.ty.0 as usize >= self.nodes.len() {
                    return Err(Error::InvalidBlock);
                }
            }
        }
        Ok(())
    }
}
type Live = (E, Node, Vec<L>);
