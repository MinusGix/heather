//! In a long queue of given equations, most new left sides don't occur in
//! any of the earlier ones. Invert the same masks that `touches` consults,
//! for the duration of one pass through the queue. There is no state to undo
//! at a case split. Only `touches` can decide to put an entry back.
use super::*;

#[derive(Default)]
pub(super) struct Watches {
    facts: Uses,
    equations: Uses,
}

/// One bit per entry in a block, one column per bit of a term's mask.
/// The first `indexed` entries haven't moved since we recorded them.
#[derive(Default)]
struct Uses {
    blocks: Vec<[u64; 128]>,
    indexed: usize,
    generation: usize,
}

impl Uses {
    fn add(&mut self, mut mask: u128) {
        if self.indexed.is_multiple_of(64) { self.blocks.push([0; 128]); }
        let block = &mut self.blocks[self.indexed / 64];
        let bit = 1 << (self.indexed % 64);
        while mask != 0 {
            block[mask.trailing_zeros() as usize] |= bit;
            mask &= mask - 1;
        }
        self.indexed += 1;
    }

    /// The next entry that may mention a term. A new blocker can invalidate
    /// masks even during a walk. In that case every remaining entry counts.
    fn next(&self, column: usize, mut at: usize, generation: usize) -> usize {
        if generation != self.generation || at >= self.indexed { return at }
        while at < self.indexed {
            let bits = self.blocks[at / 64][column] >> (at % 64);
            if bits != 0 { return at + bits.trailing_zeros() as usize }
            at += 64 - at % 64;
        }
        self.indexed
    }

    /// Visit candidates in insertion order. A successful visit queues an
    /// entry and removes it. Move each intervening run once, returning the
    /// first position where an equation index might need repair.
    fn wake<T: Copy>(
        &mut self, g: &mut Ground<'_, '_, '_>, entries: &mut Vec<T>, column: usize, many: bool,
        mut mask: impl FnMut(&mut Ground<'_, '_, '_>, T) -> Result<u128>,
        mut visit: impl FnMut(&mut Ground<'_, '_, '_>, T) -> Result<bool>,
    ) -> Result<usize> {
        if self.generation != g.mask_generation {
            self.blocks.clear();
            self.indexed = 0;
            self.generation = g.mask_generation;
        }
        // A single equation in a short context is cheaper to scan directly.
        if many && entries.len() >= 16 {
            for &entry in &entries[self.indexed..] { self.add(mask(g, entry)?); }
        }
        let len = entries.len();
        let (mut first, mut start, mut kept) = (len, 0, 0);
        let mut i = self.next(column, 0, g.mask_generation);
        while i < len {
            if visit(g, entries[i])? {
                first = first.min(i);
                if kept != start { entries.copy_within(start..i, kept); }
                kept += i - start;
                start = i + 1;
            }
            i = self.next(column, i + 1, g.mask_generation);
        }
        if start != 0 {
            entries.copy_within(start.., kept);
            entries.truncate(kept + len - start);
            if first < self.indexed {
                self.blocks.truncate(first / 64);
                self.indexed = self.blocks.len() * 64;
            }
        }
        Ok(first)
    }
}

impl Watches {
    pub(super) fn requeue(&mut self, g: &mut Ground<'_, '_, '_>, s: &mut State, left: Local) -> Result<()> {
        let column = own_bit(left).trailing_zeros() as usize;
        let many = s.queue.len() >= 8;
        self.facts.wake(g, &mut s.facts, column, many, |g, f| g.mask(f.prop), |g, f| {
            if !g.touches(f.prop, left)? { return Ok(false) }
            s.queue.push_back(f);
            Ok(true)
        })?;
        let first = self.equations.wake(g, &mut s.equations, column, many,
            |g, e| Ok(g.mask(e.left)? | g.mask(e.right)?),
            |g, e| {
                if !g.touches(e.left, left)? && !g.touches(e.right, left)? { return Ok(false) }
                s.index.remove(&e.left);
                s.queue.push_back(Fact { prop: g.equal(e.ty, e.left, e.right)?, proof: e.proof });
                Ok(true)
            },
        )?;
        for i in first..s.equations.len() { s.index.insert(s.equations[i].left, i); }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Uses;

    #[test]
    fn candidates_across_blocks_and_after_a_new_dependency() {
        let mut uses = Uses::default();
        let masks: Vec<_> = (0..153).map(|i| 1u128 << (i % 128) | 1 << ((i * 19) % 128)).collect();
        for &mask in &masks { uses.add(mask); }
        for k in 0..128 {
            for at in 0..160 {
                let first = (at..masks.len()).find(|&i| masks[i] & (1 << k) != 0);
                assert_eq!(uses.next(k, at, 0), first.unwrap_or(masks.len().max(at)));
                assert_eq!(uses.next(k, at, 1), at);
            }
        }
    }
}
