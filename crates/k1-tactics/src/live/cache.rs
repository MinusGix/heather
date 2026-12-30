use k1::hash::HashSet;
use k1::{Expr, Node, Result};

/// Owned by one append-only module. Never key a cache by prefix length
/// across modules. The arena adapter owns publication and checkpoint APIs.
pub struct CompiledTacticLib<A> {
    arena: A,
    next: u32,
}

impl<A> CompiledTacticLib<A> {
    pub fn new(arena: A) -> Self {
        Self { arena, next: 0 }
    }

    pub fn sync(
        &mut self,
        end: usize,
        mut publish: impl FnMut(&mut A, u32) -> Result<u32>,
    ) -> Result<&mut A> {
        while (self.next as usize) < end {
            let next = publish(&mut self.arena, self.next)?;
            if next <= self.next {
                return Err(k1::Error::InvalidBlock);
            }
            self.next = next;
        }
        if self.next as usize != end {
            return Err(k1::Error::InvalidBlock);
        }
        Ok(&mut self.arena)
    }
}

/// Track actual assumptions through checked types and original bodies.
/// Conversion entries alone cannot distinguish sealed theorems from axioms.
#[derive(Default)]
pub struct Assumptions {
    tainted: HashSet<u32>,
    slots: u32,
    blocks: usize,
}

impl Assumptions {
    /// Go on at `slot`. The ones before it are vacant or audited.
    pub fn leave(&mut self, slot: u32) -> Result<()> {
        if slot < self.slots {
            return Err(k1::Error::InvalidBlock);
        }
        self.slots = slot;
        Ok(())
    }
    pub fn blocks(&self) -> usize {
        self.blocks
    }

    /// Advance over an audited axiom-free initial segment without
    /// exporting its opaque bodies. Later blocks cannot be referenced by it.
    pub fn clean_prefix(&mut self, blocks: usize, slots: usize) -> Result<()> {
        if !self.tainted.is_empty() || blocks < self.blocks || slots < self.slots as usize {
            return Err(k1::Error::InvalidBlock);
        }
        self.slots = slots.try_into().map_err(|_| k1::Error::Overflow)?;
        self.blocks = blocks;
        Ok(())
    }

    pub fn has_assumptions(&self) -> bool {
        !self.tainted.is_empty()
    }

    pub fn extend(&mut self, env: &dyn crate::KernelEnv, batch: Vec<k1::Decl>) -> Result<()> {
        use k1::Decl::*;
        for d in batch {
            let id = self.slots;
            let slots = match d {
                Axiom { .. } => {
                    self.tainted.insert(id);
                    1
                }
                Def { body, .. } => {
                    if self.uses(&body) {
                        self.tainted.insert(id);
                    }
                    1
                }
                CoInd(b) => 2 + b.fields.len(),
                IndBlock(b) if b.eta => 2 + b.members[0].ctors[0].fields.len(),
                IndBlock(b) => b.members.iter().map(|m| 2 + m.ctors.len()).sum(),
            };
            let end = id
                .checked_add(slots.try_into().map_err(|_| k1::Error::Overflow)?)
                .ok_or(k1::Error::Overflow)?;
            for i in id..end {
                if self.uses(&env.decl(i)?.ty) {
                    self.tainted.extend(id..end);
                    break;
                }
            }
            self.slots = end;
            self.blocks += 1;
        }
        Ok(())
    }

    pub fn uses(&self, term: &Expr) -> bool {
        if self.tainted.is_empty() {
            return false;
        }
        let mut work = vec![term.clone()];
        let mut seen = HashSet::default();
        while let Some(t) = work.pop() {
            if !seen.insert(t.clone()) {
                continue;
            }
            if let Node::Const(id, _) = *t
                && self.tainted.contains(&id)
            {
                return true;
            }
            t.map(
                &mut work,
                |w, child, _| {
                    w.push(child.clone());
                    Ok(child.clone())
                },
                |_, l| Ok(l.clone()),
            )
            .expect("infallible traversal");
        }
        false
    }
}
