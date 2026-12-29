use super::*;

/// Single-use watermark for unpublished inputs. See [Arena::checkpoint].
#[derive(Debug)]
#[must_use]
pub struct Checkpoint {
    token: Arc<()>,
    prefix: usize,
    nodes: usize,
    levels: usize,
    offsets: u32,
    args: usize,
}

impl Arena {
    /// Mark the current inputs in O(1). A new checkpoint supersedes the
    /// previous one. Publishing any declaration also retires the mark.
    /// Failed checks and def_eq leave it active. Dropping the handle alone
    /// leaves probe logging enabled until publication or the next checkpoint.
    pub fn checkpoint(&mut self) -> Checkpoint {
        let token = Arc::new(());
        self.checkpoint = Some(token.clone());
        self.undo = Some(Vec::new());
        Checkpoint {
            token,
            prefix: self.prefix.len(),
            nodes: self.nodes.len(),
            levels: self.levels.len(),
            offsets: self.offsets,
            args: self.args.len(),
        }
    }

    fn validate_checkpoint(&self, cp: &Checkpoint) -> Result<()> {
        if !self.checkpoint.as_ref().is_some_and(|t| Arc::ptr_eq(t, &cp.token))
            || cp.prefix != self.prefix.len()
            || cp.nodes > self.nodes.len()
            || cp.levels > self.levels.len()
            || cp.offsets > self.offsets
            || cp.args > self.args.len()
        {
            return Err(Error::InvalidBlock);
        }
        Ok(())
    }

    /// Discard inputs allocated since the mark, retaining capacity. Discard
    /// all corresponding caller-held IDs too, as their indices can be reused.
    /// Foreign, superseded or pre-publication marks return InvalidBlock
    /// without modifying the arena.
    ///
    /// Constant in the committed prefix. Flat nodes and argument words
    /// truncate in O(1), with expected O(1) per new level or interned node
    /// to remove its exact probe and drop any owned level storage.
    pub fn rewind(&mut self, cp: Checkpoint) -> Result<()> {
        self.validate_checkpoint(&cp)?;
        let undo = self.undo.take().ok_or(Error::InvalidBlock)?;
        self.checkpoint = None;
        self.remove_probes(undo);
        self.nodes.truncate(cp.nodes);
        self.hashes.truncate(cp.nodes);
        self.levels.truncate(cp.levels);
        self.offsets = cp.offsets;
        self.args.truncate(cp.args);
        Ok(())
    }

    /// Like [Arena::add], automatically rewinding inputs on check failure.
    /// Take the checkpoint before constructing the declaration. Invalid
    /// checkpoints return InvalidBlock before attempting publication.
    pub fn add_checked(
        &mut self,
        cp: Checkpoint,
        params: u16,
        decl: check::Decl,
        fuel: u64,
    ) -> Result<u32> {
        self.validate_checkpoint(&cp)?;
        self.add(params, decl, fuel).or_else(|err| {
            self.rewind(cp)?;
            Err(err)
        })
    }

    /// Check a declaration without publishing it, always rewinding inputs back
    /// to `cp` on both success and failure. Invalid checkpoints return
    /// InvalidBlock before checking or modifying the arena.
    pub fn check_only(
        &mut self,
        cp: Checkpoint,
        params: u16,
        decl: check::Decl,
        fuel: u64,
    ) -> Result<()> {
        self.validate_checkpoint(&cp)?;
        let result = self.check_without_publishing(params, decl, &mut Fuel::new(fuel));
        self.rewind(cp)?;
        result
    }

    pub(super) fn remove_probes(&mut self, undo: Vec<Probe>) {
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
    }
}

#[cfg(test)]
#[path = "rewind_tests.rs"]
mod tests;
