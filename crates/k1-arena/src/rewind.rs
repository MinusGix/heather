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
        for slot in &mut self.small_levels {
            if slot.is_some_and(|id| (id.0 as usize) >= cp.levels) {
                *slot = None;
            }
        }
        self.offsets = cp.offsets;
        self.args.truncate(cp.args);
        if (self.vm_open_max as usize) > cp.nodes {
            self.vm_open_code.retain(|&(e, _), _| (e.0 as usize) < cp.nodes);
            self.vm_open_max = self.vm_open_code.keys().map(|&(e, _)| e.0 + 1).max().unwrap_or(0);
        }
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

    fn rollback_batch(
        &mut self,
        cp: Checkpoint,
        base_prefix: usize,
        pre_batch_nodes: usize,
        pre_batch_levels: usize,
        saved_undo: Option<Vec<Probe>>,
    ) {
        let end_prefix = self.prefix.len();
        for id in base_prefix..end_prefix {
            let id = id as u32;
            self.kinds.remove(&id);
            self.fast.remove(&id);
            self.words.remove(&id);
            self.vm_code.remove(&id);
        }
        self.vm_open_code.clear();
        self.vm_open_max = 0;
        let base_u32 = base_prefix as u32;
        for wt in self.words.values_mut() {
            if wt.of_nat.is_some_and(|id| id >= base_u32) {
                wt.of_nat = None;
            }
        }
        self.prefix.truncate(base_prefix);
        self.checkpoint = None;
        self.undo = None;
        if self.nodes.len() == pre_batch_nodes && self.levels.len() == pre_batch_levels {
            if let Some(undo) = saved_undo {
                self.remove_probes(undo);
            }
        } else {
            if let Some(intern) = &mut self.intern {
                intern.retain(|_, v| (v.0 as usize) < cp.nodes);
            }
            self.level_ids.retain(|_, v| (v.0 as usize) < cp.levels);
        }
        self.nodes.truncate(cp.nodes);
        self.hashes.truncate(cp.nodes);
        self.levels.truncate(cp.levels);
        for slot in &mut self.small_levels {
            if slot.is_some_and(|id| (id.0 as usize) >= cp.levels) {
                *slot = None;
            }
        }
        self.offsets = cp.offsets;
        self.args.truncate(cp.args);
    }

    /// Atomically check and publish a sequence of declarations in order,
    /// rewinding all entries and inputs back to `cp` if any item fails.
    pub fn add_batch(
        &mut self,
        cp: Checkpoint,
        items: &[check::BatchDecl<'_>],
    ) -> std::result::Result<Vec<std::ops::Range<u32>>, (usize, Error)> {
        self.validate_checkpoint(&cp).map_err(|e| (0, e))?;
        let base_prefix = self.prefix.len();
        let pre_batch_nodes = self.nodes.len();
        let pre_batch_levels = self.levels.len();
        let saved_undo = self.undo.take();
        self.checkpoint = None;
        let mut ranges = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            let res = match *item {
                check::BatchDecl::Term { params, decl, fuel } => {
                    self.add(params, decl, fuel).map(|id| id..id + 1)
                }
                check::BatchDecl::Ind { block, fuel } => self.add_ind(block, fuel),
                check::BatchDecl::Coind { block, fuel } => self.add_coind(block, fuel),
            };
            match res {
                Ok(r) => ranges.push(r),
                Err(e) => {
                    self.rollback_batch(cp, base_prefix, pre_batch_nodes, pre_batch_levels, saved_undo);
                    return Err((idx, e));
                }
            }
        }
        self.checkpoint = None;
        self.undo = None;
        Ok(ranges)
    }

    /// Check a sequence of declarations in order, always rewinding all entries
    /// and inputs back to `cp` on both success and failure.
    pub fn check_batch(
        &mut self,
        cp: Checkpoint,
        items: &[check::BatchDecl<'_>],
    ) -> std::result::Result<(), (usize, Error)> {
        self.validate_checkpoint(&cp).map_err(|e| (0, e))?;
        let base_prefix = self.prefix.len();
        let pre_batch_nodes = self.nodes.len();
        let pre_batch_levels = self.levels.len();
        let saved_undo = self.undo.take();
        self.checkpoint = None;
        let mut err = None;
        for (idx, item) in items.iter().enumerate() {
            let res = match *item {
                check::BatchDecl::Term { params, decl, fuel } => {
                    self.add(params, decl, fuel).map(drop)
                }
                check::BatchDecl::Ind { block, fuel } => self.add_ind(block, fuel).map(drop),
                check::BatchDecl::Coind { block, fuel } => self.add_coind(block, fuel).map(drop),
            };
            if let Err(e) = res {
                err = Some((idx, e));
                break;
            }
        }
        self.rollback_batch(cp, base_prefix, pre_batch_nodes, pre_batch_levels, saved_undo);
        match err {
            Some(e) => Err(e),
            None => Ok(()),
        }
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
