//! Direct K1 v2 declaration wire encoding from `k1_arena::Arena` (`ExprId`s),
//! avoiding intermediate `Arc<k1::Node>` exports and hash-table remapping.
use super::*;
use check::{CoIndDecl, CtorDecl, FieldDecl, IndBlock, IndDecl};

const MAGIC: &[u8] = b"K1\0\x02";

/// One declaration in an [`Arena`] to emit into a K1 v2 wire buffer.
#[derive(Clone, Copy)]
pub enum WireDecl<'a> {
    Axiom {
        univ_params: u16,
        ty: ExprId,
    },
    Def {
        univ_params: u16,
        ty: ExprId,
        body: ExprId,
        reducible: bool,
    },
    Ind(&'a IndBlock),
    CoInd(&'a CoIndDecl),
}

/// Reusable encoder that serializes [`Arena`] declarations directly to K1 v2
/// wire bytes (`K1\0\x02`) with optional on-the-fly `Const` slot remapping.
#[derive(Default)]
pub struct WireV2Encoder {
    /// Per-`ExprId` stamp: `(epoch, wire_id, depth)`.
    places: Vec<(u32, u32, u32)>,
    epoch: u32,
    nodes: Vec<u8>,
    data: Vec<u8>,
    scratch: Vec<u8>,
    count: u32,
    /// Dedup table `(hash, start, len, id)` used only when `!db.is_interned() || !injective`.
    table: Vec<(u64, u32, u32, u32)>,
    stack: Vec<ExprId>,
}

impl WireV2Encoder {
    pub fn new() -> Self {
        Self::default()
    }

    fn reset(&mut self, node_len: usize, dedup: bool) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.places.fill((0, 0, 0));
            self.epoch = 1;
        }
        if self.places.len() < node_len {
            self.places.resize(node_len, (0, 0, 0));
        }
        self.nodes.clear();
        self.data.clear();
        self.scratch.clear();
        self.count = 0;
        self.stack.clear();
        if dedup {
            self.table.clear();
        }
    }

    #[inline]
    fn get_place(&self, e: ExprId) -> Option<(u32, u32)> {
        let (ep, id, depth) = self.places[e.0 as usize];
        (ep == self.epoch).then_some((id, depth))
    }

    fn write_level(dst: &mut Vec<u8>, l: &k1::LevelExpr) {
        dst.extend_from_slice(&l.floor().to_le_bytes());
        let offsets = l.offsets();
        dst.extend_from_slice(&(offsets.len() as u32).to_le_bytes());
        for &(p, k) in offsets {
            dst.extend_from_slice(&p.to_le_bytes());
            dst.extend_from_slice(&k.to_le_bytes());
        }
    }

    fn intern_scratch(&mut self) -> Result<u32> {
        let bytes = &self.scratch;
        let hash = bytes.iter().fold(0xcbf29ce484222325u64, |h, &b| {
            (h ^ u64::from(b)).wrapping_mul(0x100000001b3)
        });
        if (self.count as usize + 1) * 4 >= self.table.len() * 3 {
            let cap = (self.table.len() * 2).max(64);
            let mut next = vec![(0u64, 0u32, 0u32, 0u32); cap];
            let mask = cap - 1;
            for entry in self.table.drain(..) {
                if entry.2 == 0 {
                    continue;
                }
                let mut idx = entry.0 as usize & mask;
                while next[idx].2 != 0 {
                    idx = (idx + 1) & mask;
                }
                next[idx] = entry;
            }
            self.table = next;
        }
        let mask = self.table.len() - 1;
        let mut idx = hash as usize & mask;
        loop {
            let (h, start, len, id) = self.table[idx];
            if len == 0 {
                let id = self.count;
                self.count = self.count.checked_add(1).ok_or(Error::Wire)?;
                let start = u32::try_from(self.nodes.len()).map_err(|_| Error::Wire)?;
                let len = u32::try_from(bytes.len()).map_err(|_| Error::Wire)?;
                self.nodes.extend_from_slice(bytes);
                self.table[idx] = (hash, start, len, id);
                return Ok(id);
            }
            if h == hash
                && len as usize == bytes.len()
                && &self.nodes[start as usize..(start + len) as usize] == bytes.as_slice()
            {
                return Ok(id);
            }
            idx = (idx + 1) & mask;
        }
    }

    fn emit_node_bytes(
        dst: &mut Vec<u8>,
        db: &Arena,
        node: Node,
        child_ids: &[u32; 4],
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<()> {
        dst.push(node.tag as u8);
        let [a, b, ..] = node.operands;
        match node.tag {
            Var => dst.extend_from_slice(&a.to_le_bytes()),
            Const => {
                let mapped = slot(a)?;
                dst.extend_from_slice(&mapped.to_le_bytes());
                let ls = db.arguments(node);
                dst.extend_from_slice(&(ls.len() as u32).to_le_bytes());
                for &lid in ls {
                    Self::write_level(dst, &db.levels[lid as usize]);
                }
            }
            Sort | Unit | Triv | Empty | SEmpty => {
                Self::write_level(dst, &db.levels[a as usize]);
            }
            Nat | Zero => {}
            NatLit => {
                dst.extend_from_slice(&wide(a, b).to_le_bytes());
            }
            NatBig => {
                let raw = db.arguments(node);
                let n_u64 = raw.len().div_ceil(2);
                dst.extend_from_slice(&(n_u64 as u32).to_le_bytes());
                for chunk in raw.chunks(2) {
                    let w = wide(chunk[0], chunk.get(1).copied().unwrap_or(0));
                    dst.extend_from_slice(&w.to_le_bytes());
                }
            }
            _ => {
                for &cid in &child_ids[..node.tag.arity()] {
                    dst.extend_from_slice(&cid.to_le_bytes());
                }
            }
        }
        Ok(())
    }

    fn emit_expr(
        &mut self,
        db: &Arena,
        root: ExprId,
        dedup: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<u32> {
        if root.0 as usize >= db.nodes.len() {
            return Err(Error::InvalidBlock);
        }
        if let Some((id, _)) = self.get_place(root) {
            return Ok(id);
        }
        let limit = k1::nesting::limit() as u32;
        self.stack.clear();
        self.stack.push(root);
        while let Some(&e) = self.stack.last() {
            if self.get_place(e).is_some() {
                self.stack.pop();
                continue;
            }
            let node = db.node(e);
            let arity = node.tag.arity();
            let before = self.stack.len();
            // Push children in reverse so leftmost child is processed first (matching k1::wire order).
            for &raw in node.operands[..arity].iter().rev() {
                let child = ExprId(raw);
                if self.get_place(child).is_none() {
                    self.stack.push(child);
                }
            }
            if self.stack.len() != before {
                continue;
            }
            self.stack.pop();
            let mut child_ids = [0u32; 4];
            let mut depth = 1u32;
            for i in 0..arity {
                let (cid, cd) = self.get_place(ExprId(node.operands[i])).unwrap();
                child_ids[i] = cid;
                depth = depth.max(cd + 1);
            }
            if depth > limit {
                return Err(Error::Depth);
            }
            let wire_id = if dedup {
                self.scratch.clear();
                Self::emit_node_bytes(&mut self.scratch, db, node, &child_ids, slot)?;
                self.intern_scratch()?
            } else {
                let id = self.count;
                self.count = self.count.checked_add(1).ok_or(Error::Wire)?;
                Self::emit_node_bytes(&mut self.nodes, db, node, &child_ids, slot)?;
                id
            };
            self.places[e.0 as usize] = (self.epoch, wire_id, depth);
        }
        Ok(self.get_place(root).unwrap().0)
    }

    fn emit_expr_list(
        &mut self,
        db: &Arena,
        xs: &[ExprId],
        dedup: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<()> {
        let len = u32::try_from(xs.len()).map_err(|_| Error::Wire)?;
        self.data.extend_from_slice(&len.to_le_bytes());
        for &e in xs {
            let id = self.emit_expr(db, e, dedup, slot)?;
            self.data.extend_from_slice(&id.to_le_bytes());
        }
        Ok(())
    }

    fn emit_fields(
        &mut self,
        db: &Arena,
        fields: &[FieldDecl],
        dedup: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<()> {
        let len = u32::try_from(fields.len()).map_err(|_| Error::Wire)?;
        self.data.extend_from_slice(&len.to_le_bytes());
        for f in fields {
            match f {
                FieldDecl::Plain(t) => {
                    self.data.push(0);
                    let id = self.emit_expr(db, *t, dedup, slot)?;
                    self.data.extend_from_slice(&id.to_le_bytes());
                }
                FieldDecl::Rec {
                    member,
                    tele,
                    indices,
                } => {
                    self.data.push(1);
                    self.data.extend_from_slice(&member.to_le_bytes());
                    self.emit_expr_list(db, tele, dedup, slot)?;
                    self.emit_expr_list(db, indices, dedup, slot)?;
                }
            }
        }
        Ok(())
    }

    fn emit_ind(
        &mut self,
        db: &Arena,
        b: &IndBlock,
        dedup: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<()> {
        self.data.push(2);
        self.data.extend_from_slice(&b.univ_params.to_le_bytes());
        self.data.push(u8::from(b.eta));
        self.emit_expr_list(db, &b.params, dedup, slot)?;
        let mlen = u32::try_from(b.members.len()).map_err(|_| Error::Wire)?;
        self.data.extend_from_slice(&mlen.to_le_bytes());
        for IndDecl {
            indices,
            sort,
            ctors,
        } in &b.members
        {
            self.emit_expr_list(db, indices, dedup, slot)?;
            Self::write_level(&mut self.data, sort);
            let clen = u32::try_from(ctors.len()).map_err(|_| Error::Wire)?;
            self.data.extend_from_slice(&clen.to_le_bytes());
            for CtorDecl {
                fields,
                result_indices,
            } in ctors
            {
                self.emit_fields(db, fields, dedup, slot)?;
                self.emit_expr_list(db, result_indices, dedup, slot)?;
            }
        }
        Ok(())
    }

    fn emit_coind(
        &mut self,
        db: &Arena,
        b: &CoIndDecl,
        dedup: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<()> {
        self.data.push(3);
        self.data.extend_from_slice(&b.univ_params.to_le_bytes());
        self.emit_expr_list(db, &b.params, dedup, slot)?;
        self.emit_expr_list(db, &b.indices, dedup, slot)?;
        Self::write_level(&mut self.data, &b.sort);
        self.emit_fields(db, &b.fields, dedup, slot)
    }

    /// Encode `decls` directly from `db` into K1 v2 wire bytes, remapping `Const`
    /// IDs through `slot`. When `injective` is true and `db` has interning
    /// enabled, skips per-node dedup hashing because arena `ExprId`s are already unique.
    pub fn encode_into(
        &mut self,
        db: &Arena,
        decls: &[WireDecl<'_>],
        injective: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
        out: &mut Vec<u8>,
    ) -> Result<()> {
        let dedup = db.intern.is_none() || !injective;
        self.reset(db.nodes.len(), dedup);
        let dlen = u32::try_from(decls.len()).map_err(|_| Error::Wire)?;
        self.data.extend_from_slice(&dlen.to_le_bytes());
        for d in decls {
            match *d {
                WireDecl::Axiom { univ_params, ty } => {
                    self.data.push(0);
                    self.data.extend_from_slice(&univ_params.to_le_bytes());
                    let tid = self.emit_expr(db, ty, dedup, slot)?;
                    self.data.extend_from_slice(&tid.to_le_bytes());
                }
                WireDecl::Def {
                    univ_params,
                    ty,
                    body,
                    reducible,
                } => {
                    self.data.push(1);
                    self.data.extend_from_slice(&univ_params.to_le_bytes());
                    let tid = self.emit_expr(db, ty, dedup, slot)?;
                    self.data.extend_from_slice(&tid.to_le_bytes());
                    let bid = self.emit_expr(db, body, dedup, slot)?;
                    self.data.extend_from_slice(&bid.to_le_bytes());
                    self.data.push(u8::from(reducible));
                }
                WireDecl::Ind(b) => self.emit_ind(db, b, dedup, slot)?,
                WireDecl::CoInd(b) => self.emit_coind(db, b, dedup, slot)?,
            }
        }
        out.reserve(MAGIC.len() + 4 + self.nodes.len() + self.data.len());
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.count.to_le_bytes());
        out.extend_from_slice(&self.nodes);
        out.extend_from_slice(&self.data);
        Ok(())
    }

    pub fn encode(
        &mut self,
        db: &Arena,
        decls: &[WireDecl<'_>],
        injective: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
    ) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        self.encode_into(db, decls, injective, slot, &mut out)?;
        Ok(out)
    }

    /// Encode a single `Def` (or `Theorem`) and its `Axiom` signature in one
    /// pass without re-walking `ty`. Appends the `Axiom` wire bytes to `sig_out`
    /// and returns the `Def` wire bytes.
    #[allow(clippy::too_many_arguments)]
    pub fn encode_def_and_sig(
        &mut self,
        db: &Arena,
        univ_params: u16,
        ty: ExprId,
        body: ExprId,
        reducible: bool,
        injective: bool,
        slot: &mut dyn FnMut(u32) -> Result<u32>,
        sig_out: &mut Vec<u8>,
    ) -> Result<Vec<u8>> {
        let dedup = db.intern.is_none() || !injective;
        self.reset(db.nodes.len(), dedup);
        let tid = self.emit_expr(db, ty, dedup, slot)?;
        let sig_start = sig_out.len();
        sig_out.reserve(MAGIC.len() + 4 + self.nodes.len() + 11);
        sig_out.extend_from_slice(MAGIC);
        sig_out.extend_from_slice(&self.count.to_le_bytes());
        sig_out.extend_from_slice(&self.nodes);
        sig_out.extend_from_slice(&1u32.to_le_bytes());
        sig_out.push(0);
        sig_out.extend_from_slice(&univ_params.to_le_bytes());
        sig_out.extend_from_slice(&tid.to_le_bytes());

        let bid = match self.emit_expr(db, body, dedup, slot) {
            Ok(id) => id,
            Err(e) => {
                sig_out.truncate(sig_start);
                return Err(e);
            }
        };
        let mut stored = Vec::with_capacity(MAGIC.len() + 4 + self.nodes.len() + 16);
        stored.extend_from_slice(MAGIC);
        stored.extend_from_slice(&self.count.to_le_bytes());
        stored.extend_from_slice(&self.nodes);
        stored.extend_from_slice(&1u32.to_le_bytes());
        stored.push(1);
        stored.extend_from_slice(&univ_params.to_le_bytes());
        stored.extend_from_slice(&tid.to_le_bytes());
        stored.extend_from_slice(&bid.to_le_bytes());
        stored.push(u8::from(reducible));
        Ok(stored)
    }
}

/// Patch every `Node::Const` slot ID inside an already-encoded K1 v2 wire buffer
/// in place without decoding or allocating an AST.
pub fn remap_wire_v2_slots(
    bytes: &mut [u8],
    slot: &mut dyn FnMut(u32) -> Result<u32>,
) -> Result<()> {
    fn skip_level(bytes: &[u8], pos: &mut usize) -> Result<()> {
        *pos = pos.checked_add(8).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
        let n_bytes: [u8; 4] = bytes
            .get(*pos..*pos + 4)
            .ok_or(Error::Wire)?
            .try_into()
            .unwrap();
        *pos += 4;
        let n = u32::from_le_bytes(n_bytes) as usize;
        let skip = n.checked_mul(10).ok_or(Error::Wire)?;
        *pos = pos.checked_add(skip).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
        Ok(())
    }
    if bytes.get(..4) != Some(MAGIC) {
        return Err(Error::Wire);
    }
    let count_bytes: [u8; 4] = bytes.get(4..8).ok_or(Error::Wire)?.try_into().unwrap();
    let count = u32::from_le_bytes(count_bytes);
    let mut pos = 8usize;
    for _ in 0..count {
        let tag = *bytes.get(pos).ok_or(Error::Wire)?;
        pos += 1;
        match tag {
            25 | 26 => {}
            0 | 8 | 9 | 21 | 24 | 27 => {
                pos = pos.checked_add(4).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
            }
            3 | 4 | 5 | 6 | 13 | 15 | 18 | 20 | 22 | 28 => {
                pos = pos.checked_add(8).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
            }
            7 | 14 | 16 | 17 | 23 => {
                pos = pos.checked_add(12).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
            }
            29 => {
                pos = pos.checked_add(16).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
            }
            2 | 10 | 11 | 12 | 19 => skip_level(bytes, &mut pos)?,
            1 => {
                let raw: [u8; 4] = bytes
                    .get(pos..pos + 4)
                    .ok_or(Error::Wire)?
                    .try_into()
                    .unwrap();
                let mapped = slot(u32::from_le_bytes(raw))?;
                bytes[pos..pos + 4].copy_from_slice(&mapped.to_le_bytes());
                pos += 4;
                let n_raw: [u8; 4] = bytes
                    .get(pos..pos + 4)
                    .ok_or(Error::Wire)?
                    .try_into()
                    .unwrap();
                pos += 4;
                let n = u32::from_le_bytes(n_raw);
                for _ in 0..n {
                    skip_level(bytes, &mut pos)?;
                }
            }
            30 => {
                let n_raw: [u8; 4] = bytes
                    .get(pos..pos + 4)
                    .ok_or(Error::Wire)?
                    .try_into()
                    .unwrap();
                pos += 4;
                let n = u32::from_le_bytes(n_raw) as usize;
                let skip = n.checked_mul(8).ok_or(Error::Wire)?;
                pos = pos.checked_add(skip).filter(|&p| p <= bytes.len()).ok_or(Error::Wire)?;
            }
            _ => return Err(Error::Wire),
        }
    }
    Ok(())
}

/// Validate a single-`Axiom` K1 v2 wire signature buffer and extract its
/// `univ_params` without allocating an AST or `Arc<k1::Node>` tree.
pub fn parse_axiom_wire_arity(bytes: &[u8]) -> Result<u16> {
    fn check_level(bytes: &mut &[u8], offsets: &mut u32) -> Result<()> {
        let floor = u64::from_le_bytes(bytes.split_off(..8).ok_or(Error::Wire)?.try_into().unwrap());
        let n = u32::from_le_bytes(bytes.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
        *offsets = offsets.checked_sub(n).ok_or(Error::Wire)?;
        let mut last = None;
        for _ in 0..n {
            let p = u16::from_le_bytes(bytes.split_off(..2).ok_or(Error::Wire)?.try_into().unwrap());
            let k = u64::from_le_bytes(bytes.split_off(..8).ok_or(Error::Wire)?.try_into().unwrap());
            if p == u16::MAX || k > floor || last.is_some_and(|prev| prev >= p) {
                return Err(Error::Level);
            }
            last = Some(p);
        }
        Ok(())
    }
    let mut data = bytes.strip_prefix(MAGIC).ok_or(Error::Wire)?;
    let limits = k1::wire::Limits::default();
    let count = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
    if count > limits.nodes {
        return Err(Error::Wire);
    }
    let mut elements = limits.elements;
    let mut offsets = limits.offsets;
    let limit = k1::nesting::limit() as u32;
    let mut depths: Vec<u32> = Vec::with_capacity((count as usize).min(256));
    for i in 0..count {
        let tag = *data.split_off_first().ok_or(Error::Wire)?;
        let mut depth = 1u32;
        match tag {
            25 | 26 => {}
            0 => {
                data.split_off(..4).ok_or(Error::Wire)?;
            }
            8 | 9 | 21 | 24 | 27 => {
                let c = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                if c >= i { return Err(Error::Wire); }
                depth = depths[c as usize] + 1;
            }
            3 | 4 | 5 | 6 | 13 | 15 | 18 | 20 | 22 => {
                for _ in 0..2 {
                    let c = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                    if c >= i { return Err(Error::Wire); }
                    depth = depth.max(depths[c as usize] + 1);
                }
            }
            28 => {
                data.split_off(..8).ok_or(Error::Wire)?;
            }
            7 | 14 | 16 | 17 | 23 => {
                for _ in 0..3 {
                    let c = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                    if c >= i { return Err(Error::Wire); }
                    depth = depth.max(depths[c as usize] + 1);
                }
            }
            29 => {
                for _ in 0..4 {
                    let c = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                    if c >= i { return Err(Error::Wire); }
                    depth = depth.max(depths[c as usize] + 1);
                }
            }
            2 | 10 | 11 | 12 | 19 => check_level(&mut data, &mut offsets)?,
            1 => {
                data.split_off(..4).ok_or(Error::Wire)?;
                let n = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                elements = elements.checked_sub(n).ok_or(Error::Wire)?;
                for _ in 0..n {
                    check_level(&mut data, &mut offsets)?;
                }
            }
            30 => {
                let n = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
                elements = elements.checked_sub(n).ok_or(Error::Wire)?;
                if n < 2 { return Err(Error::Wire); }
                let raw = data.split_off(..(n as usize) * 8).ok_or(Error::Wire)?;
                let last = u64::from_le_bytes(raw[raw.len() - 8..].try_into().unwrap());
                if last == 0 { return Err(Error::Wire); }
            }
            _ => return Err(Error::Wire),
        }
        if depth > limit {
            return Err(Error::Wire);
        }
        depths.push(depth);
    }
    let decl_count = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
    if decl_count != 1 {
        return Err(Error::Wire);
    }
    let kind = *data.split_off_first().ok_or(Error::Wire)?;
    if kind != 0 {
        return Err(Error::Wire);
    }
    let univ_params = u16::from_le_bytes(data.split_off(..2).ok_or(Error::Wire)?.try_into().unwrap());
    let ty_id = u32::from_le_bytes(data.split_off(..4).ok_or(Error::Wire)?.try_into().unwrap());
    if ty_id >= count || !data.is_empty() {
        return Err(Error::Wire);
    }
    Ok(univ_params)
}

#[cfg(test)]
mod tests {
    use super::*;
    use k1::LevelExpr as L;

    #[test]
    fn direct_wire_v2_matches_k1_wire_across_all_tags_and_decls() {
        for intern in [true, false] {
            let mut db = Arena::new(intern);
            let l0 = db.intern_level(&L::zero()).unwrap();
            let l1 = db.intern_level(&L::param(0).succ().unwrap()).unwrap();
            let l2 = db
                .intern_level(&L::param(0).add(2).unwrap().max(&L::param(1).add(1).unwrap()))
                .unwrap();

            let mut exprs = Vec::new();
            for &tag in Tag::ALL {
                let id = match tag {
                    Var => db.var(3).unwrap(),
                    Const => db.constant(10, &[l0, l1, l2]).unwrap(),
                    NatLit => db.literal(0x1234_5678_9abc_def0).unwrap(),
                    NatBig => db.number(&[0xdead_beef, 0xcafe_babe, 1]).unwrap(),
                    Sort | Unit | Triv | Empty | SEmpty => db.at_level(tag, l2).unwrap(),
                    Nat | Zero => db.make(tag, &[]).unwrap(),
                    _ => {
                        let kids: Vec<_> = (0..tag.arity())
                            .map(|i| db.var(i as u32).unwrap())
                            .collect();
                        db.make(tag, &kids).unwrap()
                    }
                };
                exprs.push(id);
            }
            // Build a shared DAG referencing every tag.
            let mut acc = exprs[0];
            for &e in &exprs[1..] {
                let pair = db.make(App, &[acc, e]).unwrap();
                acc = db.make(App, &[pair, e]).unwrap();
            }
            let nat = db.make(Nat, &[]).unwrap();
            let ind = IndBlock {
                eta: true,
                univ_params: 2,
                params: vec![nat],
                members: vec![IndDecl {
                    indices: vec![acc],
                    sort: L::param(0).succ().unwrap(),
                    ctors: vec![CtorDecl {
                        fields: vec![
                            FieldDecl::Plain(nat),
                            FieldDecl::Rec {
                                member: 0,
                                tele: vec![nat],
                                indices: vec![exprs[0]],
                            },
                        ],
                        result_indices: vec![acc],
                    }],
                }],
            };
            let coind = CoIndDecl {
                univ_params: 1,
                params: vec![nat],
                indices: vec![exprs[1]],
                sort: L::zero(),
                fields: vec![FieldDecl::Plain(acc)],
            };

            let mut enc = WireV2Encoder::new();
            let mut place = |id: u32| Ok(id + 100);
            let bytes = enc
                .encode(
                    &db,
                    &[
                        WireDecl::Axiom { univ_params: 2, ty: acc },
                        WireDecl::Def { univ_params: 2, ty: nat, body: acc, reducible: true },
                        WireDecl::Def { univ_params: 0, ty: nat, body: acc, reducible: false },
                        WireDecl::Ind(&ind),
                        WireDecl::CoInd(&coind),
                    ],
                    true,
                    &mut place,
                )
                .unwrap();

            // Decode with k1::wire and compare against reference export+encode_remapped.
            let decoded = k1::wire::decode(&bytes).unwrap();
            assert_eq!(decoded.len(), 5);
            let ref_acc = db.export(acc).unwrap();
            let ref_nat = db.export(nat).unwrap();
            let ref_bytes = k1::wire::encode_remapped(
                &[k1::Decl::Axiom { univ_params: 2, ty: ref_acc.clone() }],
                &mut |id| Ok(id + 100),
            )
            .unwrap();
            let ref_decoded = k1::wire::decode(&ref_bytes).unwrap();
            assert_eq!(decoded[0], ref_decoded[0]);

            // Single axiom header parser matches arity.
            let ax_bytes = enc
                .encode(&db, &[WireDecl::Axiom { univ_params: 3, ty: acc }], true, &mut |id| Ok(id))
                .unwrap();
            assert_eq!(parse_axiom_wire_arity(&ax_bytes), Ok(3));

            // In-place slot remapper matches direct remapped encoding.
            let mut raw = enc
                .encode(
                    &db,
                    &[WireDecl::Def { univ_params: 2, ty: ref_nat_id(&db), body: acc, reducible: false }],
                    true,
                    &mut Ok,
                )
                .unwrap();
            remap_wire_v2_slots(&mut raw, &mut |id| Ok(id + 100)).unwrap();
            let direct = enc
                .encode(
                    &db,
                    &[WireDecl::Def { univ_params: 2, ty: nat, body: acc, reducible: false }],
                    true,
                    &mut |id| Ok(id + 100),
                )
                .unwrap();
            assert_eq!(k1::wire::decode(&raw).unwrap(), k1::wire::decode(&direct).unwrap());
            let _ = ref_nat;
        }
    }

    fn ref_nat_id(db: &Arena) -> ExprId {
        db.nodes
            .iter()
            .position(|n| n.tag == Nat)
            .map(|i| ExprId(i as u32))
            .unwrap()
    }

    #[test]
    fn direct_wire_v2_rejects_excessive_depth_and_handles_non_injective_remap() {
        let mut db = Arena::new(true);
        let c0 = db.constant(0, &[]).unwrap();
        let c1 = db.constant(1, &[]).unwrap();
        let pair = db.make(App, &[c0, c1]).unwrap();
        let mut enc = WireV2Encoder::new();
        // Non-injective remap collapses c0 and c1 into slot 7; dedup must still merge them cleanly.
        let bytes = enc
            .encode(&db, &[WireDecl::Axiom { univ_params: 0, ty: pair }], false, &mut |_| Ok(7))
            .unwrap();
        let dec = k1::wire::decode(&bytes).unwrap();
        let expected = k1::Node::App(
            k1::Node::Const(7, vec![]).expr(),
            k1::Node::Const(7, vec![]).expr(),
        )
        .expr();
        assert_eq!(dec, vec![k1::Decl::Axiom { univ_params: 0, ty: expected }]);

        // Exceeding k1::nesting::limit() returns Error::Depth.
        let mut deep = db.make(Zero, &[]).unwrap();
        for _ in 0..=k1::nesting::limit() {
            deep = db.make(Succ, &[deep]).unwrap();
        }
        assert_eq!(
            enc.encode(&db, &[WireDecl::Axiom { univ_params: 0, ty: deep }], true, &mut Ok),
            Err(Error::Depth)
        );
    }

    #[test]
    fn encode_def_and_sig_matches_separate_encodings() {
        let mut db = Arena::new(true);
        let u0 = db.intern_level(&k1::LevelExpr::param(0)).unwrap();
        let sort0 = db.at_level(Sort, u0).unwrap();
        let nat = db.make(Nat, &[]).unwrap();
        let c0 = db.constant(0, &[u0]).unwrap();
        let ty = db.make(Pi, &[sort0, nat]).unwrap();
        let v0 = db.var(0).unwrap();
        let app = db.make(App, &[c0, v0]).unwrap();
        let body = db.make(Lam, &[sort0, app]).unwrap();

        let mut enc = WireV2Encoder::new();
        for reducible in [true, false] {
            let expected_sig = enc
                .encode(&db, &[WireDecl::Axiom { univ_params: 1, ty }], true, &mut |id| Ok(id + 5))
                .unwrap();
            let expected_def = enc
                .encode(
                    &db,
                    &[WireDecl::Def { univ_params: 1, ty, body, reducible }],
                    true,
                    &mut |id| Ok(id + 5),
                )
                .unwrap();
            let mut combined_sig = vec![0xAA; 12];
            let combined_def = enc
                .encode_def_and_sig(
                    &db,
                    1,
                    ty,
                    body,
                    reducible,
                    true,
                    &mut |id| Ok(id + 5),
                    &mut combined_sig,
                )
                .unwrap();
            assert_eq!(&combined_sig[..12], &[0xAA; 12]);
            assert_eq!(&combined_sig[12..], expected_sig.as_slice());
            assert_eq!(combined_def, expected_def);
        }
    }
}
