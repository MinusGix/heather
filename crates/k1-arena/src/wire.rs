//! Little-endian snapshot of one whole arena, including unreachable nodes.
//! K1A1, root, four counts, then offsets, levels, arguments, nodes.
//! Explicit word copies avoid unsafe casts and alignment requirements.
use super::*;

fn row<const N: usize>(bytes: &mut &[u8]) -> [u32; N] {
    std::array::from_fn(|_| {
        let (x, tail) = bytes.split_at(4);
        *bytes = tail;
        u32::from_le_bytes(x.try_into().unwrap())
    })
}

impl Arena {
    pub fn encode(&self, root: ExprId) -> Result<Vec<u8>> {
        self.validate_ids(&[root])?;
        let mut out = b"K1A1".to_vec();
        out.reserve(
            20 + 16 * (self.offsets as usize + self.levels.len())
                + 4 * self.args.len()
                + 24 * self.nodes.len(),
        );
        let mut write = |x: u32| out.extend(x.to_le_bytes());
        for x in [
            root.0,
            self.offsets,
            self.levels.len() as u32,
            self.args.len() as u32,
            self.nodes.len() as u32,
        ] {
            write(x);
        }
        for l in &self.levels {
            for &(p, k) in l.offsets() {
                [u32::from(p), 0, k as u32, (k >> 32) as u32]
                    .into_iter()
                    .for_each(&mut write);
            }
        }
        let mut start = 0;
        for l in &self.levels {
            let n = l.offsets().len() as u32;
            [l.floor() as u32, (l.floor() >> 32) as u32, start, n]
                .into_iter()
                .for_each(&mut write);
            start += n;
        }
        self.args.iter().copied().for_each(&mut write);
        for n in &self.nodes {
            write(n.tag as u32);
            write(n.loose_bvars);
            n.operands.into_iter().for_each(&mut write);
        }
        Ok(out)
    }
    /// Preserve IDs, including duplicates. Recompute hashes and verify
    /// loose bounds before returning a non-interning arena.
    pub fn decode(bytes: &[u8]) -> Option<(Self, ExprId)> {
        Self::decode_metered(bytes, &mut Fuel::new(u64::MAX)).ok()
    }

    /// Charge one unit per wire word before allocating any tables.
    /// Offsets and arguments are contiguous, and level merging has at most 16 passes.
    pub fn decode_metered(bytes: &[u8], fuel: &mut Fuel) -> Result<(Self, ExprId)> {
        fuel.charge(bytes.len().div_ceil(4))?;
        Self::decode_snapshot(bytes).ok_or(Error::Wire)
    }

    fn decode_snapshot(mut bytes: &[u8]) -> Option<(Self, ExprId)> {
        if bytes.len() < 24 || &bytes[..4] != b"K1A1" {
            return None;
        }
        bytes = &bytes[4..];
        let [root, o, l, a, n] = row(&mut bytes);
        let size = 16 * (o as u64 + l as u64) + 4 * a as u64 + 24 * n as u64;
        if root >= n || bytes.len() as u64 != size {
            return None;
        }
        let mut db = Self::default();
        let offsets: Vec<Row> = (0..o).map(|_| row(&mut bytes)).collect();
        for i in 0..l {
            let [lo, hi, start, len] = row(&mut bytes);
            let floor = wide(lo, hi);
            let rows = offsets.get(start as usize..start.checked_add(len)? as usize)?;
            if start != db.offsets
                || rows
                    .iter()
                    .any(|&[p, pad, x, y]| p > 65535 || pad != 0 || wide(x, y) > floor)
                || rows.windows(2).any(|w| w[0][0] >= w[1][0])
                || db.intern_level(&decode_level(rows, floor)?).ok()?.0 != i
            {
                return None;
            }
        }
        if db.offsets != o {
            return None;
        }
        let args: Vec<_> = (0..a).map(|_| row::<1>(&mut bytes)[0]).collect();
        db.nodes.reserve_exact(n as usize);
        db.hashes.reserve_exact(n as usize);
        for i in 0..n {
            let [t, loose] = row(&mut bytes);
            let tag = *Tag::ALL.get(t as usize)?;
            let data = row(&mut bytes);
            let [x, y, z, _] = data;
            let mut ls = &[][..];
            let used = match tag {
                Var if x < u32::MAX => 1,
                Const if y == db.args.len() as u32 => {
                    ls = args.get(y as usize..y.checked_add(z)? as usize)?;
                    if ls.iter().any(|&x| x >= l) { return None; }
                    3
                }
                NatBig if x == 0 && y == db.args.len() as u32 && z > 2 => {
                    ls = args.get(y as usize..y.checked_add(z)? as usize)?;
                    if ls.last() == Some(&0) { return None; }
                    3
                }
                Sort | Unit | Triv | Empty | SEmpty if x < l => 1,
                NatLit => 2,
                Var | Const | NatBig | Sort | Unit | Triv | Empty | SEmpty => return None,
                _ => tag.arity(),
            };
            if data[used..].iter().any(|&v| v != 0) || data[..tag.arity()].iter().any(|&v| v >= i) {
                return None;
            }
            let id = db.push(tag, data, ls).ok()?;
            if db.node(id).loose_bvars != loose {
                return None;
            }
        }
        (db.args.len() as u32 == a).then_some((db, ExprId(root)))
    }
}

// K1 exposes only binary max. Merge validated, distinct u16 keys in
// balanced batches once on decode (at most 16 passes over any offset).
pub(super) fn decode_level(rows: &[Row], floor: u64) -> Option<k1::LevelExpr> {
    use k1::LevelExpr as L;
    match rows {
        [] => Some(L::constant(floor)),
        &[[p, _, lo, hi]] => {
            Some(L::constant(floor).max(&L::param(p as u16).add(wide(lo, hi)).ok()?))
        }
        _ => {
            let (a, b) = rows.split_at(rows.len() / 2);
            Some(decode_level(a, floor)?.max(&decode_level(b, 0)?))
        }
    }
}
