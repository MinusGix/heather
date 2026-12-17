//! Positional replay identities for a single exact original. The full bundle
//! checksums the index and the index trailer selects that exact bundle.
//! This is never a relocation table for a different order or edited world.
use super::*;

// The kernel input is fixed by the original records. Also check the live
// registration inputs to Merkle hashing, including the erased call contract.
fn registration(elab: &Elaborator, pos: usize) -> Hash {
    let mut h = Sha256::new();
    h.update(&[elab.is_assumption_at(pos) as u8, elab.interface_module_at(pos).is_some() as u8]);
    if let Some(key) = elab.global_key_at(pos) {
        h.update(&(key.len() as u64).to_le_bytes());
        h.update(key.as_bytes());
        h.update(&elab.decl_call_signature(key));
    }
    h.finish()
}

pub(super) fn encode(
    image: &[u8], records: &[DeclRecord], elab: &Elaborator, index: &PsiHashIndex,
) -> Option<Vec<u8>> {
    // Include the image length and the trailing full-bundle checksum.
    if image.len() > MAX_PROOF_INDEX - 8 - 32 { return None; }
    let mut next = records.first()?.base_psi_len;
    for rec in records {
        if rec.base_psi_len != next { return None; }
        for binding in &rec.extension {
            if elab.psi().bindings.get(next)? != binding { return None; }
            next += 1;
        }
    }
    if next != elab.psi().bindings.len() || next != index.replay_hashes.len() { return None; }

    let mut out = Vec::new();
    put_bytes(&mut out, image);
    for (pos, id) in index.replay_hashes.iter().enumerate() {
        // As in find_counterpart, named dependencies must pick the first
        // matching binding. Anonymous duplicates prefer their own position.
        if let Some(key) = elab.global_key_at(pos) {
            for (map, hash) in [(&index.by_key_and_hash, id.full), (&index.by_key_and_opaque_hash, id.opaque)] {
                if let Some(hash) = hash && map.get(&(key.to_owned(), hash)) != Some(&pos) {
                    return None;
                }
            }
        }
        if id.anonymous != elab.global_key_at(pos).is_none() { return None; }
        out.extend_from_slice(&registration(elab, pos));
        out.push(id.anonymous as u8);
        for hash in [id.full, id.opaque] {
            out.push(hash.is_some() as u8);
            if let Some(bytes) = hash { out.extend_from_slice(&bytes); }
        }
        if out.len() + 32 > MAX_PROOF_INDEX { return None; }
    }
    Some(out)
}

pub(super) struct Positions {
    pub(super) hashes: Vec<ReplayIdentity>,
    registrations: Vec<Hash>,
    verified: usize,
}

fn read_hash(r: &mut Reader<'_>) -> Option<Option<Hash>> {
    match r.take(1)? {
        [0] => Some(None),
        [1] => Some(Some(r.take(32)?.try_into().ok()?)),
        _ => None,
    }
}

pub(super) fn decode<'a>(
    bytes: &'a [u8], records: &[DeclRecord], initial: &Elaborator, bindings: &mut PsiHashIndex,
) -> Option<(&'a [u8], Positions)> {
    let mut r = Reader(bytes);
    let image = r.bytes()?;
    let base = records.first()?.base_psi_len;
    if initial.psi().bindings.len() != base { return None; }
    bindings.sync(initial);
    let last = records.last()?;
    let n = last.base_psi_len.checked_add(last.extension.len())?;
    // At minimum each slot carries a registration and three tags.
    if n < base || n > r.0.len() / 35 { return None; }
    let mut hashes = Vec::with_capacity(n.min(4096));
    let mut registrations = Vec::with_capacity(n.min(4096));
    for pos in 0..n {
        registrations.push(r.take(32)?.try_into().ok()?);
        let anonymous = match r.take(1)? { [0] => false, [1] => true, _ => return None };
        let id = ReplayIdentity { anonymous, full: read_hash(&mut r)?, opaque: read_hash(&mut r)? };
        // The prefix isn't supplied by these records. Compare both live
        // identities even if this particular proof observes just one.
        if pos < base && (id.full.is_none() || id.opaque.is_none() || id != bindings.replay_hashes[pos]) {
            return None;
        }
        hashes.push(id);
    }
    r.0.is_empty().then_some((image, Positions { hashes, registrations, verified: 0 }))
}

impl Positions {
    pub(super) fn validate(&mut self, live: &Elaborator, rec: &DeclRecord, slots: &[DepSlot]) -> bool {
        let end = live.psi().bindings.len();
        if end != rec.base_psi_len || end < self.verified || end > self.hashes.len() { return false; }
        // Every preceding extension was installed in order through the
        // regular kernel gate. Check each new registration just once.
        for pos in self.verified..end {
            if self.registrations[pos] != registration(live, pos) { return false; }
        }
        self.verified = end;
        slots.iter().all(|s| {
            let pos = s.old_abs;
            pos < end && s.global_key.as_deref() == live.global_key_at(pos)
                && s.observe_body == observes_body(rec, live, pos)
                && self.hashes[pos].anonymous == s.global_key.is_none()
                && self.hashes[pos].observed(s.observe_body) == Some(s.hash)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn original_positions_require_the_live_prefix_and_exact_slot_contract() {
        let prefix = |body| {
            let mut e = Elaborator::with_prelude().unwrap();
            let src = format!("interface fn seed(x: Nat) -> Nat {{ {body} }}");
            e.elab_modules_on_demand(&[("dep", &src, LintProfile::Default)], &[0], None, false).unwrap();
            e
        };
        let initial = prefix("Succ(x)");
        let mut elab = initial.clone();
        let src = "import dep;\nfn get(y: Nat) -> Nat { seed(y) }";
        let outcome = elab.elab_modules_on_demand(&[("client", src, LintProfile::Default)], &[0], None, true).unwrap();
        let records = &outcome.records;
        let mut index = PsiHashIndex::new();
        index.sync(&elab);
        let bytes = encode(b"plan", records, &elab, &index).unwrap();
        let load = |data, e: &Elaborator| decode(data, records, e, &mut PsiHashIndex::new()).map(|(_, p)| p);
        assert!(load(&bytes, &prefix("Succ(Succ(x))")).is_none());
        assert!(load(&bytes[..bytes.len() - 1], &initial).is_none());
        let mut ids = load(&bytes, &initial).unwrap();
        let rec = records.iter().find(|r| r.item_name == "get").unwrap();
        let slots = compute_dep_slots_one(rec, &elab, &index).unwrap();
        assert!(ids.validate(&initial, rec, &slots));
        let i = slots.iter().position(|s| s.global_key.as_deref() == Some("dep::seed")).unwrap();
        let pos = slots[i].old_abs;
        assert!(!slots[i].observe_body);
        assert_ne!(ids.hashes[pos].full, ids.hashes[pos].opaque);
        for change in 0..4 {
            let mut wrong = slots.clone();
            match change {
                0 => wrong[i].hash[0] ^= 1,
                1 => wrong[i].global_key = None,
                2 => wrong[i].old_abs = rec.base_psi_len,
                _ => {
                    wrong[i].observe_body = true;
                    wrong[i].hash = ids.hashes[pos].full.unwrap();
                }
            }
            assert!(!ids.validate(&initial, rec, &wrong));
        }
        ids.hashes[pos].opaque = None;
        assert!(!ids.validate(&initial, rec, &slots));
        let mut ids = load(&bytes, &initial).unwrap();
        ids.registrations[pos][0] ^= 1;
        assert!(!ids.validate(&initial, rec, &slots));
    }
}
