//! A demand edit is an independently keyed snapshot over one full exact
//! bundle. No lookup follows another edit or consults a mutable module file.
//! Retained records refer to ordered ranges of the original target.
//! Scopes, aliases, upstream records and every replacement (including
//! earlier replacements) belong to the new snapshot. For an ordered proof
//! edit, an empty target denotes ordinals across the entire exact bundle.

use super::edit_runs::{self, Runs};
use super::{
    CyclicElabOutcome, DeclRecordCache, DepSlot, Hash, LoadedSccBundle, ModuleRecords,
    Reader, SccCacheKey, SemanticsIdentity, decode_bundle, encode_bundle, put_bytes, put_str, sha256,
};

pub(super) const MAGIC: &[u8; 8] = b"HTHEDT\0\x02";
pub(super) const MIN_RECORDS: usize = 16;

#[derive(Clone, Copy)]
pub(super) struct Base {
    pub key: SccCacheKey,
    pub checksum: Hash,
}

impl Base {
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.key.0);
        out.extend_from_slice(&self.checksum);
    }

    pub fn read(r: &mut Reader<'_>) -> Option<Self> {
        Some(Self {
            key: SccCacheKey(r.take(32)?.try_into().ok()?),
            checksum: r.take(32)?.try_into().ok()?,
        })
    }
}

pub(super) fn encode(
    cache: &DeclRecordCache,
    key: SccCacheKey,
    target: &str,
    store: &ModuleRecords,
    outcome: &CyclicElabOutcome,
    deps: &[Vec<DepSlot>],
) -> Option<Vec<u8>> {
    let base = store.base?;
    let n = store.base_len;
    if store.semantics != SemanticsIdentity::current() { return None; }
    encode_runs(cache, key, base, target, n, outcome, deps, |rec, dep| {
        (rec.module == target).then(|| store.base_reference(rec, dep))?
    })
}

pub(super) fn encode_proof(
    cache: &DeclRecordCache,
    key: SccCacheKey,
    edit: &super::ProofEdit,
    outcome: &CyclicElabOutcome,
    deps: &[Vec<DepSlot>],
    index: &super::PsiHashIndex,
) -> Option<Vec<u8>> {
    let full = &edit.bundle;
    encode_runs(cache, key, edit.base, "", full.records.len(), outcome, deps, |rec, dep| {
        proof_reference(full, rec, dep, index)
    })
}

fn proof_dependencies(old: &[DepSlot], new: &[DepSlot], index: &super::PsiHashIndex) -> bool {
    // A newly demanded helper can shift the rest of the snapshot. Exact
    // replay has no edit map. Reuse an anonymous slot only if normal
    // replay will pick precisely the position just checked. A fallback
    // to the first match in the full index also wins in the prefix,
    // since the new position already precedes this record.
    super::reusable_dependencies(old, new) && old.iter().zip(new).all(|(a, b)|
        a.global_key.is_some() || a.old_abs == b.old_abs
            || index.find_counterpart(a) == Some(b.old_abs))
}

pub(super) fn proof_reference(
    full: &LoadedSccBundle, rec: &super::DeclRecord, dep: &[DepSlot], index: &super::PsiHashIndex,
) -> Option<(usize, i64)> {
    let i = rec.replay_ordinal()?;
    let old = full.records.get(i)?;
    if old.module != rec.module || old.source != rec.source
        || !proof_dependencies(&full.dep_slots[i], dep, index)
    {
        return None;
    }
    Some((i, i64::try_from(rec.span_start).ok()? - i64::try_from(old.span_start).ok()?))
}

#[allow(clippy::too_many_arguments)]
fn encode_runs(
    cache: &DeclRecordCache,
    key: SccCacheKey,
    base: Base,
    target: &str,
    n: usize,
    outcome: &CyclicElabOutcome,
    deps: &[Vec<DepSlot>],
    reference: impl Fn(&super::DeclRecord, &[DepSlot]) -> Option<(usize, i64)>,
) -> Option<Vec<u8>> {
    let total = outcome.records.len();
    if base.key == key
        || n < MIN_RECORDS || total.abs_diff(n) > n / 4
        || total > cache.limits.max_sequence || outcome.replayed_items < total - n / 4
    {
        return None;
    }
    let mut runs = Runs::default();
    let mut records = Vec::new();
    let mut slots = Vec::new();
    for (rec, dep) in outcome.records.iter().zip(deps) {
        if let Some((ordinal, shift)) = reference(rec, dep) {
            runs.copy(ordinal, shift)?;
        } else {
            if records.len() >= n / 4 {
                return None;
            }
            records.push(rec.clone());
            slots.push(dep.clone());
            runs.inline();
        }
    }
    let inline = encode_bundle(
        SemanticsIdentity::current(), &outcome.scopes, &outcome.reexport_aliases, &outcome.warnings,
        &records, &slots, None, cache.limits,
    )?;
    finish(cache, key, base, target, n, total, runs, inline)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish(
    cache: &DeclRecordCache, key: SccCacheKey, base: Base, target: &str,
    n: usize, total: usize, runs: Runs, inline: Vec<u8>,
) -> Option<Vec<u8>> {
    if base.key == key { return None; }
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    base.write(&mut out);
    put_str(&mut out, target);
    out.extend_from_slice(&(total as u64).to_le_bytes());
    put_bytes(&mut out, &runs.finish(n)?);
    let size = out.len() + inline.len() + 32;
    let base_len = usize::try_from(cache.exact_path(base.key).metadata().ok()?.len()).ok()?;
    // Bound the combined read and keep a full snapshot if the edit
    // would barely save space. Never overwrite a full base with an edit.
    if size >= base_len / 2 || size > cache.limits.max_bytes.checked_sub(base_len)?
        || cache.exact_path(key).exists()
    {
        return None;
    }
    out.extend_from_slice(&inline);
    out.extend_from_slice(&sha256(&out));
    Some(out)
}

pub(super) fn decode(cache: &DeclRecordCache, bytes: &[u8]) -> Option<LoadedSccBundle> {
    let end = bytes.len().checked_sub(32)?;
    if sha256(&bytes[..end]) != bytes[end..] {
        return None;
    }
    let mut r = Reader(&bytes[..end]);
    if r.take(8)? != MAGIC {
        return None;
    }
    let base = Base::read(&mut r)?;
    let target = r.string()?;
    let len = r.size()?;
    let runs = r.bytes()?;
    let mut edit = decode_bundle(r.0, cache.limits)?;
    let original = super::read_bounded(
        &cache.read_exact_path(base.key), cache.limits.max_bytes.checked_sub(bytes.len())?,
    )?;
    // decode_bundle accepts only a full snapshot and verifies its checksum.
    if !original.ends_with(&base.checksum) {
        return None;
    }
    let full = decode_bundle(&original, cache.limits)?;
    if edit.semantics != full.semantics {
        return None;
    }
    let n = full.records.iter().filter(|r| target.is_empty() || r.module == target).count();
    if n < MIN_RECORDS {
        return None;
    }
    let len = edit_runs::output_len(len, n, cache.limits.max_sequence)?;
    let mut old = full.records.into_iter().zip(full.dep_slots).filter(|(r, _)| target.is_empty() || r.module == target);
    let mut inline = edit.records.into_iter().zip(edit.dep_slots);
    let mut records = Vec::with_capacity(len);
    let mut slots = Vec::with_capacity(len);
    let mut next = 0;
    edit_runs::read(runs, n, len, |copy| {
        let (record, deps) = if let Some((ordinal, shift)) = copy {
            // A gap skips deleted or replaced target records. Each record
            // retains its own dependency positions for relocation on replay.
            let (mut record, deps) = old.nth(ordinal - next)?;
            next = ordinal + 1;
            let start = record.span_start.checked_add_signed(isize::try_from(shift).ok()?)?;
            record.move_to_span(start)?;
            (record, deps)
        } else {
            inline.next()?
        };
        records.push(record);
        slots.push(deps);
        Some(())
    })?;
    if inline.next().is_some() {
        return None;
    }
    edit.records = records;
    edit.dep_slots = slots;
    Some(edit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decl_cache::{
        DemandDeclProvider, ImageFreshness, PsiHashIndex, encode_record_block, replay_exact_scc,
        write_atomic,
    };
    use heather_elab::{Elaborator, LintProfile};
    use std::fs;

    fn cache(tag: &str) -> DeclRecordCache {
        let root = std::env::temp_dir().join(format!("heather-exact-{tag}-{}", std::process::id()));
        DeclRecordCache::new(&root)
    }

    #[test]
    fn moved_anonymous_proof_dependencies_must_replay_to_the_same_binding() {
        use super::super::ReplayIdentity;
        let mut index = PsiHashIndex::new();
        // Position 0 is a new helper. The two remaining bindings have
        // distinct bodies but are indistinguishable through an interface.
        for (pos, (body, signature)) in [(1, 1), (2, 4), (3, 4)].into_iter().enumerate() {
            let full = [body; 32];
            let opaque = [signature; 32];
            index.by_hash.insert(full, pos);
            index.by_opaque_hash.entry(opaque).or_insert(pos);
            index.replay_hashes.push(ReplayIdentity { full: Some(full), opaque: Some(opaque), anonymous: true });
        }
        let reusable = |from, to, observe_body, hash| {
            let slot = |old_abs| DepSlot {
                old_abs, global_key: None, owner_hint: None, hash: [hash; 32], observe_body,
            };
            proof_dependencies(&[slot(from)], &[slot(to)], &index)
        };
        assert!(reusable(0, 1, true, 2));
        assert!(reusable(1, 2, true, 3));
        assert!(reusable(0, 1, false, 4));
        assert!(!reusable(0, 2, false, 4)); // fallback would select 1
        assert!(!reusable(1, 2, false, 4)); // old position still matches
        assert!(!reusable(0, 1, true, 4)); // no matching body
    }

    // The first edit pushes later spans forward, the next pulls them back.
    // The third touches only whitespace and inherits every prior replacement.
    fn publish(cache: &DeclRecordCache, version: u8) -> SccCacheKey {
        let mut src = String::new();
        for i in 0..32 {
            let value = match i {
                2 if version >= 1 => 12345,
                10 if version >= 2 => 1,
                _ => i,
            };
            if i == 15 && version >= 3 {
                src.push_str("\n\n");
            }
            src.push_str(&format!("fn f{i}() -> Nat {{ {value} }}\n"));
        }
        let mut elab = Elaborator::with_prelude().unwrap();
        let specs = [("demo", src.as_str(), LintProfile::Default)];
        let key = SccCacheKey::compute(&specs, &[0; 32], false, false);
        let mut provider = DemandDeclProvider::new(cache, ImageFreshness::Exact, &[], None);
        let outcome = elab.elab_modules_on_demand(&specs, &[0], Some(&mut provider), true).unwrap();
        provider.publish(&outcome, &elab, &["demo"], Some(key));
        let disk = cache.load_exact(key, ImageFreshness::Exact).unwrap();
        assert_eq!(disk.records.len(), outcome.records.len());
        let mut index = PsiHashIndex::new();
        index.sync(&elab);
        for (i, rec) in outcome.records.iter().enumerate() {
            let mut expected = Vec::new();
            let slots = super::super::compute_dep_slots_one(rec, &elab, &index).unwrap();
            encode_record_block(&mut expected, std::slice::from_ref(rec), &[slots], cache.limits).unwrap();
            let mut actual = Vec::new();
            encode_record_block(&mut actual, &disk.records[i..=i], &disk.dep_slots[i..=i], cache.limits).unwrap();
            assert_eq!(actual, expected, "version {version} record {i}");
        }
        key
    }

    #[test]
    fn mixed_replay_between_deferred_proofs_matches_fresh_capture() {
        let cache = cache("mixed");
        let source = "fn first() -> Nat { 1 }\n\
                      theorem a(): first() = 1 { refl }\n\
                      fn middle() -> Nat { 2 }\n\
                      theorem b(): middle() = 2 { refl }\n\
                      fn last() -> Nat { 3 }\n";
        let specs = [("demo", source, LintProfile::Default)];
        let mut cold = Elaborator::with_prelude().unwrap();
        cold.set_theorem_workers(1);
        let fresh = cold.elab_modules_on_demand(&specs, &[0], None, true).unwrap();
        cache.save_module_records(&fresh, &["demo"], &cold, &mut PsiHashIndex::new()).unwrap();

        // Change both proofs' source slices and shift the replayed functions.
        let edited = source.replace("{ refl }", "{  refl  }");
        let specs = [("demo", edited.as_str(), LintProfile::Default)];
        let mut warm = Elaborator::with_prelude().unwrap();
        warm.set_theorem_workers(4);
        let mut provider = DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None);
        let mixed = warm.elab_modules_on_demand(&specs, &[0], Some(&mut provider), true).unwrap();
        assert_eq!((mixed.replayed_items, mixed.elaborated_items), (3, 2));
        let mut clean = Elaborator::with_prelude().unwrap();
        clean.set_theorem_workers(1);
        let fresh = clean.elab_modules_on_demand(&specs, &[0], None, true).unwrap();
        let encode = super::super::encode_decl_records;
        assert_eq!(encode(&mixed.records), encode(&fresh.records));
        let _ = fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn module_publication_survives_a_failed_exact_write_or_missing_hash() {
        let cache = cache("partial");
        let specs = [("demo", "fn f() -> Nat { 1 }\nfn g() -> Nat { f() }\n", LintProfile::Default)];
        let key = SccCacheKey::compute(&specs, &[0; 32], false, false);
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut outcome = elab.elab_modules_on_demand(&specs, &[0], None, true).unwrap();
        let publish = |outcome: &CyclicElabOutcome| {
            DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None)
                .publish(outcome, &elab, &["demo"], Some(key));
            cache.load_module_records("demo", ImageFreshness::Exact).unwrap()
        };
        // Force rename to fail without relying on permissions.
        fs::create_dir_all(cache.exact_path(key)).unwrap();
        let module = publish(&outcome);
        assert_eq!(module.records.len(), 2);
        assert!(!module.dep_slots[1].is_empty());
        fs::remove_dir(cache.exact_path(key)).unwrap();

        outcome.records[0].dep_positions.push(usize::MAX);
        let module = publish(&outcome);
        assert!(!cache.exact_path(key).exists());
        assert_eq!(module.records.len(), 1);
        assert_eq!(module.records[0].source, outcome.records[1].source);
        let _ = fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn structural_edits_relocate_dependencies_and_survive_independent_undo() {
        let cache = cache("structural");
        let path = cache.module_path("demo");
        let patch = path.with_extension("patch.hscc");
        let check = |src: &str, fresh: usize| {
            let specs = [("demo", src, LintProfile::Default)];
            let key = SccCacheKey::compute(&specs, &[0; 32], false, false);
            let mut elab = Elaborator::with_prelude().unwrap();
            let mut provider = DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None);
            let outcome = elab.elab_modules_on_demand(&specs, &[0], Some(&mut provider), true).unwrap();
            assert_eq!(outcome.elaborated_items, fresh);
            provider.publish(&outcome, &elab, &["demo"], Some(key));
            let module = cache.load_module_records("demo", ImageFreshness::Exact).unwrap();
            let exact = cache.load_exact(key, ImageFreshness::Exact).unwrap();
            for bundle in [&module, &exact] {
                assert_eq!(bundle.records.len(), outcome.records.len());
                for (cached, live) in bundle.records.iter().zip(&outcome.records) {
                    assert_eq!(cached.source, live.source);
                    assert_eq!(cached.span_start, live.span_start);
                }
            }
            key
        };

        let mut lines: Vec<_> = (0..32).map(|i| format!("fn f{i}() -> Nat {{ {i} }}\n")).collect();
        lines[10] = "fn helper() -> Nat { Succ(f5()) }\n".into();
        lines[30] = "theorem use_helper(): helper() = 6 { refl }\n".into();
        let base = check(&lines.concat(), 32);
        let directory = fs::read(&path).unwrap();
        lines.insert(0, "fn added() -> Nat { 111 }\n".into());
        lines.insert(9, "fn between() -> Nat { Succ(f5()) }\n".into());
        let inserted = check(&lines.concat(), 2);
        // Move both an inline record and a retained dependent again. Leave
        // gaps at the start, in the middle and at the end of the base.
        lines.remove(0);
        lines.remove(0);
        lines.remove(14);
        lines.pop();
        let removed = check(&lines.concat(), 0);
        assert_eq!(fs::read(&path).unwrap(), directory);
        assert!(fs::metadata(&patch).unwrap().len() < directory.len() as u64 / 4);
        for key in [inserted, removed] {
            let bytes = fs::read(cache.exact_path(key)).unwrap();
            assert!(bytes.starts_with(MAGIC));
            assert_eq!(bytes[8..40], base.0);
        }

        // Reorder two retained items. The writer must compact, and old
        // snapshots must still work after both mutable files are gone.
        lines.swap(0, 1);
        let reordered = check(&lines.concat(), 0);
        assert!(!patch.exists());
        assert!(fs::read(cache.exact_path(reordered)).unwrap().starts_with(super::super::MAGIC));
        fs::remove_file(&path).unwrap();
        for key in [inserted, removed, base] {
            let bundle = cache.load_exact(key, ImageFreshness::Exact).unwrap();
            let mut elab = Elaborator::with_prelude().unwrap();
            replay_exact_scc(&mut elab, &bundle, &mut PsiHashIndex::new()).unwrap();
            assert_eq!(elab.has_global("demo::added"), key == inserted);
            assert_eq!(elab.has_global("demo::between"), key != base);
            assert_eq!(elab.has_global("demo::f31"), key != removed);
            elab.elab_module_source("probe", "import demo; theorem ok(): helper() = 6 { refl }").unwrap();
        }
        let _ = fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn edited_snapshots_need_only_their_full_base() {
        let cache = cache("undo");
        let base = publish(&cache, 0);
        let edits: Vec<_> = (1..=3).map(|v| publish(&cache, v)).collect();
        let base_len = fs::metadata(cache.exact_path(base)).unwrap().len();
        for &key in &edits {
            let bytes = fs::read(cache.exact_path(key)).unwrap();
            assert!(bytes.starts_with(MAGIC));
            assert_eq!(bytes[8..40], base.0);
            assert!(bytes.len() as u64 <= base_len / 4);
        }
        fs::remove_file(cache.module_path("demo")).unwrap();
        fs::remove_file(cache.module_path("demo").with_extension("patch.hscc")).unwrap();
        fs::remove_file(cache.exact_path(edits[1])).unwrap();
        for key in [edits[0], base, edits[2]] {
            let disk = cache.load_exact(key, ImageFreshness::Exact).unwrap();
            let mut elab = Elaborator::with_prelude().unwrap();
            replay_exact_scc(&mut elab, &disk, &mut PsiHashIndex::new()).unwrap();
            let value = if key == base { 2 } else { 12345 };
            elab.elab_module_source("probe", &format!(
                "import demo;\ntheorem ok(): f2() = {value} {{ refl }}\n",
            )).unwrap();
        }
        let _ = fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn reject_corruption_wrong_generation_and_unbounded_runs() {
        let cache = cache("integrity");
        let base = publish(&cache, 0);
        let key = publish(&cache, 1);
        let path = cache.exact_path(key);
        let original = fs::read(cache.exact_path(base)).unwrap();
        let bytes = fs::read(&path).unwrap();
        let miss = || assert!(cache.load_exact(key, ImageFreshness::Exact).is_none());
        let mut small = cache.clone();
        small.limits.max_bytes = original.len() + bytes.len() - 1;
        assert!(small.load_exact(key, ImageFreshness::Exact).is_none());

        write_atomic(&path, &bytes[..bytes.len() - 1]).unwrap();
        miss();
        let mut invalid = bytes.clone();
        let mut reader = Reader(&bytes[8..]);
        Base::read(&mut reader).unwrap();
        reader.string().unwrap();
        reader.size().unwrap();
        let first = bytes.len() - reader.0.len() + 8;
        invalid[first..first + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        let end = invalid.len() - 32;
        let checksum = sha256(&invalid[..end]);
        invalid[end..].copy_from_slice(&checksum);
        write_atomic(&path, &invalid).unwrap();
        miss();
        write_atomic(&path, &bytes).unwrap();
        let mut damaged = original.clone();
        damaged[45] ^= 1;
        write_atomic(&cache.exact_path(base), &damaged).unwrap();
        miss();
        // A valid full bundle at the wrong generation also fails.
        let end = damaged.len() - 32;
        damaged[45] ^= 1;
        damaged[8] ^= 1;
        let checksum = sha256(&damaged[..end]);
        damaged[end..].copy_from_slice(&checksum);
        write_atomic(&cache.exact_path(base), &damaged).unwrap();
        assert!(cache.load_exact(key, ImageFreshness::AcceptStale).is_none());
        fs::remove_file(cache.exact_path(base)).unwrap();
        miss();
        // A missing base triggers full publication and restores exact hits.
        assert_eq!(publish(&cache, 1), key);
        assert!(fs::read(path).unwrap().starts_with(super::super::MAGIC));
        let _ = fs::remove_dir_all(cache.dir);
    }
}
