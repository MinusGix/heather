//! Re-run the owned lowering without reconstructing the elaborator that
//! produced its inputs. Only the evaluator can see this sparse program.
//! A separate verdict binds its bytes and read layout to the exact request.
//! It never vouches for an output: the normal certificate check still runs.
use std::io::{Read, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use heather_cache::module_image::{ImageFreshness, SemanticsIdentity};
use heather_cache::sha256::{Sha256, hex};
use heather_elab::{Elaborator, function_ir_source, gate::KernelGate};

use super::{ExportInputs, Options, PROBE, ProofFlags, SourceProof};

const HEADER: usize = 4 + 32;
const MAX_BYTES: usize = (64 << 20) + HEADER;
const STORE_BYTES: u64 = 128 << 20;
type Digest = [u8; 32];

pub(super) struct Numbers {
    pub has_program: bool,
    pub stack: Vec<u64>,
    pub abi: Vec<u64>,
    pub pnames: Vec<u64>,
    pub bundle: Vec<u64>,
}

impl Numbers {
    // If the evaluator ever depends on something the trace didn't capture,
    // discard the run before interpreting even its first number.
    fn digest(&self) -> Digest {
        let mut h = Sha256::new();
        for row in [&self.stack, &self.abi, &self.pnames, &self.bundle] {
            h.update(&(row.len() as u64).to_le_bytes());
            for n in row { h.update(&n.to_le_bytes()); }
        }
        h.finish()
    }
}

pub(super) struct Capture {
    mask: u8,
    digest: Digest,
    bytes: Vec<u8>,
}

pub(super) fn evaluate(
    elab: &Elaborator, key: &str, display: &str, has_program: bool, optional: [bool; 3], capture: bool,
) -> Result<(Numbers, Option<Capture>), String> {
    let _lowering = crate::daemon::phase("lowering");
    function_ir_source::with_reads(elab, |reads| {
        let mut names = Vec::new();
        let mut mask = 0;
        let mut get = |i: usize, suffix: &str| {
            if !optional[i] { return Ok(Vec::new()); }
            mask |= 1 << i;
            let name = format!("{key}::{suffix}");
            let row = reads.numbers(&name).map_err(|e| format!("reading `{display}::{suffix}`: {e}"))?;
            names.push(name);
            Ok::<_, String>(row)
        };
        let stack = get(0, "stack")?;
        let abi = get(1, "abi")?;
        let pnames = get(2, "pnames")?;
        let name = format!("{PROBE}::oc_bundle");
        let bundle = {
            let _bundle = crate::daemon::phase("oc_bundle");
            reads.numbers(&name).map_err(|e| format!("reading `oc_bundle`: {e}"))?
        };
        let values = Numbers { has_program, stack, abi, pnames, bundle };
        let image = if capture && values.bundle.first() == Some(&0) {
            let _capture = crate::daemon::phase("probe-capture");
            names.push(name);
            let entries = names.iter().map(String::as_str).collect::<Vec<_>>();
            reads.encode_program(&entries).map(|bytes| Capture {
                mask: mask | (u8::from(has_program) << 3), digest: values.digest(), bytes,
            })
        } else { None };
        Ok((values, image))
    })
}

pub(super) struct Store {
    path: PathBuf,
    request: Digest,
}

fn put(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

impl Store {
    pub(super) fn for_export(inputs: &ExportInputs<'_>, o: &Options) -> Option<Self> {
        let dir = o.cache.as_ref()?;
        if !o.certify || inputs.vouched_only || std::env::var_os("HEATHER_KERNEL_SELF_CHECKS").is_some()
            || std::env::var_os("HEATHER_READS").is_some() || std::env::var_os("HEATHER_READ_TRACE").is_some()
        {
            return None;
        }
        // Replace a previous revision of this export instead of retaining
        // a whole set of bodies for every edit of any upstream library.
        let mut h = Sha256::new();
        h.update(b"heather/owned-evaluator/1\0");
        put(&mut h, inputs.root.path.as_os_str().as_encoded_bytes());
        put(&mut h, inputs.root.name.as_bytes());
        put(&mut h, o.function.as_bytes());
        h.update(&[o.optimize as u8, o.asm.is_some() as u8, (o.freshness == ImageFreshness::Exact) as u8]);
        let path = dir.join("native-programs").join(format!("{}.bin", hex(&h.clone().finish())));
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&o.budget.to_le_bytes());
        h.update(&o.arena.to_le_bytes());
        put(&mut h, inputs.cwd.as_os_str().as_encoded_bytes());
        for ((name, hash), module) in inputs.keys.iter().zip(inputs.sources) {
            put(&mut h, name.as_bytes());
            put(&mut h, module.path.as_os_str().as_encoded_bytes());
            h.update(hash);
        }
        if let Some(cg) = inputs.cyclic_graph {
            for edges in &cg.graph.imports {
                h.update(&(edges.len() as u64).to_le_bytes());
                for &i in edges { h.update(&(i as u64).to_le_bytes()); }
            }
        }
        Some(Self { path, request: h.finish() })
    }

    fn key(&self, bytes: &[u8]) -> Digest {
        let mut h = Sha256::new();
        h.update(b"heather/owned-evaluator-inputs/1\0");
        h.update(&self.request);
        h.update(bytes);
        h.finish()
    }

    pub(super) fn run(&self, gate: &dyn KernelGate) -> Option<(Numbers, ProofFlags)> {
        let file = std::fs::File::open(&self.path).ok()?;
        let len = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if !(HEADER..=MAX_BYTES).contains(&len) { return None; }
        let mut bytes = vec![0; len];
        file.take(len as u64).read_exact(&mut bytes).ok()?;
        if !gate.admits_replay(&self.key(&bytes)) { return None; }
        let [1, mask @ 0..=15, closed @ 0..=1, source, rest @ ..] = &bytes[..] else { return None; };
        let flags = ProofFlags { closed: *closed == 1, source: match source {
            0 => SourceProof::Reflected,
            1 => SourceProof::Pinned,
            2 => SourceProof::PinnedWithPres,
            _ => return None,
        }};
        let (expected, program) = rest.split_at(32);
        let _run = crate::daemon::phase("probe-run");
        let mut rows = function_ir_source::run_program(program)?.into_iter();
        let mut optional = |bit: u8| if mask & bit == 0 { Some(Vec::new()) } else { rows.next() };
        let numbers = Numbers {
            has_program: mask & 8 != 0, stack: optional(1)?, abi: optional(2)?,
            pnames: optional(4)?, bundle: rows.next()?,
        };
        if rows.next().is_some() || numbers.digest() != expected { return None; }
        Some((numbers, flags))
    }

    pub(super) fn publish(&self, gate: &dyn KernelGate, capture: Capture, flags: ProofFlags) {
        if capture.bytes.len() > MAX_BYTES - HEADER { return; }
        let mut bytes = Vec::with_capacity(HEADER + capture.bytes.len());
        bytes.extend_from_slice(&[1, capture.mask, u8::from(flags.closed), flags.source as u8]);
        bytes.extend_from_slice(&capture.digest);
        bytes.extend_from_slice(&capture.bytes);
        let key = self.key(&bytes);
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let tmp = self.path.with_extension(format!("{}.{}.partial", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        let Some(dir) = self.path.parent() else { return; };
        if std::fs::create_dir_all(dir).is_err() { return; }
        let Ok(mut file) = std::fs::File::create_new(&tmp) else { return; };
        if file.write_all(&bytes).and_then(|_| std::fs::rename(&tmp, &self.path)).is_err() {
            let _ = std::fs::remove_file(tmp);
            return;
        }
        if !gate.admits_replay(&key) { gate.replay_accepted(&key); }
        trim(dir, STORE_BYTES);
    }
}

// A program can be much larger than its answers. Keep recent publications
// within a separate best-effort budget. Concurrent eviction is a cache miss.
fn trim(dir: &std::path::Path, budget: u64) {
    let Ok(entries) = std::fs::read_dir(dir) else { return; };
    let mut files = Vec::new();
    let mut total = 0u64;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().is_none_or(|ext| ext != "bin")
            || !path.file_stem().and_then(|s| s.to_str()).is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
        { continue; }
        let Ok(meta) = entry.metadata() else { continue; };
        total = total.saturating_add(meta.len());
        files.push((meta.modified().ok(), path, meta.len()));
    }
    if total <= budget { return; }
    files.sort_unstable();
    for (_, path, size) in files {
        if std::fs::remove_file(path).is_ok() { total -= size; }
        if total <= budget { break; }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_requires_a_matching_request_program_and_output() {
        if std::env::var_os("HEATHER_READS").is_some() { return; }
        let mut elab = Elaborator::with_prelude().unwrap();
        elab.elab_module_source(PROBE, "
            inductive Words { End, Word(head: Nat, tail: Words) }
            def stack: Words = Word(9, End);
            def oc_bundle: Words = Word(0, Word(42, End));
        ").unwrap();
        let (_, capture) = evaluate(&elab, PROBE, PROBE, true, [true, false, false], true).unwrap();
        let dir = std::env::temp_dir().join(format!("heather-eval-{}", std::process::id()));
        let path = dir.join(format!("{}.bin", hex(&[0; 32])));
        let mut store = Store { path, request: [1; 32] };
        let gate = heather_cache::Cache::in_process();
        store.publish(&gate, capture.unwrap(), ProofFlags { closed: true, source: SourceProof::Pinned });
        let (numbers, flags) = store.run(&gate).unwrap();
        assert!(numbers.has_program && flags.closed && flags.source == SourceProof::Pinned);
        assert_eq!(numbers.stack, [9]);
        assert_eq!(numbers.bundle, [0, 42]);
        assert!(numbers.abi.is_empty() && numbers.pnames.is_empty());
        assert!(store.run(&heather_cache::Cache::in_process()).is_none());
        store.request[0] ^= 1;
        assert!(store.run(&gate).is_none());
        store.request[0] ^= 1;
        let mut bytes = std::fs::read(&store.path).unwrap();
        bytes[4] ^= 1;
        std::fs::write(&store.path, &bytes).unwrap();
        assert!(store.run(&gate).is_none());
        gate.replay_accepted(&store.key(&bytes));
        assert!(store.run(&gate).is_none(), "mismatching read digest");
        trim(&dir, 0);
        assert!(!store.path.exists());
        std::fs::remove_dir(dir).unwrap();
    }
}
