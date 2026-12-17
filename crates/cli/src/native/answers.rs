//! What `compile-x86`'s reads answered, remembered across runs
//! (issues/optimizer-search-answers-memo.md).
//!
//! The optimizer's searches and the planner, emitter and layout after them
//! are reads: a module of definitions elaborated on a fork of the session,
//! then a nullary `List<Nat>` evaluated and read back. A warm compile used
//! to evaluate every one again, though the store already replayed the
//! library and the certificate; the reads were most of its time.
//!
//! Nothing a read answers is trusted. A search's plan and the function it
//! made, a placement, an emission, the bytes: each is stated in the
//! certificate as a literal and the kernel checks what is claimed of it. So
//! an answer can be remembered without trusting the store: a wrong or stale
//! one is a certificate that does not check, never a wrong program. To keep
//! even that from sticking, answers are written only once the certificate
//! they went into has checked ([`Answers::save`]).
//!
//! An answer's key is everything the read could depend on: the elaborator
//! and kernel this binary is (`SemanticsIdentity`), the sources the session
//! loaded (the bundled proof library and the program's closure, by name and
//! text), every module the fork defined before the read, in order, and the
//! name read. So a hit is a read whose whole world is the same text, and a
//! changed library module, lowering or generator is a miss.
//!
//! A [`Reading`] defines its modules lazily: a module is elaborated only
//! when a read misses, and then with every module queued before it. A
//! compile whose reads all hit elaborates none of them.

use std::cell::{Cell, RefCell};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use heather_cache::sha256::{Sha256, hex};
use heather_elab::{Elaborator, function_ir_source};

/// An answer not read for this long is removed when answers are saved.
const KEPT: Duration = Duration::from_secs(14 * 24 * 60 * 60);

/// The answers of one compile: those remembered under `dir`, and the ones
/// evaluated by this run, which [`Answers::save`] adds.
pub(super) struct Answers {
    dir: Option<PathBuf>,
    base: [u8; 32],
    evaluated: RefCell<Vec<(String, Vec<u64>)>>,
    hits: Cell<usize>,
}

impl Answers {
    /// Answers over the store at `cache` (`<cache>/native-answers`), or
    /// none remembered without one. `sources` are the modules the session
    /// loaded, by name and text.
    pub(super) fn new<'s>(cache: Option<&Path>, sources: impl IntoIterator<Item = (&'s str, &'s str)>) -> Answers {
        let mut h = Sha256::new();
        h.update(b"heather compile-x86 answers v1\0");
        h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
        for (name, text) in sources {
            put(&mut h, name.as_bytes());
            put(&mut h, text.as_bytes());
        }
        Answers { dir: cache.map(|dir| dir.join("native-answers")), base: h.finish(), evaluated: RefCell::new(Vec::new()), hits: Cell::new(0) }
    }

    /// How many reads were answered from the store, and how many evaluated.
    pub(super) fn counts(&self) -> (usize, usize) { (self.hits.get(), self.evaluated.borrow().len()) }

    fn path(&self, key: &str) -> Option<PathBuf> { self.dir.as_ref().map(|dir| dir.join(format!("{key}.txt"))) }

    /// A remembered answer, its file's time renewed so the sweep keeps it.
    /// A file that does not parse is a miss.
    fn get(&self, key: &str) -> Option<Vec<u64>> {
        let path = self.path(key)?;
        let text = std::fs::read_to_string(&path).ok()?;
        let numbers = text.split_ascii_whitespace().map(|n| n.parse::<u64>().ok()).collect::<Option<Vec<u64>>>()?;
        if let Ok(file) = std::fs::File::options().append(true).open(&path) { let _ = file.set_modified(SystemTime::now()); }
        self.hits.set(self.hits.get() + 1);
        Some(numbers)
    }

    /// Writes this run's answers, each to a file of its own (a temporary
    /// name, then renamed, so a reader sees a whole answer or none), and
    /// removes the answers no run has read for [`KEPT`]. Called only once
    /// the certificate has checked.
    pub(super) fn save(&self) -> std::io::Result<()> {
        let Some(dir) = &self.dir else { return Ok(()) };
        let evaluated = self.evaluated.borrow();
        if evaluated.is_empty() {
            return Ok(());
        }
        std::fs::create_dir_all(dir)?;
        for (key, numbers) in evaluated.iter() {
            let mut text = String::with_capacity(numbers.len() * 4);
            for n in numbers {
                text.push_str(&n.to_string());
                text.push(' ');
            }
            let path = dir.join(format!("{key}.txt"));
            static PARTIAL_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let n = PARTIAL_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let partial = dir.join(format!("{key}.{}.{n}.partial", std::process::id()));
            std::fs::write(&partial, text)?;
            std::fs::rename(&partial, &path)?;
        }
        let now = SystemTime::now();
        for entry in std::fs::read_dir(dir)?.flatten() {
            let old = entry.metadata().and_then(|m| m.modified()).is_ok_and(|at| now.duration_since(at).is_ok_and(|age| age > KEPT));
            if old { let _ = std::fs::remove_file(entry.path()); }
        }
        Ok(())
    }
}

fn put(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

/// A fork of the session that reads, its definitions queued until a read
/// misses.
pub(super) struct Reading<'a> {
    fork: Elaborator,
    answers: &'a Answers,
    /// Every module defined so far, in order.
    chain: Sha256,
    /// Defined and not yet elaborated, in order.
    queued: Vec<(String, String)>,
    /// The machine the reads that miss run on, started by the first: a
    /// read spelled from an earlier one's definitions finds them evaluated.
    machine: Option<function_ir_source::RunSession>,
}

impl<'a> Reading<'a> {
    pub(super) fn new(elab: &Elaborator, answers: &'a Answers) -> Reading<'a> {
        let mut chain = Sha256::new();
        chain.update(&answers.base);
        Reading { fork: elab.fork(), answers, chain, queued: Vec::new(), machine: None }
    }

    /// Defines a module: elaborated before the first read that misses, and
    /// never if none does. A module that does not elaborate is that read's
    /// error.
    pub(super) fn define(&mut self, module: &str, text: &str) {
        put(&mut self.chain, module.as_bytes());
        put(&mut self.chain, text.as_bytes());
        self.queued.push((module.to_string(), text.to_string()));
    }

    /// Defines a module and elaborates it now, with every module queued
    /// before it.
    pub(super) fn define_now(&mut self, module: &str, text: &str) -> Result<(), String> {
        self.define(module, text);
        self.elaborate()
    }

    fn elaborate(&mut self) -> Result<(), String> {
        for (module, text) in std::mem::take(&mut self.queued) {
            self.fork.elab_module_source(&module, &text).map_err(|e| e.render(&text))?;
        }
        Ok(())
    }

    /// The nullary `List<Nat>` `name` (`module::item`), remembered or
    /// evaluated.
    pub(super) fn read(&mut self, name: &str) -> Result<Vec<u64>, String> {
        let mut h = self.chain.clone();
        put(&mut h, name.as_bytes());
        let key = hex(&h.finish());
        if let Some(numbers) = self.answers.get(&key) { return Ok(numbers); }
        self.elaborate()?;
        let machine = self.machine.get_or_insert_with(|| function_ir_source::RunSession::new(&self.fork));
        let numbers = function_ir_source::evaluate_numbers_in(machine, &self.fork, name).map_err(|e| e.to_string())?;
        self.answers.evaluated.borrow_mut().push((key, numbers.clone()));
        Ok(numbers)
    }
}

const ELF_MAGIC: &[u8; 6] = b"HELF1\0";

/// Remembered untrusted fork-read answers for one `write-elf` build, stored in
/// a single binary file under `<cache>/native-answers/elf-<key>.bin`.
///
/// Same trust model as [`Answers`]: every value read back is stated as a
/// literal in the generated certificate and checked by the kernel, and the
/// file is written only once the certificate and assumption gate have passed.
pub(crate) struct ElfAnswers {
    path: Option<PathBuf>,
    entries: std::collections::HashMap<String, Vec<u64>>,
    dirty: bool,
}

impl ElfAnswers {
    pub(crate) fn disabled() -> Self {
        Self { path: None, entries: std::collections::HashMap::new(), dirty: false }
    }

    pub(crate) fn new<'s>(
        cache: Option<&Path>,
        sources: impl IntoIterator<Item = (&'s str, &'s str)>,
        symbol: &str,
        stack: &str,
    ) -> Self {
        let Some(cache) = cache else { return Self::disabled() };
        let mut h = Sha256::new();
        h.update(b"heather write-elf answers v1\0");
        h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
        put(&mut h, symbol.as_bytes());
        put(&mut h, stack.as_bytes());
        for (name, text) in sources {
            put(&mut h, name.as_bytes());
            put(&mut h, text.as_bytes());
        }
        Self::open(cache.join("native-answers").join(format!("elf-{}.bin", hex(&h.finish()))))
    }

    /// Remembered untrusted probe-read answers for one `compile-owned` build,
    /// stored under `<cache>/native-answers/owned-<key>.bin`. Same trust model
    /// as [`ElfAnswers`]: every value is stated as a literal in the generated
    /// certificate and checked by the kernel, and saved only once certification
    /// and assumption checking succeed.
    pub(crate) fn new_owned<'s>(
        cache: Option<&Path>,
        sources: impl IntoIterator<Item = (&'s str, &'s str)>,
        function: &str,
        budget: u64,
    ) -> Self {
        let Some(cache) = cache else { return Self::disabled() };
        let mut h = Sha256::new();
        h.update(b"heather compile-owned answers v6\0");
        h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
        put(&mut h, function.as_bytes());
        h.update(&budget.to_le_bytes());
        for (name, text) in sources {
            put(&mut h, name.as_bytes());
            put(&mut h, text.as_bytes());
        }
        Self::open(cache.join("native-answers").join(format!("owned-{}.bin", hex(&h.finish()))))
    }

    fn open(path: PathBuf) -> Self {
        let entries = std::fs::read(&path)
            .ok()
            .and_then(|raw| Self::decode(&raw))
            .unwrap_or_default();
        if !entries.is_empty()
            && let Ok(file) = std::fs::File::options().append(true).open(&path)
        {
            let _ = file.set_modified(SystemTime::now());
        }
        Self { path: Some(path), entries, dirty: false }
    }

    pub(crate) fn get(&self, tag: &str) -> Option<&[u64]> {
        self.entries.get(tag).map(Vec::as_slice)
    }

    pub(crate) fn record(&mut self, tag: impl Into<String>, nums: Vec<u64>) {
        if self.path.is_some() {
            self.entries.insert(tag.into(), nums);
            self.dirty = true;
        }
    }

    pub(crate) fn save(&self) -> std::io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        let Some(path) = &self.path else { return Ok(()) };
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        let mut buf = Vec::with_capacity(4096);
        buf.extend_from_slice(ELF_MAGIC);
        let mut keys: Vec<&String> = self.entries.keys().collect();
        keys.sort();
        buf.extend_from_slice(&(keys.len() as u32).to_le_bytes());
        for k in keys {
            let nums = &self.entries[k];
            buf.extend_from_slice(&(k.len() as u32).to_le_bytes());
            buf.extend_from_slice(k.as_bytes());
            buf.extend_from_slice(&(nums.len() as u32).to_le_bytes());
            for &n in nums {
                buf.extend_from_slice(&n.to_le_bytes());
            }
        }
        static ELF_PARTIAL_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = ELF_PARTIAL_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let partial = path.with_extension(format!("{}.{n}.partial", std::process::id()));
        std::fs::write(&partial, &buf)?;
        std::fs::rename(&partial, path)?;
        Ok(())
    }

    fn decode(raw: &[u8]) -> Option<std::collections::HashMap<String, Vec<u64>>> {
        if !raw.starts_with(ELF_MAGIC) {
            return None;
        }
        let mut at = ELF_MAGIC.len();
        let read_u32 = |at: &mut usize| -> Option<u32> {
            let slice = raw.get(*at..*at + 4)?;
            *at += 4;
            Some(u32::from_le_bytes(slice.try_into().ok()?))
        };
        let read_u64 = |at: &mut usize| -> Option<u64> {
            let slice = raw.get(*at..*at + 8)?;
            *at += 8;
            Some(u64::from_le_bytes(slice.try_into().ok()?))
        };
        let count = read_u32(&mut at)? as usize;
        let mut map = std::collections::HashMap::with_capacity(count);
        for _ in 0..count {
            let klen = read_u32(&mut at)? as usize;
            let kbytes = raw.get(at..at + klen)?;
            at += klen;
            let key = std::str::from_utf8(kbytes).ok()?.to_string();
            let nlen = read_u32(&mut at)? as usize;
            let mut nums = Vec::with_capacity(nlen);
            for _ in 0..nlen {
                nums.push(read_u64(&mut at)?);
            }
            map.insert(key, nums);
        }
        (at == raw.len()).then_some(map)
    }
}

const X86_MEMO_MAGIC: &[u8; 6] = b"HX861\0";

/// Remembered untrusted compile outputs for one `compile-x86` invocation,
/// stored in `<cache>/native-answers/x86-<key>.bin`.
///
/// Never trusted on its own: on reload, the caller reconstructs the assembly
/// text from `(exported, bytes)` and requires a matching cryptographic voucher
/// in the kernel verdict store (`x86_memo_voucher_key`) binding
/// `SemanticsIdentity`, the full transitive `(module, sha256(src))` closure,
/// `certificate_module`, `certificate_text`, `assembly_text`, and
/// `explain_out`. Any tampering, corruption, or source/semantics change misses
/// the voucher and falls back to full elaboration, lowering, kernel checking,
/// and `refuse_assumptions`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct CompileX86Memo {
    pub(crate) certificate_module: String,
    pub(crate) certificate_text: String,
    pub(crate) explain_out: Vec<u8>,
    pub(crate) bytes: Vec<u8>,
    pub(crate) exported: Vec<(String, heather_cli::linked::Signature, usize)>,
}

impl CompileX86Memo {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn path(
        cache: &Path,
        keys: &[(String, [u8; 32])],
        root_name: &str,
        function: &str,
        symbol: &str,
        stack: Option<u64>,
        entries: &[(String, String)],
        explain_tag: u8,
        optimize: bool,
    ) -> PathBuf {
        let mut h = Sha256::new();
        h.update(b"heather compile-x86 memo v2\0");
        h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
        h.update(&(keys.len() as u64).to_le_bytes());
        for (name, hash) in keys {
            put(&mut h, name.as_bytes());
            h.update(hash);
        }
        put(&mut h, root_name.as_bytes());
        put(&mut h, function.as_bytes());
        put(&mut h, symbol.as_bytes());
        match stack {
            Some(n) => {
                h.update(&[1]);
                h.update(&n.to_le_bytes());
            }
            None => h.update(&[0]),
        }
        h.update(&(entries.len() as u64).to_le_bytes());
        for (m, e) in entries {
            put(&mut h, m.as_bytes());
            put(&mut h, e.as_bytes());
        }
        h.update(&[explain_tag, u8::from(optimize)]);
        cache.join("native-answers").join(format!("x86-{}.bin", hex(&h.finish())))
    }

    pub(crate) fn load(path: &Path) -> Option<Self> {
        let raw = std::fs::read(path).ok()?;
        let memo = Self::decode(&raw)?;
        if let Ok(file) = std::fs::File::options().append(true).open(path) {
            let _ = file.set_modified(SystemTime::now());
        }
        Some(memo)
    }

    pub(crate) fn save(&self, path: &Path) -> std::io::Result<()> {
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        let buf = self.encode();
        static X86_PARTIAL_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = X86_PARTIAL_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let partial = path.with_extension(format!("{}.{n}.partial", std::process::id()));
        std::fs::write(&partial, &buf)?;
        std::fs::rename(&partial, path)?;
        Ok(())
    }

    fn encode(&self) -> Vec<u8> {
        let write_bytes = |buf: &mut Vec<u8>, bytes: &[u8]| {
            buf.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            buf.extend_from_slice(bytes);
        };
        let mut buf = Vec::with_capacity(
            X86_MEMO_MAGIC.len()
                + self.certificate_module.len()
                + self.certificate_text.len()
                + self.explain_out.len()
                + self.bytes.len()
                + 256,
        );
        buf.extend_from_slice(X86_MEMO_MAGIC);
        write_bytes(&mut buf, self.certificate_module.as_bytes());
        write_bytes(&mut buf, self.certificate_text.as_bytes());
        write_bytes(&mut buf, &self.explain_out);
        write_bytes(&mut buf, &self.bytes);
        buf.extend_from_slice(&(self.exported.len() as u32).to_le_bytes());
        for (sym, sig, offset) in &self.exported {
            write_bytes(&mut buf, sym.as_bytes());
            buf.extend_from_slice(&(sig.kinds.len() as u32).to_le_bytes());
            for &kind in &sig.kinds {
                let tag = match kind {
                    heather_cli::linked::Kind::Word => 0u8,
                    heather_cli::linked::Kind::Span => 1u8,
                    heather_cli::linked::Kind::SpanMut => 2u8,
                };
                buf.push(tag);
            }
            buf.extend_from_slice(&sig.stack.to_le_bytes());
            buf.extend_from_slice(&(sig.results as u64).to_le_bytes());
            buf.extend_from_slice(&(*offset as u64).to_le_bytes());
        }
        buf
    }

    fn decode(raw: &[u8]) -> Option<Self> {
        if !raw.starts_with(X86_MEMO_MAGIC) {
            return None;
        }
        let mut at = X86_MEMO_MAGIC.len();
        let read_u32 = |at: &mut usize| -> Option<u32> {
            let slice = raw.get(*at..*at + 4)?;
            *at += 4;
            Some(u32::from_le_bytes(slice.try_into().ok()?))
        };
        let read_u64 = |at: &mut usize| -> Option<u64> {
            let slice = raw.get(*at..*at + 8)?;
            *at += 8;
            Some(u64::from_le_bytes(slice.try_into().ok()?))
        };
        let read_bytes = |at: &mut usize| -> Option<Vec<u8>> {
            let len = read_u32(at)? as usize;
            let slice = raw.get(*at..*at + len)?;
            *at += len;
            Some(slice.to_vec())
        };
        let read_string = |at: &mut usize| -> Option<String> {
            String::from_utf8(read_bytes(at)?).ok()
        };
        let certificate_module = read_string(&mut at)?;
        let certificate_text = read_string(&mut at)?;
        let explain_out = read_bytes(&mut at)?;
        let bytes = read_bytes(&mut at)?;
        let exp_count = read_u32(&mut at)? as usize;
        let mut exported = Vec::with_capacity(exp_count);
        for _ in 0..exp_count {
            let sym = read_string(&mut at)?;
            let klen = read_u32(&mut at)? as usize;
            let kbytes = raw.get(at..at + klen)?;
            at += klen;
            let mut kinds = Vec::with_capacity(klen);
            for &b in kbytes {
                kinds.push(match b {
                    0 => heather_cli::linked::Kind::Word,
                    1 => heather_cli::linked::Kind::Span,
                    2 => heather_cli::linked::Kind::SpanMut,
                    _ => return None,
                });
            }
            let stack = read_u64(&mut at)?;
            let results = usize::try_from(read_u64(&mut at)?).ok()?;
            let offset = usize::try_from(read_u64(&mut at)?).ok()?;
            exported.push((sym, heather_cli::linked::Signature { kinds, stack, results }, offset));
        }
        (at == raw.len()).then_some(Self {
            certificate_module,
            certificate_text,
            explain_out,
            bytes,
            exported,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn store(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("heather-answers-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    // A read is answered from the store only when everything before it is
    // the same text: the sources, each module defined, the name read. A
    // remembered answer elaborates nothing, so a module that would not
    // elaborate is not noticed; a changed module is a miss and is.
    #[test]
    fn an_answer_is_remembered_only_over_the_same_text() {
        let dir = store("same-text");
        let elab = Elaborator::with_prelude().unwrap();
        let sources = [("m", "fn f() → Nat { 1 }")];
        let one = "fn x() → List<Nat> { Cons(1, Cons(2, Nil)) }";
        let read = |answers: &Answers, text: &str| {
            let mut reading = Reading::new(&elab, answers);
            reading.define("probe_a", &format!("inductive List<A> {{ Nil, Cons(head: A, tail: List<A>) }}\n{text}"));
            reading.read("probe_a::x")
        };
        let first = Answers::new(Some(&dir), sources);
        assert_eq!(read(&first, one), Ok(vec![1, 2]));
        assert_eq!(first.counts(), (0, 1));
        // Nothing is kept until the caller says what it stood on checked.
        assert_eq!(read(&Answers::new(Some(&dir), sources), one), Ok(vec![1, 2]));
        first.save().unwrap();

        let again = Answers::new(Some(&dir), sources);
        assert_eq!(read(&again, one), Ok(vec![1, 2]));
        assert_eq!(again.counts(), (1, 0));
        // Another module before the read: a miss.
        let other = "fn x() → List<Nat> { Cons(3, Nil) }";
        assert_eq!(read(&again, other), Ok(vec![3]));
        assert_eq!(again.counts(), (1, 1));
        // Another source: a miss, and the module's error is the read's.
        let changed = Answers::new(Some(&dir), [("m", "fn f() → Nat { 2 }")]);
        let refused = read(&changed, "fn x() → List<Nat> { undefined_name }");
        assert!(refused.as_ref().is_err_and(|why| why.contains("undefined_name")), "{refused:?}");
        assert_eq!(changed.counts(), (0, 0));
        // Without a store nothing is remembered.
        let none = Answers::new(None, sources);
        assert_eq!(read(&none, one), Ok(vec![1, 2]));
        none.save().unwrap();
        assert_eq!(none.counts(), (0, 1));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn elf_answers_round_trips_and_recovers_from_corruption() {
        let dir = store("elf-roundtrip");
        let sources = [("mod_a", "fn a() -> Nat { 1 }"), ("mod_b", "fn b() -> Nat { 2 }")];

        // 1. Record values, save, and reload under the same key.
        let mut first = ElfAnswers::new(Some(&dir), sources, "cat_source", "s=0");
        assert!(first.get("head").is_none());
        first.record("head", vec![10, 20, 30]);
        first.record("bytes", vec![0x90, 0xc3]);
        first.save().unwrap();

        let reloaded = ElfAnswers::new(Some(&dir), sources, "cat_source", "s=0");
        assert_eq!(reloaded.get("head"), Some(&[10, 20, 30][..]));
        assert_eq!(reloaded.get("bytes"), Some(&[0x90, 0xc3][..]));
        assert!(reloaded.get("missing").is_none());
        // Clean save is a no-op and succeeds.
        reloaded.save().unwrap();

        // 2. Changed source text or symbol misses the cache.
        let diff_sym = ElfAnswers::new(Some(&dir), sources, "other_tool", "s=0");
        assert!(diff_sym.get("head").is_none());
        let diff_src = ElfAnswers::new(
            Some(&dir),
            [("mod_a", "fn a() -> Nat { 9 }"), ("mod_b", "fn b() -> Nat { 2 }")],
            "cat_source",
            "s=0",
        );
        assert!(diff_src.get("head").is_none());

        // 3. Corrupt file falls back cleanly to empty rather than erroring.
        let file = std::fs::read_dir(dir.join("native-answers"))
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .find(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("elf-")))
            .expect("saved elf answers file");
        std::fs::write(&file, b"HELF1\0\xff\xff").unwrap();
        let corrupt = ElfAnswers::new(Some(&dir), sources, "cat_source", "s=0");
        assert!(corrupt.get("head").is_none());

        // 4. `None` cache dir never writes to disk.
        let mut disabled = ElfAnswers::new(None, sources, "cat_source", "s=0");
        disabled.record("head", vec![1]);
        disabled.save().unwrap();

        // 5. `new_owned` keys by function, budget, and sources under `owned-*.bin`.
        let mut owned = ElfAnswers::new_owned(Some(&dir), sources, "ident_end", 1 << 20);
        owned.record("oc_bytes", vec![0x90, 0xc3]);
        owned.save().unwrap();
        let owned_hit = ElfAnswers::new_owned(Some(&dir), sources, "ident_end", 1 << 20);
        assert_eq!(owned_hit.get("oc_bytes"), Some(&[0x90, 0xc3][..]));
        let owned_diff_budget = ElfAnswers::new_owned(Some(&dir), sources, "ident_end", 65536);
        assert!(owned_diff_budget.get("oc_bytes").is_none());
        let owned_diff_fn = ElfAnswers::new_owned(Some(&dir), sources, "untab", 1 << 20);
        assert!(owned_diff_fn.get("oc_bytes").is_none());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn compile_x86_memo_round_trips_and_recovers_from_corruption() {
        use heather_cli::linked::{Kind, Signature};

        let dir = store("x86-memo-roundtrip");
        let keys = vec![
            ("logic".to_string(), heather_cache::sha256::sha256(b"logic src")),
            ("prog".to_string(), heather_cache::sha256::sha256(b"prog src")),
        ];
        let entries = vec![("prog".to_string(), "helper".to_string())];
        let memo = CompileX86Memo {
            certificate_module: "f_native_certificate".to_string(),
            certificate_text: "// cert\ntheorem ok(): True { trivial }\n".to_string(),
            explain_out: b"rule applied: fold_zero\n".to_vec(),
            bytes: vec![0x48, 0x89, 0xf8, 0xc3],
            exported: vec![
                ("f".to_string(), Signature { kinds: vec![Kind::Span, Kind::SpanMut, Kind::Word], stack: 72, results: 2 }, 16),
                ("helper".to_string(), Signature { kinds: vec![Kind::Word], stack: 24, results: 1 }, 0),
            ],
        };
        let path = CompileX86Memo::path(&dir, &keys, "prog", "f", "f", Some(4096), &entries, 1, true);
        assert!(CompileX86Memo::load(&path).is_none());
        memo.save(&path).unwrap();
        assert_eq!(CompileX86Memo::load(&path).as_ref(), Some(&memo));

        // Any parameter or source-hash change maps to a distinct path.
        assert_ne!(path, CompileX86Memo::path(&dir, &keys, "prog", "f", "f", None, &entries, 1, true));
        assert_ne!(path, CompileX86Memo::path(&dir, &keys, "prog", "f", "f", Some(4096), &entries, 2, true));
        assert_ne!(path, CompileX86Memo::path(&dir, &keys, "prog", "f", "f", Some(4096), &entries, 1, false));
        assert_ne!(path, CompileX86Memo::path(&dir, &keys, "prog", "f", "g", Some(4096), &entries, 1, true));
        assert_ne!(path, CompileX86Memo::path(&dir, &keys, "prog", "f", "f", Some(4096), &[], 1, true));
        let mut alt_keys = keys.clone();
        alt_keys[1].1 = heather_cache::sha256::sha256(b"prog src edited");
        assert_ne!(path, CompileX86Memo::path(&dir, &alt_keys, "prog", "f", "f", Some(4096), &entries, 1, true));

        // Corrupt or truncated files fall back cleanly to `None`.
        std::fs::write(&path, b"HX861\0\xff\xff").unwrap();
        assert!(CompileX86Memo::load(&path).is_none());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
