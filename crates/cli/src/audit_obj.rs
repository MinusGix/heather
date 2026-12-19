//! `heather audit-obj <file.o | dir>...`: the verification explorer of
//! docs/native/verified-drop-in-equivalence-design.md §5 (stage D5), held
//! to what is actually checked.
//!
//! Every function an ELF relocatable object defines is put in exactly one
//! class, and the classes never blur lifting with verification:
//!
//! - **Proved drop-in**: a proof module declared for the symbol (a
//!   `// audit-obj:` header, below) checks with `--deny-axioms` over the
//!   module `lift-obj` writes for *these* bytes. The report names the
//!   contract theorem and the claim its author wrote; the kernel checked
//!   the theorem, and a reader still owns whether its statement is the one
//!   they want.
//! - **Lifted (bytes only)**: the untrusted decoder proposed a program and
//!   the kernel checked `assemble(no_fills(), prog, Nil) = bytes` by
//!   evaluation. That says the model *steps* these bytes; it says nothing
//!   about what they compute. (A one-block leaf also gets lift-obj's
//!   register-effect `Site::Returns`, its effect stated as the block's own
//!   execution: still no specification.) A declared proof the kernel
//!   refused leaves the symbol here, with the refusal.
//! - **Gray**: not lifted. Each symbol carries its blockers (every
//!   relocation, and the decoder's first refusal; bytes after a refusal are
//!   not examined, because an x86 instruction's length is not known without
//!   modelling it), and the census groups them by kind and form.
//!
//! The report closes with the model and trust boundary: what a proof here
//! covers and what stays outside the model.
//!
//! A proof module declares what it proves in its first comment lines:
//!
//! ```text
//! // audit-obj: symbol=sum_bytes name=c_sum contract=c_sum_refines paths=lib/std,lib,examples/owned-native
//! // audit-obj-claim: returns byte_sum(xs) (= owned fn sum_bytes) for xs readable at RDI, length in RSI
//! ```
//!
//! `name` is the prefix the proof imports the lifted module under
//! (`lift-obj --name`), `paths` the extra search paths it needs. A header
//! whose contract is not a theorem of the file, or whose file does not
//! import the lifted module and name its `<name>_prog()`, is not counted.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::color;
use crate::lift_obj::{self, Refusal};

const USAGE: &str = "usage: heather audit-obj <file.o | dir>... [--json | --tsv] [--proofs <dir>]... [--no-check] [--work <dir>] [--cache-dir <dir>] [--accept-stale-images]";

/// What the kernel established for one symbol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    /// A declared proof checked with `--deny-axioms`.
    Proved,
    /// Encoder-checked bytes: the model steps them; nothing proved of what
    /// they compute.
    Lifted,
    /// `--no-check`: the untrusted decoder accepted, the kernel never ran.
    Decoded,
    /// The decoder accepted but the kernel refused its module: a lifter bug,
    /// never a lift.
    KernelRefused,
    Gray,
}

impl Status {
    fn label(self) -> &'static str {
        match self {
            Status::Proved => "PROVED DROP-IN",
            Status::Lifted => "LIFTED (bytes only)",
            Status::Decoded => "DECODED (not checked)",
            Status::KernelRefused => "REFUSED BY KERNEL",
            Status::Gray => "GRAY",
        }
    }
    fn key(self) -> &'static str {
        match self {
            Status::Proved => "proved",
            Status::Lifted => "lifted",
            Status::Decoded => "decoded",
            Status::KernelRefused => "kernel-refused",
            Status::Gray => "gray",
        }
    }
}

/// Why a symbol is gray: one relocation, or the decoder's refusal.
struct Blocker {
    category: &'static str,
    /// The census groups by `(category, form)`.
    form: String,
    offset: usize,
    bytes: String,
}

struct Proof {
    file: PathBuf,
    contract: String,
    claim: String,
}

struct Entry {
    object: usize,
    symbol: String,
    size: usize,
    status: Status,
    /// For a lifted symbol: lift-obj's own register-effect contract.
    effect_contract: bool,
    features: Vec<&'static str>,
    blockers: Vec<Blocker>,
    /// The proof that holds (`Proved`) or the one the kernel refused.
    proof: Option<Proof>,
    note: String,
    module: Option<PathBuf>,
}

struct Object {
    path: String,
    digest: String,
}

struct Declared {
    file: PathBuf,
    source: String,
    symbol: String,
    name: String,
    contract: String,
    paths: Vec<String>,
    claim: String,
}

/// A directory used for generated audit modules.  Every child is opened
/// relative to this directory, and files are created exclusively: a stale
/// path or a symlink is an error, never an overwrite target.
struct OutputDir {
    path: PathBuf,
    #[cfg(unix)]
    dir: std::fs::File,
}

fn output_component(name: &str) -> std::io::Result<()> {
    let mut components = Path::new(name).components();
    let one_normal = matches!(components.next(), Some(std::path::Component::Normal(part)) if part == std::ffi::OsStr::new(name));
    if one_normal && components.next().is_none() {
        Ok(())
    } else {
        Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "generated output name is not one path component"))
    }
}

#[cfg(unix)]
impl OutputDir {
    fn open(path: &Path) -> std::io::Result<Self> {
        use std::os::unix::fs::OpenOptionsExt as _;

        std::fs::create_dir_all(path)?;
        let dir = std::fs::OpenOptions::new().read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC).open(path)?;
        Ok(Self { path: path.to_path_buf(), dir })
    }

    #[allow(unsafe_code)]
    fn create_dir(&self, name: &str) -> std::io::Result<Self> {
        use std::os::fd::{AsRawFd as _, FromRawFd as _};

        output_component(name)?;
        let name = std::ffi::CString::new(name)
            .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "generated output name contains NUL"))?;
        // SAFETY: `name` is a live NUL-terminated component and `self.dir`
        // owns a live directory descriptor for both descriptor-relative calls.
        if unsafe { libc::mkdirat(self.dir.as_raw_fd(), name.as_ptr(), 0o700 as libc::mode_t) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        let fd = unsafe {
            libc::openat(self.dir.as_raw_fd(), name.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
        };
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        // SAFETY: `openat` returned a new owned descriptor on success.
        let dir = unsafe { std::fs::File::from_raw_fd(fd) };
        Ok(Self { path: self.path.join(name.to_string_lossy().as_ref()), dir })
    }

    #[allow(unsafe_code)]
    fn write(&self, name: &str, contents: &[u8]) -> std::io::Result<PathBuf> {
        use std::os::fd::{AsRawFd as _, FromRawFd as _};

        output_component(name)?;
        let name = std::ffi::CString::new(name)
            .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "generated output name contains NUL"))?;
        // O_EXCL refuses existing regular files and symlinks; openat keeps the
        // lookup beneath the already-open directory rather than re-walking it.
        // SAFETY: `name` is a live NUL-terminated component and `self.dir`
        // owns a live directory descriptor for the duration of the call.
        let fd = unsafe {
            libc::openat(self.dir.as_raw_fd(), name.as_ptr(),
                libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                0o600 as libc::mode_t)
        };
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        // SAFETY: `openat` returned a new owned descriptor on success.
        let mut file = unsafe { std::fs::File::from_raw_fd(fd) };
        std::io::Write::write_all(&mut file, contents)?;
        Ok(self.path.join(name.to_string_lossy().as_ref()))
    }
}

#[cfg(not(unix))]
impl OutputDir {
    fn open(path: &Path) -> std::io::Result<Self> {
        std::fs::create_dir_all(path)?;
        let kind = std::fs::symlink_metadata(path)?.file_type();
        if kind.is_symlink() || !kind.is_dir() {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "work path is not a directory"));
        }
        Ok(Self { path: path.to_path_buf() })
    }

    fn create_dir(&self, name: &str) -> std::io::Result<Self> {
        output_component(name)?;
        let path = self.path.join(name);
        std::fs::create_dir(&path)?;
        Self::open(&path)
    }

    fn write(&self, name: &str, contents: &[u8]) -> std::io::Result<PathBuf> {
        output_component(name)?;
        let path = self.path.join(name);
        let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(&path)?;
        std::io::Write::write_all(&mut file, contents)?;
        Ok(path)
    }
}

#[derive(PartialEq)]
enum Format { Table, Json, Tsv }

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };
    let mut inputs = Vec::new();
    let mut format = Format::Table;
    let mut proof_dirs = Vec::new();
    let mut check = true;
    let mut work = None;
    let mut cache: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        let value = |it: &mut std::slice::Iter<'_, String>| it.next().cloned();
        match arg.as_str() {
            "--json" => format = Format::Json,
            "--tsv" => format = Format::Tsv,
            "--no-check" => check = false,
            "--accept-stale-images" => cache.push(arg.clone()),
            "--proofs" | "--work" | "--cache-dir" => {
                let Some(v) = value(&mut it) else { eprintln!("{USAGE}"); return ExitCode::from(2) };
                match arg.as_str() {
                    "--proofs" => proof_dirs.push(PathBuf::from(v)),
                    "--work" => work = Some(PathBuf::from(v)),
                    _ => { cache.push(arg.clone()); cache.push(v) }
                }
            }
            a if a.starts_with('-') => { eprintln!("{USAGE}"); return ExitCode::from(2) }
            _ => inputs.push(PathBuf::from(arg)),
        }
    }
    if inputs.is_empty() {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    if !cache.iter().any(|a| a == "--cache-dir") {
        cache.insert(0, "--cache".into());
    }
    let mut files = Vec::new();
    for input in &inputs {
        if let Err(e) = collect_objects(input, &mut files) {
            return fail(format!("{}: {e}", input.display()));
        }
    }
    if files.is_empty() {
        return fail("no `.o` files to audit".into());
    }
    let mut declared = Vec::new();
    for dir in &proof_dirs {
        if let Err(e) = collect_proofs(dir, &mut declared) {
            return fail(format!("{}: {e}", dir.display()));
        }
    }
    let keep = work.is_some();
    let work = work.unwrap_or_else(|| {
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        std::env::temp_dir().join(format!("heather-audit-obj-{}-{nonce}", std::process::id()))
    });
    let output = match OutputDir::open(&work) {
        Ok(output) => output,
        Err(e) => return fail(format!("{}: {e}", work.display())),
    };

    // Read and lift every function.
    let mut objects = Vec::new();
    let mut entries: Vec<Entry> = Vec::new();
    for file in &files {
        let bytes = match std::fs::read(file) {
            Ok(b) => b,
            Err(e) => return fail(format!("{}: {e}", file.display())),
        };
        let names = match lift_obj::functions(&bytes) {
            Ok(n) => n,
            Err(e) => return fail(format!("{}: {e}", file.display())),
        };
        let object = objects.len();
        let base = file.file_name().map_or_else(|| file.display().to_string(), |n| n.to_string_lossy().into_owned());
        let digest = heather_cache::sha256::hex(&heather_cache::sha256::sha256(&bytes));
        objects.push(Object { path: file.display().to_string(), digest: digest.clone() });
        for (symbol_index, symbol) in names.into_iter().enumerate() {
            let mut entry = Entry { object, symbol: symbol.clone(), size: 0, status: Status::Gray, effect_contract: false, features: Vec::new(),
                blockers: Vec::new(), proof: None, note: String::new(), module: None };
            let found = match lift_obj::read_symbol(&bytes, &symbol) {
                Ok(f) => f,
                Err(e) => { entry.note = e; entries.push(entry); continue }
            };
            entry.size = found.bytes.len();
            for r in &found.relocations {
                let at = r.offset as usize;
                entry.blockers.push(Blocker { category: "relocation", form: relocation_form(r.kind), offset: at,
                    bytes: format!("{} → `{}`", lift_obj::hex_bytes(&found.bytes[at..(at + 4).min(found.bytes.len())]), r.target) });
            }
            match lift_obj::lift(&found.bytes) {
                Err(refusal) => entry.blockers.push(blocker(&refusal, &found.bytes)),
                // Bytes a relocation fills are a placeholder: a lift of them
                // is a lift of the placeholder, never of the linked code.
                Ok(_) if !found.relocations.is_empty() => {}
                Ok(lifted) => {
                    let prefix = format!("obj{object}_fn{symbol_index}");
                    let text = lift_obj::module_text(&prefix, &symbol, &base, &digest, &found, &lifted);
                    let module_name = format!("{prefix}.hthr");
                    let module = match output.write(&module_name, text.as_bytes()) {
                        Ok(module) => module,
                        Err(e) => return fail(format!("{}: {e}", work.join(module_name).display())),
                    };
                    entry.status = if check { Status::Lifted } else { Status::Decoded };
                    entry.effect_contract = lifted.has_effect_contract();
                    entry.features = lifted.features();
                    entry.note = format!("{} items", lifted.len());
                    entry.module = Some(module);
                    // Declared proofs, checked against the module for these bytes.
                    for (proof_index, d) in declared.iter().filter(|d| d.symbol == symbol).enumerate() {
                        let dir_name = format!("proof_{object}_{symbol_index}_{proof_index}");
                        let dir = match output.create_dir(&dir_name) {
                            Ok(dir) => dir,
                            Err(e) => return fail(format!("{}: {e}", work.join(dir_name).display())),
                        };
                        let module_name = format!("{}.hthr", d.name);
                        let text = lift_obj::module_text(&d.name, &symbol, &base, &digest, &found, &lifted);
                        if let Err(e) = dir.write(&module_name, text.as_bytes()) {
                            return fail(format!("{}: {e}", dir.path.join(module_name).display()));
                        }
                        let proof_name = match d.file.file_name().and_then(|name| name.to_str()) {
                            Some(name) => name,
                            None => return fail(format!("{}: proof file name is not UTF-8", d.file.display())),
                        };
                        let copied = match dir.write(proof_name, d.source.as_bytes()) {
                            Ok(copied) => copied,
                            Err(e) => return fail(format!("{}: {e}", dir.path.join(proof_name).display())),
                        };
                        entry.proof = Some(Proof { file: d.file.clone(), contract: d.contract.clone(), claim: d.claim.clone() });
                        if !check {
                            entry.note = format!("proof `{}` declared, not checked (--no-check)", d.contract);
                            continue;
                        }
                        let mut paths: Vec<PathBuf> = vec![dir.path.clone()];
                        paths.extend(d.paths.iter().map(PathBuf::from));
                        let out = kernel_check(&cache, &paths, &[copied]);
                        match out {
                            Ok(()) => {
                                entry.status = Status::Proved;
                                entry.note = format!("`{}` checked with --deny-axioms", d.contract);
                                break;
                            }
                            Err(said) => entry.note = format!("proof `{}` refused by the kernel: {}", d.contract, first_error(&said)),
                        }
                    }
                }
            }
            entries.push(entry);
        }
    }

    // The encoder checks, in one run, and one run each where that fails.
    if check {
        let modules: Vec<PathBuf> = entries.iter().filter(|e| e.status == Status::Lifted).filter_map(|e| e.module.clone()).collect();
        if !modules.is_empty() && kernel_check(&cache, &[], &modules).is_err() {
            for e in entries.iter_mut().filter(|e| e.status == Status::Lifted) {
                if let Some(m) = &e.module {
                    if let Err(said) = kernel_check(&cache, &[], &[m.clone()]) {
                        e.status = Status::KernelRefused;
                        e.note = format!("the kernel refused lift-obj's module: {}", first_error(&said));
                    }
                }
            }
        }
        // A proved symbol's encoder check ran inside its proof's module.
    }

    let report = match format {
        Format::Table => table(&objects, &entries, check),
        Format::Json => json(&objects, &entries, check),
        Format::Tsv => tsv(&objects, &entries),
    };
    print!("{report}");
    if !keep {
        let _ = std::fs::remove_dir_all(&work);
    }
    ExitCode::SUCCESS
}

fn collect_objects(path: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if path.is_dir() {
        let mut children: Vec<PathBuf> = std::fs::read_dir(path)?.filter_map(|e| e.ok().map(|e| e.path())).collect();
        children.sort();
        for child in children {
            if child.is_dir() || child.extension().is_some_and(|x| x == "o") {
                collect_objects(&child, out)?;
            }
        }
    } else {
        std::fs::metadata(path)?;
        out.push(path.to_path_buf());
    }
    Ok(())
}

/// The `// audit-obj:` headers of every `.hthr` under `dir`.
fn collect_proofs(dir: &Path, out: &mut Vec<Declared>) -> std::io::Result<()> {
    let mut children: Vec<PathBuf> = std::fs::read_dir(dir)?.filter_map(|e| e.ok().map(|e| e.path())).collect();
    children.sort();
    for child in children {
        if child.is_dir() {
            collect_proofs(&child, out)?;
            continue;
        }
        if !child.extension().is_some_and(|x| x == "hthr") {
            continue;
        }
        let text = std::fs::read_to_string(&child)?;
        let mut claim = String::new();
        let mut heads = Vec::new();
        for line in text.lines().take_while(|l| l.starts_with("//")) {
            if let Some(rest) = line.strip_prefix("// audit-obj-claim:") {
                claim = rest.trim().to_string();
            } else if let Some(rest) = line.strip_prefix("// audit-obj:") {
                let mut fields = std::collections::BTreeMap::new();
                for part in rest.split_whitespace() {
                    if let Some((k, v)) = part.split_once('=') {
                        fields.insert(k.to_string(), v.to_string());
                    }
                }
                heads.push(fields);
            }
        }
        for f in heads {
            let (Some(symbol), Some(name), Some(contract)) = (f.get("symbol"), f.get("name"), f.get("contract")) else { continue };
            if !proof_module_name(name) {
                return Err(std::io::Error::new(std::io::ErrorKind::InvalidData,
                    format!("{}: proof `name` must be one ASCII Heather identifier other than `self` or `super`, got `{name}`", child.display())));
            }
            // The contract must be a theorem of this file, not a name it imports.
            if !text.contains(&format!("theorem {contract}<")) && !text.contains(&format!("theorem {contract}(")) {
                continue;
            }
            // And it must be about the lifted module: imported, its program named.
            if !text.contains(&format!("import {name};")) || !text.contains(&format!("{name}_prog()")) {
                continue;
            }
            out.push(Declared { file: child.clone(), source: text.clone(), symbol: symbol.clone(), name: name.clone(), contract: contract.clone(),
                paths: f.get("paths").map(|p| p.split(',').filter(|s| !s.is_empty()).map(String::from).collect()).unwrap_or_default(),
                claim: claim.clone() });
        }
    }
    Ok(())
}

fn proof_module_name(name: &str) -> bool {
    !matches!(name, "self" | "super")
        && !name.is_empty()
        && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// `heather check --deny-axioms` in a child process: the kernel's verdict.
fn kernel_check(cache: &[String], paths: &[PathBuf], files: &[PathBuf]) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = Command::new(exe);
    cmd.args(["check", "--deny-axioms"]).args(cache);
    for p in paths {
        cmd.arg("-L").arg(p);
    }
    let out = cmd.args(files).output().map_err(|e| e.to_string())?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }
}

fn first_error(said: &str) -> String {
    let line = said.lines().find(|l| l.contains("error")).or_else(|| said.lines().find(|l| !l.trim().is_empty())).unwrap_or("(no output)");
    let line = line.trim();
    if line.chars().count() > 160 { format!("{}…", line.chars().take(160).collect::<String>()) } else { line.to_string() }
}

fn relocation_form(kind: u32) -> String {
    match kind {
        1 => "R_X86_64_64 (an absolute address)".into(),
        2 => "R_X86_64_PC32 (RIP-relative data or code)".into(),
        4 => "R_X86_64_PLT32 (a call or jump to another function)".into(),
        9 | 41 | 42 => "R_X86_64_GOTPCREL* (an address through the GOT)".into(),
        10 | 11 => "R_X86_64_32/32S (an absolute 32-bit address)".into(),
        k => format!("relocation type {k}"),
    }
}

/// The census's reading of a decoder refusal.
fn blocker(refusal: &Refusal, bytes: &[u8]) -> Blocker {
    let shown = |offset: usize, len: usize| lift_obj::hex_bytes(&bytes[offset.min(bytes.len())..(offset + len).min(bytes.len())]);
    match refusal {
        Refusal::Unmodelled { offset } => {
            let rest = &bytes[*offset..];
            let (category, form) = unmodelled_form(rest);
            Blocker { category, form, offset: *offset, bytes: shown(*offset, 8) }
        }
        Refusal::NotCanonical { offset, len, form, canonical } => Blocker { category: "non-canonical-encoding",
            form: format!("{} (model writes {})", form_head(form), lift_obj::hex_bytes(canonical)), offset: *offset, bytes: shown(*offset, *len) },
        Refusal::Lands { offset, target, why } => {
            let category = if *target >= bytes.len() { "external-jump" } else { "jump-into-instruction" };
            let kind = match bytes.get(*offset) { Some(0xe8) => "CALL", Some(0xe9 | 0xeb) => "JMP", _ => "JCC" };
            Blocker { category, form: format!("{kind} {why}"), offset: *offset, bytes: shown(*offset, 6) }
        }
        Refusal::Empty => Blocker { category: "empty", form: "no bytes".into(), offset: 0, bytes: String::new() },
    }
}

/// The constructor of a proposed form, without its operands.
fn form_head(form: &str) -> &str { form.split('(').next().unwrap_or(form) }

/// Unmodelled bytes: a category (an ABI feature where the bytes are one)
/// and the form, the mnemonic guess with the opcode bytes.
fn unmodelled_form(b: &[u8]) -> (&'static str, String) {
    let (prefix_len, rest) = match b.first() { Some(&x) if x & 0xf0 == 0x40 => (1, &b[1..]), _ => (0, b) };
    let op = rest.first().copied().unwrap_or(0);
    let second = rest.get(1).copied();
    // The opcode bytes, without the REX (which names registers, not forms).
    let opcode = match (op, second) {
        (0x0f, Some(s)) => format!("0f {s:02x}"),
        (0x66 | 0xf2 | 0xf3, Some(s)) => match rest.get(2) {
            Some(&t) if s == 0x0f || s & 0xf0 == 0x40 => format!("{op:02x} {s:02x} {t:02x}"),
            _ => format!("{op:02x} {s:02x}"),
        },
        _ => format!("{op:02x}"),
    };
    let _ = prefix_len;
    let reg = second.map(|m| m >> 3 & 7);
    // F3 (REX) 0F B8 / BC / BD: POPCNT, TZCNT, LZCNT, integer forms
    // behind the prefix SSE forms use.
    let after_prefix = match second { Some(0x40..=0x4f) => rest.get(2..4), _ => rest.get(1..3) };
    let bit_count = op == 0xf3 && matches!(after_prefix, Some([0x0f, 0xb8 | 0xbc | 0xbd]));
    let sse = !bit_count && matches!(op, 0x66 | 0xf2 | 0xf3) && matches!(second, Some(0x0f) | Some(0x40..=0x4f))
        || op == 0x0f && matches!(second, Some(0x10..=0x17 | 0x28..=0x2f | 0x50..=0x7f | 0xc2..=0xc6 | 0xd0..=0xff));
    let rm = second.map(|m| (m >> 6, m & 7));
    let (category, hint) = match (op, reg) {
        (0x50..=0x5f, _) | (0xc9, _) | (0xc8, _) => ("abi-stack-frame", if op == 0xc9 { "LEAVE" } else if op < 0x58 { "PUSH" } else { "POP" }),
        (0x81 | 0x83, Some(0 | 5)) if rm == Some((3, 4)) => ("abi-stack-frame", "ADD/SUB RSP, imm (a stack frame)"),
        (0xf0, _) => ("abi-concurrency", "a LOCK prefix (an atomic read-modify-write)"),
        (0x0f, _) if matches!(second, Some(0xb0 | 0xb1 | 0xc0 | 0xc1)) => ("abi-concurrency", "CMPXCHG/XADD"),
        (0x0f, _) if second == Some(0xaf) => ("unmodelled-opcode", "IMUL r, r/m"),
        (0x69 | 0x6b, _) => ("unmodelled-opcode", "IMUL r, r/m, imm"),
        (0x11 | 0x13 | 0x19 | 0x1b, _) => ("unmodelled-opcode", "ADC/SBB"),
        (0xf7, Some(2)) => ("unmodelled-opcode", "NOT"),
        (0xf7, Some(3)) => ("unmodelled-opcode", "NEG"),
        (0xf7, Some(5)) => ("unmodelled-opcode", "IMUL r/m (one operand)"),
        (0xff, Some(2 | 3)) => ("indirect-jump", "an indirect CALL"),
        (0xff, Some(4 | 5)) => ("indirect-jump", "an indirect JMP"),
        _ if bit_count => ("unmodelled-opcode", "POPCNT/TZCNT/LZCNT"),
        (0xa4..=0xaf, _) | (0xf3 | 0xf2, _) if !sse => ("abi-string-op", "a string operation or REP (reads DF)"),
        _ if sse => ("abi-sse", "an SSE/XMM form (caller-saved XMM state)"),
        _ => ("unmodelled-opcode", lift_obj::guess_mnemonic(b).unwrap_or("not recognised")),
    };
    (category, format!("{hint} [{opcode}]"))
}

// ---------------------------------------------------------------------------
// Reports

const BOUNDARY: &[(&str, &str)] = &[
    ("Modelled", "x86-64 integer forms in GNU `as` encodings (x86_64.hthr, x86_64_memory_operand.hthr): register and immediate ALU, \
        shifts, LEA, CMOVcc, SETcc, MOVZX/MOVSX, byte memory operands, word loads/stores, RSP-relative slots, JCC/JMP/CALL inside the \
        symbol, RET, SYSCALL; flags as the SDM defines them, an undefined flag never read; a single core."),
    ("Lifted means", "the kernel evaluated assemble(no_fills(), prog, Nil) = bytes: the model steps exactly these bytes. Nothing is \
        claimed about what they compute; a one-block leaf's register-effect Site::Returns restates the block, not a specification."),
    ("Proved means", "a declared proof module checked with --deny-axioms over the lifted module for these bytes. Its statement \
        (precondition, observed registers and memory) is the author's; read it. Equivalence with a Heather .o is that theorem composed \
        with compile-owned's EndToEnd certificate, which is not stated as one theorem here."),
    ("Assumed", "the bytes audited are the bytes that run (pinned by SHA-256 of the object); the caller meets the stated precondition; \
        the hardware implements the modelled instructions as the model says."),
    ("Not modelled: stack alignment", "System V's 16-byte RSP alignment at CALL is neither assumed nor checked; the contracts hold \
        for any RSP with the return address readable."),
    ("Not modelled: red zone", "the 128 bytes below RSP are not reserved: a contract says memory is untouched, so code that uses \
        the red zone is not proved by these contracts, and nothing proves an interrupt or signal handler leaves it alone."),
    ("Not modelled: SSE/x87", "XMM/YMM registers, MXCSR and x87 state are not in the machine state: SSE forms are gray, and a \
        contract says nothing about vector registers (all caller-saved under System V)."),
    ("Not modelled: concurrency", "one thread, sequential memory: no x86-TSO, LOCK, fences, or other writers to memory the code \
        reads during the call."),
    ("Not modelled: relocations", "a symbol with relocations is gray: its bytes hold placeholders the linker fills, so the code \
        that runs is not the code in the object."),
    ("Not modelled: C ABI shim", "argument passing beyond what a contract states (stack arguments, structs by value, varargs, \
        DF=0 on entry), and the adapter between C's signature and an owned fn's, are outside every proof."),
];

fn census(entries: &[Entry]) -> Vec<((&'static str, String), Vec<String>)> {
    let mut groups: std::collections::BTreeMap<(&'static str, String), Vec<String>> = std::collections::BTreeMap::new();
    for e in entries.iter().filter(|e| e.status == Status::Gray) {
        let mut seen = std::collections::BTreeSet::new();
        for b in &e.blockers {
            if seen.insert((b.category, b.form.clone())) {
                groups.entry((b.category, b.form.clone())).or_default().push(e.symbol.clone());
            }
        }
    }
    let mut out: Vec<_> = groups.into_iter().collect();
    out.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    out
}

fn counts(entries: &[Entry]) -> Vec<(Status, usize)> {
    [Status::Proved, Status::Lifted, Status::Decoded, Status::KernelRefused, Status::Gray].into_iter()
        .map(|s| (s, entries.iter().filter(|e| e.status == s).count())).collect()
}

fn detail(e: &Entry) -> String {
    match e.status {
        Status::Proved => {
            let p = e.proof.as_ref().unwrap();
            let claim = if p.claim.is_empty() { String::new() } else { format!(": {}", p.claim) };
            format!("{} ({}){claim}", p.contract, p.file.display())
        }
        Status::Lifted | Status::Decoded => {
            let mut parts = vec![if e.status == Status::Lifted { "encoder check passed; no functional contract proved".to_string() }
                else { "untrusted decoder only; kernel not run".to_string() }];
            if e.effect_contract && e.status == Status::Lifted { parts.push("register-effect Site::Returns only".into()) }
            if !e.features.is_empty() { parts.push(e.features.join(", ")) }
            if e.proof.is_some() && !e.note.ends_with("items") { parts.push(e.note.clone()) }
            parts.join("; ")
        }
        Status::KernelRefused => e.note.clone(),
        Status::Gray => match e.blockers.first() {
            None => e.note.clone(),
            Some(b) => {
                let more = if e.blockers.len() > 1 { format!(" (+{} more)", e.blockers.len() - 1) } else { String::new() };
                format!("{} at {:#x}: {} [{}]{more}", b.category, b.offset, b.form, b.bytes)
            }
        },
    }
}

fn table(objects: &[Object], entries: &[Entry], check: bool) -> String {
    let mut t = String::new();
    let _ = writeln!(t, "heather audit-obj: {} object{}, {} function{}", objects.len(), if objects.len() == 1 { "" } else { "s" },
        entries.len(), if entries.len() == 1 { "" } else { "s" });
    let width = entries.iter().map(|e| e.symbol.len()).max().unwrap_or(6).max(6);
    for (k, o) in objects.iter().enumerate() {
        let _ = writeln!(t, "\n{} (sha256 {})", o.path, &o.digest[..16.min(o.digest.len())]);
        let _ = writeln!(t, "  {:<width$}  {:>5}  {:<22}  {}", "SYMBOL", "BYTES", "STATUS", "DETAIL");
        for e in entries.iter().filter(|e| e.object == k) {
            let _ = writeln!(t, "  {:<width$}  {:>5}  {:<22}  {}", e.symbol, e.size, e.status.label(), detail(e));
        }
    }
    let _ = writeln!(t, "\nSummary: {}", counts(entries).iter().filter(|(_, n)| *n > 0)
        .map(|(s, n)| format!("{n} {}", s.label().to_lowercase())).collect::<Vec<_>>().join(", "));
    if !check {
        let _ = writeln!(t, "  (--no-check: no kernel ran; nothing above is lifted or proved)");
    }
    let groups = census(entries);
    if !groups.is_empty() {
        let _ = writeln!(t, "\nGray census (every relocation, and each function's first decoder refusal: bytes after it are not examined)");
        let _ = writeln!(t, "  {:>5}  {:<24}  {}", "FUNCS", "CATEGORY", "FORM — FUNCTIONS");
        for ((category, form), syms) in &groups {
            let _ = writeln!(t, "  {:>5}  {:<24}  {form} — {}", syms.len(), category, syms.join(", "));
        }
    }
    let _ = writeln!(t, "\nModel & trust boundary");
    for (k, v) in BOUNDARY {
        let _ = writeln!(t, "  {k}: {v}");
    }
    t
}

fn esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => { let _ = write!(out, "\\u{:04x}", c as u32); }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json(objects: &[Object], entries: &[Entry], check: bool) -> String {
    let mut t = String::from("{\n  \"kernel_checked\": ");
    t.push_str(if check { "true" } else { "false" });
    t.push_str(",\n  \"objects\": [");
    for (k, o) in objects.iter().enumerate() {
        let _ = write!(t, "{}\n    {{\"path\": {}, \"sha256\": {}, \"functions\": [", if k == 0 { "" } else { "," }, esc(&o.path), esc(&o.digest));
        for (n, e) in entries.iter().filter(|e| e.object == k).enumerate() {
            let _ = write!(t, "{}\n      {{\"symbol\": {}, \"bytes\": {}, \"status\": {}, \"effect_contract\": {}, \"features\": [{}], \"blockers\": [",
                if n == 0 { "" } else { "," }, esc(&e.symbol), e.size, esc(e.status.key()), e.effect_contract,
                e.features.iter().map(|f| esc(f)).collect::<Vec<_>>().join(", "));
            t.push_str(&e.blockers.iter().map(|b| format!("{{\"category\": {}, \"form\": {}, \"offset\": {}, \"bytes\": {}}}",
                esc(b.category), esc(&b.form), b.offset, esc(&b.bytes))).collect::<Vec<_>>().join(", "));
            t.push_str("], \"proof\": ");
            match &e.proof {
                Some(p) => { let _ = write!(t, "{{\"file\": {}, \"contract\": {}, \"claim\": {}, \"holds\": {}}}", esc(&p.file.display().to_string()),
                    esc(&p.contract), esc(&p.claim), e.status == Status::Proved); }
                None => t.push_str("null"),
            }
            let _ = write!(t, ", \"detail\": {}}}", esc(&detail(e)));
        }
        t.push_str("\n    ]}");
    }
    t.push_str("\n  ],\n  \"summary\": {");
    t.push_str(&counts(entries).iter().map(|(s, n)| format!("{}: {n}", esc(s.key()))).collect::<Vec<_>>().join(", "));
    t.push_str("},\n  \"census\": [");
    t.push_str(&census(entries).iter().map(|((c, f), syms)| format!("\n    {{\"category\": {}, \"form\": {}, \"functions\": [{}]}}",
        esc(c), esc(f), syms.iter().map(|s| esc(s)).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(","));
    t.push_str("\n  ],\n  \"boundary\": {");
    t.push_str(&BOUNDARY.iter().map(|(k, v)| format!("\n    {}: {}", esc(k), esc(v))).collect::<Vec<_>>().join(","));
    t.push_str("\n  }\n}\n");
    t
}

fn tsv(objects: &[Object], entries: &[Entry]) -> String {
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let mut t = String::from("object\tsymbol\tbytes\tstatus\tcategory\tdetail\n");
    for e in entries {
        let category = match e.status { Status::Gray => e.blockers.first().map_or("", |b| b.category), _ => "" };
        let _ = writeln!(t, "{}\t{}\t{}\t{}\t{}\t{}", clean(&objects[e.object].path), clean(&e.symbol), e.size, e.status.key(), category, clean(&detail(e)));
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_names_are_single_heather_identifiers() {
        for valid in ["c_sum", "A0", "_"] {
            assert!(proof_module_name(valid), "{valid}");
        }
        for invalid in ["", "../victim", "/tmp/victim", "a/b", r"a\b", "0name", "two::parts", "self", "super", "δ"] {
            assert!(!proof_module_name(invalid), "{invalid}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn output_dir_refuses_traversal_and_symlinks() {
        use std::os::unix::fs::symlink;

        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("heather-audit-output-{}-{nonce}", std::process::id()));
        let victim = root.with_extension("victim");
        let outside = root.with_extension("outside");
        std::fs::write(&victim, "unchanged").unwrap();
        std::fs::create_dir(&outside).unwrap();
        let output = OutputDir::open(&root).unwrap();

        symlink(&victim, root.join("linked.hthr")).unwrap();
        assert!(output.write("linked.hthr", b"changed").is_err());
        assert_eq!(std::fs::read_to_string(&victim).unwrap(), "unchanged");

        symlink(&outside, root.join("proof_0")).unwrap();
        assert!(output.create_dir("proof_0").is_err());
        assert!(std::fs::read_dir(&outside).unwrap().next().is_none());
        assert!(output.write("../escaped.hthr", b"changed").is_err());

        let module = output.write("valid_name.hthr", b"ordinary module").unwrap();
        assert_eq!(std::fs::read(module).unwrap(), b"ordinary module");
        drop(output);
        std::fs::remove_dir_all(root).unwrap();
        std::fs::remove_file(victim).unwrap();
        std::fs::remove_dir(outside).unwrap();
    }

    #[test]
    fn unmodelled_forms_are_grouped_by_kind() {
        assert_eq!(unmodelled_form(&[0x55, 0x48, 0x89, 0xe5]).0, "abi-stack-frame");
        assert_eq!(unmodelled_form(&[0x41, 0x54]).1, "PUSH [54]");
        assert_eq!(unmodelled_form(&[0xff, 0xe0]).0, "indirect-jump");
        assert_eq!(unmodelled_form(&[0x66, 0x0f, 0xef, 0xc0]).0, "abi-sse");
        assert_eq!(unmodelled_form(&[0xf3, 0x0f, 0x10, 0x07]).0, "abi-sse");
        assert_eq!(unmodelled_form(&[0xf3, 0xa4]).0, "abi-string-op");
        // GCC's __builtin_ctzl: TZCNT, an integer form behind F3 and REX.W.
        assert_eq!(unmodelled_form(&[0xf3, 0x48, 0x0f, 0xbc, 0xc9]), ("unmodelled-opcode", "POPCNT/TZCNT/LZCNT [f3 48 0f]".into()));
        assert_eq!(unmodelled_form(&[0xf3, 0x0f, 0xb8, 0xc1]).0, "unmodelled-opcode");
        assert_eq!(unmodelled_form(&[0x48, 0x11, 0xc0]).1, "ADC/SBB [11]");
        assert_eq!(unmodelled_form(&[0x48, 0x0f, 0xaf, 0x02]).1, "IMUL r, r/m [0f af]");
        assert_eq!(unmodelled_form(&[0x48, 0x83, 0xec, 0x08]).0, "abi-stack-frame");
        assert_eq!(unmodelled_form(&[0xf0, 0x48, 0x0f, 0xb1, 0x0f]).0, "abi-concurrency");
    }
}
