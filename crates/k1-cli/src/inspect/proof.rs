//! Kernel-checked `--proof <file.hthr>` verification for `heather inspect`.
//!
//! Checks the proof module through Heather's kernel (`k1-modules` / `k1-arena`,
//! plus optional `--replay`), inspects the kernel-checked `Segment` theorem
//! signatures directly (never text-scraping), evaluates `Native::answer(...)`
//! inside the checked arena, and asserts byte-for-byte identity with the target
//! ELF or `.a` archive on disk.

use crate::{Workspace, library, project};
use heather_k1::{Expr, Node, wire};
use heather_k1_modules::{
    Segment,
    files::{self, Roots},
};
use std::{collections::BTreeSet, path::Path, time::Instant};

use super::elf::{is_archive, sha256_hex};

/// Maximum kernel evaluation steps for unpacking `Native::answer(...)`.
const VERIFY_STEPS: u64 = 500_000_000;
const VERIFY_MODULE: &str = "the_inspect_verify_question";

#[derive(Debug, Clone)]
pub struct ProofVerification {
    pub proof_path: String,
    pub kind: String,
    pub target_decl: String,
    pub theorems: Vec<String>,
    pub exported_theorems: Vec<String>,
    pub notes_proved: bool,
    pub contract_proved: bool,
    pub header_abi_proved: bool,
    pub rust_abi_proved: bool,
    pub resources_proved: bool,
    pub axioms: Vec<String>,
    pub kernel_axioms: usize,
    pub replayed: bool,
    pub elapsed_ms: f64,
}

fn strip_pis(mut e: &Expr) -> &Expr {
    while let Node::Pi(_, body) = &**e {
        e = body;
    }
    e
}

fn const_name<'a>(seg: &'a Segment, e: &Expr) -> Option<&'a str> {
    match &**e {
        Node::Const(id, _) => seg.symbol(*id).map(|s| s.name.as_str()),
        _ => None,
    }
}

fn eq_sides(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &**strip_pis(e) {
        Node::SEq(_, a, b) | Node::Id(_, a, b) => Some((a, b)),
        _ => None,
    }
}

/// Extract `(head_name, last_arg_name)` from a kernel-checked type expression.
fn theorem_head_and_last_arg(seg: &Segment, ty: &Expr) -> (Option<String>, Option<String>) {
    let body = strip_pis(ty);
    let (head, args) = body.spine();
    let head_name = const_name(seg, head).map(str::to_string);
    let last_arg = args.last().and_then(|arg| const_name(seg, arg)).map(str::to_string);
    (head_name, last_arg)
}

/// Parse `ForeignAudit::<ns>::<member>` into `(ns, member)`.
fn split_foreign_audit_name(name: &str) -> Option<(&str, &str)> {
    let rest = name.strip_prefix("ForeignAudit::")?;
    let (ns, member) = rest.split_once("::")?;
    if ns.is_empty() || member.contains("::") {
        return None;
    }
    Some((ns, member))
}

/// Verify `Elf::Raw::func_bytes(ForeignAudit::object_bytes, _) = Option::Some(ForeignAudit::<ns>::func_bytes)`.
fn matches_func_in_object(seg: &Segment, ty: &Expr, ns: &str) -> bool {
    let Some((lhs, rhs)) = eq_sides(ty) else { return false };
    let (l_head, l_args) = lhs.spine();
    let (r_head, r_args) = rhs.spine();
    let l_ok = const_name(seg, l_head).is_some_and(|n| n.ends_with("Elf::Raw::func_bytes"))
        && l_args.first().and_then(|a| const_name(seg, a)) == Some("ForeignAudit::object_bytes");
    let expected_fb = format!("ForeignAudit::{ns}::func_bytes");
    let r_ok = const_name(seg, r_head).is_some_and(|n| n == "Some" || n.ends_with("::Some"))
        && r_args.last().and_then(|a| const_name(seg, a)) == Some(expected_fb.as_str());
    l_ok && r_ok
}

/// Verify `Code::bytes(ForeignAudit::<ns>::code) = ForeignAudit::<ns>::func_bytes`.
fn matches_code_bytes(seg: &Segment, ty: &Expr, ns: &str) -> bool {
    let Some((lhs, rhs)) = eq_sides(ty) else { return false };
    let (l_head, l_args) = lhs.spine();
    let expected_code = format!("ForeignAudit::{ns}::code");
    let expected_fb = format!("ForeignAudit::{ns}::func_bytes");
    let l_ok = const_name(seg, l_head).is_some_and(|n| n == "Code::bytes" || n.ends_with("::Code::bytes"))
        && l_args.last().and_then(|a| const_name(seg, a)) == Some(expected_code.as_str());
    let r_ok = const_name(seg, rhs) == Some(expected_fb.as_str());
    l_ok && r_ok
}

pub(super) fn unpack_answer_bytes(answer: heather_k1::Result<Option<heather_k1_modules::Number>>) -> Result<Vec<u8>, String> {
    let (words, _steps) = answer
        .map_err(|e| format!("kernel evaluation of proof bytes failed: {e:?}"))?
        .ok_or_else(|| "proof byte declaration did not evaluate to a Nat".to_string())?;
    let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    while bytes.last() == Some(&0) {
        bytes.pop();
    }
    bytes.pop();
    bytes.reverse();
    Ok(bytes)
}

fn is_valid_module_path(name: &str) -> bool {
    !name.is_empty()
        && name.split("::").all(|seg| {
            let mut chars = seg.chars();
            let Some(first) = chars.next() else { return false };
            (first.is_ascii_alphabetic() || first == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

const PROOF_MODULE: &str = "the_inspect_proof_module";

pub fn verify_certificate(
    target_path: &str,
    target_bytes: &[u8],
    proof_path: &str,
    root: Option<&str>,
    cache: Option<&Path>,
    allow_axioms: bool,
    replay: bool,
) -> Result<ProofVerification, String> {
    let start = Instant::now();
    let proof_p = Path::new(proof_path);
    if !proof_p.exists() {
        return Err(format!("{proof_path}: proof file does not exist"));
    }

    let lib_dir = library::find()?;
    let roots = if let Some(r) = root {
        Roots::new(Path::new(r), &Ok(lib_dir.clone()))?
    } else {
        let dir = proof_p.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        project::alone(dir)?
    };

    let answer_path = lib_dir.join("native/answer.hthr");
    let mut files = files::discover_every(&[proof_p, answer_path.as_path()], roots)?;

    let proof_canon = proof_p.canonicalize().ok();
    let entry_idx = files
        .iter()
        .position(|f| f.path == proof_p || f.path.canonicalize().ok() == proof_canon)
        .ok_or_else(|| format!("{proof_path}: could not identify proof module name"))?;

    if !is_valid_module_path(&files[entry_idx].name) {
        files[entry_idx].name = PROOF_MODULE.to_string();
    }
    let entry_module = files[entry_idx].name.clone();

    // Preserve entry flag only on the proof file itself so dependency tracking matches `heather check`.
    for (i, f) in files.iter_mut().enumerate() {
        f.entry = i == entry_idx;
    }

    let workspace = Workspace::new(cache, None)?;
    let opened = match workspace.open_checked(&files)? {
        Ok(opened) => opened,
        Err(failures) => return Err(format!("{proof_path}: proof failed kernel check:\n{}", failures.report())),
    };

    // Collect source and kernel axioms across the full dependency graph (identical to `heather check`).
    let mut axioms = Vec::new();
    let mut kernel_axioms = 0usize;
    let mut seen_paths = BTreeSet::new();
    for f in &files {
        if !seen_paths.insert(f.path.clone()) {
            continue;
        }
        if let Some(declared) = opened.declared.get(&f.name) {
            axioms.extend(declared.axioms.iter().cloned());
            let k_ax = opened
                .modules
                .get(&f.name)
                .map_or(declared.kernel_axioms, |seg| seg.kernel_axioms().max(declared.kernel_axioms));
            kernel_axioms += k_ax;
        }
    }
    let axiom_count = kernel_axioms.max(axioms.len());
    if !allow_axioms && axiom_count > 0 {
        let detail = if axioms.is_empty() {
            format!("{kernel_axioms} kernel axiom(s)")
        } else {
            format!("{} ({kernel_axioms} in kernel)", axioms.join(", "))
        };
        return Err(format!(
            "{proof_path}: certificate rests on axioms: {detail}. Pass --allow-axioms to accept certificates with axioms"
        ));
    }

    // Inspect kernel-checked theorem signatures directly from the checked Segment.
    let seg = opened
        .modules
        .get(&entry_module)
        .ok_or_else(|| format!("{proof_path}: checked segment missing for `{entry_module}`"))?;

    let target_is_archive = is_archive(target_bytes);
    let mut has_proof_file = false;
    let mut has_proof_archive = false;
    let mut has_foreign_obj_bytes = false;

    let mut standalone_made = None::<String>;
    let mut object_written = None::<String>;
    let mut archive_sound = None::<String>;
    let mut foreign_theorems = Vec::new();
    let mut foreign_safety_ns = BTreeSet::new();
    let mut foreign_slice_bound_ns = BTreeSet::new();
    let mut foreign_code_bound_ns = BTreeSet::new();
    let mut foreign_decode_bound_ns = BTreeSet::new();
    let mut exported_theorems = Vec::new();
    let mut notes_proved = false;
    let mut has_notes_read_thm = false;
    let mut contract_proved = false;
    let mut header_abi_proved = false;
    let mut rust_abi_proved = false;
    let mut resources_proved = false;

    for (idx, sig) in seg.declarations().iter().enumerate() {
        let name = sig.name.as_str();
        if name == "Proof::file" {
            has_proof_file = true;
        } else if name == "Proof::archive" {
            has_proof_archive = true;
        } else if name == "ForeignAudit::object_bytes" {
            has_foreign_obj_bytes = true;
        }
        if !sig.is_theorem() {
            continue;
        }
        let ty = seg.row_ty(idx).map_err(|e| format!("{proof_path}: failed to read signature of `{name}`: {e}"))?;
        let (head, last_arg) = theorem_head_and_last_arg(seg, ty);
        let head_str = head.as_deref().unwrap_or("");
        let last_str = last_arg.as_deref().unwrap_or("");

        if name == "Proof::made"
            && (head_str.starts_with("Native::Standalone::Made") || head_str.starts_with("Standalone::Made"))
            && last_str == "Proof::file"
        {
            if head_str.contains("WithNotes") {
                notes_proved = true;
            }
            standalone_made = Some(format!("{name} : {head_str}"));
        } else if name == "Proof::written" && head_str.starts_with("Native::FileMade") && last_str == "Proof::file" {
            object_written = Some(format!("{name} : {head_str}"));
        } else if name == "Proof::archive_symtab_sound" && head_str == "Native::ArchiveSound" && last_str == "Proof::archive" {
            archive_sound = Some(format!("{name} : {head_str}"));
        } else if name == "Proof::notes_read" && head_str == "Native::FileNotesRead" && last_str == "Proof::file" {
            notes_proved = true;
            has_notes_read_thm = true;
        } else if name == "Proof::contract_right" || name == "Proof::contract_is" {
            contract_proved = true;
        } else if name == "Proof::header_abi_sound" {
            header_abi_proved = true;
        } else if name == "Proof::rust_abi_sound" {
            rust_abi_proved = true;
        } else if name == "Proof::resource_prog_checked" && head_str.ends_with("ProgChecked") {
            resources_proved = true;
        } else if name.starts_with("Proof::") && name.ends_with("::exported") && head_str.contains("Elf::Exported") {
            exported_theorems.push(format!("{name} : {head_str}"));
        } else if let Some((ns, member)) = split_foreign_audit_name(name) {
            if member == "func_in_object" && matches_func_in_object(seg, ty, ns) {
                foreign_slice_bound_ns.insert(ns.to_string());
                foreign_theorems.push(format!("{name} : Elf::Raw::func_bytes = Some(func_bytes)"));
            } else if member == "code_bytes" && matches_code_bytes(seg, ty, ns) {
                foreign_code_bound_ns.insert(ns.to_string());
                foreign_theorems.push(format!("{name} : Code::bytes(code) = func_bytes"));
            } else if member == "code_right"
                && (head_str.contains("RightWith") || head_str.contains("AllRight"))
                && last_str == format!("ForeignAudit::{ns}::code")
            {
                foreign_decode_bound_ns.insert(ns.to_string());
                foreign_theorems.push(format!("{name} : {head_str}"));
            } else if head_str.contains("Safe")
                || head_str.contains("Eventually")
                || head_str.contains("Arrives")
            {
                foreign_safety_ns.insert(ns.to_string());
                foreign_theorems.push(format!("{name} : {head_str}"));
            }
        }
    }

    let (kind, target_decl, mut theorems) = if target_is_archive {
        let Some(arch_thm) = archive_sound else {
            return Err(format!(
                "{proof_path}: certificate does not prove `Proof::archive_symtab_sound : Native::ArchiveSound(..., Proof::archive)` for archive `{target_path}`"
            ));
        };
        if !has_proof_archive {
            return Err(format!("{proof_path}: certificate is missing `Proof::archive`"));
        }
        let mut thms = vec![arch_thm];
        if let Some(w) = object_written { thms.push(w); }
        ("archive".to_string(), "Proof::archive".to_string(), thms)
    } else if let Some(made_thm) = standalone_made {
        if !has_proof_file {
            return Err(format!("{proof_path}: certificate is missing `Proof::file`"));
        }
        ("executable".to_string(), "Proof::file".to_string(), vec![made_thm])
    } else if let Some(written_thm) = object_written {
        if !has_proof_file {
            return Err(format!("{proof_path}: certificate is missing `Proof::file`"));
        }
        ("object".to_string(), "Proof::file".to_string(), vec![written_thm])
    } else if has_foreign_obj_bytes && !foreign_safety_ns.is_empty() {
        for ns in &foreign_safety_ns {
            if !foreign_slice_bound_ns.contains(ns) {
                return Err(format!(
                    "{proof_path}: foreign-audit certificate for `{ns}` is missing kernel-proved `ForeignAudit::{ns}::func_in_object` binding `ForeignAudit::object_bytes` to `ForeignAudit::{ns}::func_bytes`"
                ));
            }
            if !foreign_code_bound_ns.contains(ns) {
                return Err(format!(
                    "{proof_path}: foreign-audit certificate for `{ns}` is missing kernel-proved `ForeignAudit::{ns}::code_bytes` binding `code` to `func_bytes`"
                ));
            }
            if !foreign_decode_bound_ns.contains(ns) {
                return Err(format!(
                    "{proof_path}: foreign-audit certificate for `{ns}` is missing kernel-proved `ForeignAudit::{ns}::code_right`"
                ));
            }
        }
        ("foreign-audit".to_string(), "ForeignAudit::object_bytes".to_string(), foreign_theorems)
    } else {
        return Err(format!(
            "{proof_path}: no recognized Heather ELF/archive/foreign-audit certificate theorem found in checked module `{entry_module}`"
        ));
    };

    if has_notes_read_thm {
        theorems.push("Proof::notes_read : Native::FileNotesRead".to_string());
    }

    // Evaluate `Native::answer(<target_decl>)` inside the checked kernel arena to obtain exact proved bytes.
    let q_head = format!("import native::answer;\nimport {entry_module};\n");
    let virtual_files = vec![files::Source {
        name: VERIFY_MODULE.to_string(),
        path: Path::new(VERIFY_MODULE).to_path_buf(),
        text: q_head.clone(),
        imports: vec!["native::answer".to_string(), entry_module.clone()],
        library: false,
        entry: true,
        refused: Vec::new(),
        ..Default::default()
    }];
    let extended = match workspace.extend_checked(&opened, &virtual_files)? {
        Ok(ext) => ext,
        Err(failures) => {
            return Err(format!("{proof_path}: failed to evaluate `{target_decl}` in kernel:\n{}", failures.report()));
        }
    };
    let eval_src = format!("{q_head}fn verify_target_bytes → ℕ {{ Native::answer({target_decl}) }}\n");
    let proved_bytes = extended
        .with_client(VERIFY_MODULE, |client| {
            let mut trial = client
                .elaborate(&eval_src)
                .map_err(|e| std::io::Error::other(format!("elaboration failed: {e}")))?;
            unpack_answer_bytes(trial.number(0, VERIFY_STEPS)).map_err(std::io::Error::other)
        })
        .map_err(|e| format!("{proof_path}: {e}"))?;

    if proved_bytes != target_bytes {
        let first_diff = proved_bytes
            .iter()
            .zip(target_bytes.iter())
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| proved_bytes.len().min(target_bytes.len()));
        return Err(format!(
            "{target_path}: BYTE MISMATCH against `{target_decl}` in `{proof_path}`!\n  disk:   {} bytes (sha256:{})\n  proved: {} bytes (sha256:{})\n  first differing byte offset: 0x{first_diff:x} ({first_diff})",
            target_bytes.len(),
            sha256_hex(target_bytes),
            proved_bytes.len(),
            sha256_hex(&proved_bytes),
        ));
    }

    // Optional independent arena wire replay (`--replay`).
    let mut replayed = false;
    if replay {
        let linked = opened
            .link(files.iter().map(|f| f.name.as_str()))
            .map_err(|e| format!("{proof_path}: linking for --replay failed: {e}"))?;
        let wire_bytes = wire::encode(&linked.decls)
            .map_err(|e| format!("{proof_path}: wire encoding for --replay failed: {e:?}"))?;
        let limits = wire::Limits {
            nodes: 32_000_000,
            elements: 64_000_000,
            offsets: 32_000_000,
            declarations: 250_000,
            fuel: u64::MAX,
        };
        let (_entries, replayed_axioms) =
            k1_arena::replay_with_interning(&wire_bytes, limits, true)
                .map_err(|e| format!("{proof_path}: kernel replay failed: {e:?}"))?;
        if !allow_axioms && replayed_axioms > 0 {
            return Err(format!(
                "{proof_path}: replay found {replayed_axioms} kernel axiom(s). Pass --allow-axioms to allow axioms"
            ));
        }
        kernel_axioms = kernel_axioms.max(replayed_axioms);
        replayed = true;
    }

    Ok(ProofVerification {
        proof_path: proof_path.to_string(),
        kind,
        target_decl,
        theorems,
        exported_theorems,
        notes_proved,
        contract_proved,
        header_abi_proved,
        rust_abi_proved,
        resources_proved,
        axioms,
        kernel_axioms,
        replayed,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
    })
}
