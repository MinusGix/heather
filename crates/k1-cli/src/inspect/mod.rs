//! `heather inspect`: inspect ELF64 objects, executables, static PIEs, and `.a` archives
//! using Heather's proved ELF64/Note/Archive specifications, verify `--proof <file.hthr>`
//! certificates byte-for-byte in the kernel, and audit foreign x86-64 `.o` functions.

pub mod audit;
pub mod elf;
pub mod proof;

use crate::args::Args;
use audit::{AuditClass, AuditOptions, AuditStatus, FunctionAudit, ObjectAuditReport, audit_object};
use elf::{
    ArchiveReport, ET_DYN, ET_EXEC, ET_REL, ElfReport, GNU_NOTE_NAME, HEATHER_NOTE_NAME,
    NT_GNU_ABI_TAG, NT_GNU_BUILD_ID, NT_GNU_PROPERTY_TYPE_0, NT_HEATHER_CONTRACT, NT_HEATHER_PROOF,
    NoteEntry, elf_type_name, error_detail, error_name, inspect_archive, inspect_elf, is_archive,
    machine_name,
};
use proof::{ProofVerification, verify_certificate};
use serde_json::{Map, Value, json};
use std::{fs, path::Path};

fn note_kind_label(note: &NoteEntry) -> String {
    if note.name_raw == HEATHER_NOTE_NAME {
        match note.kind {
            NT_HEATHER_CONTRACT => "NT_HEATHER_CONTRACT (1)".into(),
            NT_HEATHER_PROOF => "NT_HEATHER_PROOF (2)".into(),
            k => format!("HEATHER({k})"),
        }
    } else if note.name_raw == GNU_NOTE_NAME {
        match note.kind {
            NT_GNU_ABI_TAG => "NT_GNU_ABI_TAG (1)".into(),
            NT_GNU_BUILD_ID => "NT_GNU_BUILD_ID (3)".into(),
            NT_GNU_PROPERTY_TYPE_0 => "NT_GNU_PROPERTY_TYPE_0 (5)".into(),
            k => format!("GNU({k})"),
        }
    } else {
        format!("{}", note.kind)
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn elf_to_json(report: &ElfReport, show_notes: bool) -> Value {
    let header = report.header.as_ref().map(|h| {
        json!({
            "osabi": h.osabi,
            "e_type": h.e_type,
            "type_name": elf_type_name(h.e_type),
            "e_machine": h.e_machine,
            "machine_name": machine_name(h.e_machine),
            "e_entry": h.e_entry,
            "e_flags": h.e_flags,
            "e_phnum": h.e_phnum,
            "e_shnum": h.e_shnum,
        })
    });
    let contract = report.heather_contract.as_ref().map(|c| {
        let mut fields = Map::new();
        for (k, v) in &c.fields {
            fields.insert(k.clone(), Value::String(v.clone()));
        }
        let exports: Vec<Value> = c
            .exports
            .iter()
            .map(|(name, spec)| json!({ "name": name, "spec": spec }))
            .collect();
        json!({
            "version": c.version,
            "claim": c.claim,
            "kind": c.kind,
            "fields": fields,
            "exports": exports,
            "raw": c.raw,
        })
    });
    let notes: Vec<Value> = report
        .notes
        .iter()
        .map(|n| {
            let desc_utf8 = std::str::from_utf8(&n.desc).ok();
            let mut obj = Map::new();
            obj.insert("source".into(), json!(n.source));
            obj.insert("name".into(), json!(n.name));
            obj.insert("kind".into(), json!(n.kind));
            obj.insert("kind_label".into(), json!(note_kind_label(n)));
            obj.insert("descsz".into(), json!(n.desc.len()));
            if show_notes {
                if let Some(s) = desc_utf8 {
                    obj.insert("desc_utf8".into(), json!(s));
                } else {
                    obj.insert("desc_hex".into(), json!(hex_bytes(&n.desc)));
                }
            }
            Value::Object(obj)
        })
        .collect();

    json!({
        "kind": "elf64",
        "size": report.size,
        "sha256": report.sha256,
        "base_error": report.base_error,
        "deep_error": report.deep_error,
        "error_name": error_name(report.deep_error),
        "error_detail": error_detail(report.deep_error),
        "valid": report.deep_error == 0,
        "header": header,
        "security": {
            "pt_load_count": report.pt_load_count,
            "wx_clean": report.wx_clean,
            "rel_wx_clean": report.rel_wx_clean,
            "has_nx_stack": report.has_nx_stack,
            "has_gnu_stack_section": report.has_gnu_stack_section,
            "has_relro": report.has_relro,
            "has_interp": report.has_interp,
            "is_static_pie": report.is_static_pie,
        },
        "counts": {
            "symbols": report.symbols_count,
            "relas": report.relas_count,
            "dynamic": report.dynamic_count,
            "notes": report.notes_count,
            "groups": report.groups_count,
        },
        "defined_globals": report.defined_globals,
        "undefined_globals": report.undefined_globals,
        "has_heather_note": report.has_heather_note,
        "heather_contract": contract,
        "heather_proof_receipt": report.heather_proof_receipt,
        "notes": notes,
    })
}

fn verification_to_json(v: &ProofVerification) -> Value {
    let axiom_count = v.kernel_axioms.max(v.axioms.len());
    json!({
        "status": if axiom_count == 0 { "VERIFIED" } else { "VERIFIED_WITH_AXIOMS" },
        "proof_path": v.proof_path,
        "kind": v.kind,
        "target_decl": v.target_decl,
        "bytes_matched": true,
        "theorems": v.theorems,
        "exported_theorems": v.exported_theorems,
        "notes_proved": v.notes_proved,
        "contract_proved": v.contract_proved,
        "header_abi_proved": v.header_abi_proved,
        "rust_abi_proved": v.rust_abi_proved,
        "resources_proved": v.resources_proved,
        "axioms": v.axioms,
        "kernel_axioms": v.kernel_axioms,
        "replayed": v.replayed,
        "elapsed_ms": v.elapsed_ms,
    })
}

fn trust_badge(has_heather_note: bool, verification: Option<&ProofVerification>) -> String {
    match verification {
        Some(v) if v.kernel_axioms == 0 && v.axioms.is_empty() => format!(
            "VERIFIED ({}, 0 axioms, byte-for-byte match to `{}`{})",
            v.kind,
            v.target_decl,
            if v.replayed { ", replayed" } else { "" }
        ),
        Some(v) => format!(
            "VERIFIED WITH AXIOMS ({}, {} axiom(s), byte-for-byte match to `{}`{})",
            v.kind,
            v.kernel_axioms.max(v.axioms.len()),
            v.target_decl,
            if v.replayed { ", replayed" } else { "" }
        ),
        None if has_heather_note => {
            "UNVERIFIED CLAIM (embedded ELF note; pass --proof <file.hthr> to verify)".into()
        }
        None => "NO HEATHER NOTE (foreign binary or built without --note)".into(),
    }
}

fn print_verification(v: &ProofVerification) {
    println!("proof:      {}", v.proof_path);
    println!("  target:   {} (byte-for-byte match, {:.1} ms)", v.target_decl, v.elapsed_ms);
    for t in &v.theorems {
        println!("  theorem:  {t}");
    }
    for e in &v.exported_theorems {
        println!("  export:   {e}");
    }
    let mut extras = Vec::new();
    if v.notes_proved { extras.push("notes"); }
    if v.contract_proved { extras.push("contract"); }
    if v.header_abi_proved { extras.push("C header ABI"); }
    if v.rust_abi_proved { extras.push("Rust ABI"); }
    if v.resources_proved { extras.push("resources"); }
    if v.replayed { extras.push("kernel-replayed"); }
    if !extras.is_empty() {
        println!("  checked:  {}", extras.join(", "));
    }
    let axiom_count = v.kernel_axioms.max(v.axioms.len());
    if axiom_count > 0 {
        if v.axioms.is_empty() {
            println!("  axioms:   {} in kernel", v.kernel_axioms);
        } else {
            println!("  axioms:   {} ({} in kernel)", v.axioms.join(", "), v.kernel_axioms);
        }
    }
}

fn print_elf_human(path: &str, report: &ElfReport, show_notes: bool, verification: Option<&ProofVerification>) {
    println!("{path} ({} bytes, sha256:{})", report.size, report.sha256);
    println!("trust:      {}", trust_badge(report.has_heather_note, verification));
    if let Some(v) = verification {
        print_verification(v);
    }
    if report.deep_error != 0 {
        println!(
            "elf64:      INVALID (code {} {}: {})",
            report.deep_error,
            error_name(report.deep_error),
            error_detail(report.deep_error)
        );
        return;
    }
    let h = report.header.as_ref().expect("valid ELF has header");
    let kind_detail = match h.e_type {
        ET_REL => "relocatable object (ET_REL)",
        ET_EXEC if !report.has_interp => "static executable (ET_EXEC)",
        ET_EXEC => "dynamic executable (ET_EXEC)",
        ET_DYN if report.is_static_pie => "static PIE executable (ET_DYN, DF_1_PIE, no PT_INTERP)",
        ET_DYN if report.has_interp => "dynamic PIE / executable (ET_DYN, PT_INTERP)",
        ET_DYN => "shared object (ET_DYN)",
        _ => elf_type_name(h.e_type),
    };
    println!("elf64:      valid (deep code 0) — {kind_detail}, {} (e_machine={})", machine_name(h.e_machine), h.e_machine);
    if h.e_type != ET_REL {
        println!(
            "layout:     entry=0x{:x}, phdrs={} (PT_LOAD={}), shdrs={}",
            h.e_entry, h.e_phnum, report.pt_load_count, h.e_shnum
        );
        println!(
            "security:   W^X={}, NX-stack={}, RELRO={}, static={}",
            if report.wx_clean { "clean" } else { "VIOLATION (RWX PT_LOAD)" },
            if report.has_nx_stack { "yes (PT_GNU_STACK RW)" } else { "no" },
            if report.has_relro { "yes" } else { "no" },
            if !report.has_interp { "yes" } else { "no (PT_INTERP)" },
        );
    } else {
        println!("layout:     shdrs={}, phdrs={}", h.e_shnum, h.e_phnum);
        println!(
            "security:   W^X={}, NX-stack={}",
            if report.rel_wx_clean { "clean" } else { "VIOLATION (SHF_WRITE|SHF_EXECINSTR)" },
            if report.has_gnu_stack_section { "yes (.note.GNU-stack)" } else { "no" },
        );
    }
    println!(
        "tables:     symbols={}, relas={}, dynamic={}, notes={}, groups={}",
        report.symbols_count, report.relas_count, report.dynamic_count, report.notes_count, report.groups_count
    );
    if !report.defined_globals.is_empty() {
        let preview: Vec<_> = report.defined_globals.iter().take(12).cloned().collect();
        let more = if report.defined_globals.len() > 12 {
            format!(" (+{} more)", report.defined_globals.len() - 12)
        } else {
            String::new()
        };
        println!("exports:    {}{more}", preview.join(", "));
    }
    if !report.undefined_globals.is_empty() {
        let preview: Vec<_> = report.undefined_globals.iter().take(12).cloned().collect();
        let more = if report.undefined_globals.len() > 12 {
            format!(" (+{} more)", report.undefined_globals.len() - 12)
        } else {
            String::new()
        };
        println!("imports:    {} (SHN_UNDEF){more}", preview.join(", "));
    }
    if let Some(c) = &report.heather_contract {
        println!("contract:   {} (kind={}, claim={})", c.version, c.kind, c.claim);
        for (k, v) in &c.fields {
            println!("  {k}={v}");
        }
        for (name, spec) in &c.exports {
            println!("  export.{name}={spec}");
        }
    }
    if let Some(receipt) = &report.heather_proof_receipt {
        println!("receipt:    {receipt}");
    }
    if show_notes && !report.notes.is_empty() {
        println!("notes ({}):", report.notes.len());
        for note in &report.notes {
            println!("  [{}] name={:?} type={} ({} bytes)", note.source, note.name, note_kind_label(note), note.desc.len());
            if let Ok(text) = std::str::from_utf8(&note.desc)
                && text.bytes().all(|b| b == b'\n' || b == b'\r' || b == b'\t' || (0x20..0x7f).contains(&b))
            {
                for line in text.lines() {
                    println!("    {line}");
                }
            } else {
                println!("    hex: {}", hex_bytes(&note.desc));
            }
        }
    }
}

fn print_archive_human(path: &str, report: &ArchiveReport, show_notes: bool, verification: Option<&ProofVerification>) {
    let any_note = report.members.iter().any(|m| m.elf.has_heather_note);
    println!("{path} ({} bytes, sha256:{})", report.size, report.sha256);
    println!("trust:      {}", trust_badge(any_note, verification));
    if let Some(v) = verification {
        print_verification(v);
    }
    println!(
        "archive:    GNU/SysV ar, {} member(s), `/` symtab={} entries ({})",
        report.members.len(),
        report.symtab_entries,
        if report.symtab_sound { "sound" } else { "UNSOUND" }
    );
    for issue in &report.symtab_issues {
        println!("  symtab issue: {issue}");
    }
    for m in &report.members {
        println!("--- member `{}` (offset {}, {} bytes) ---", m.name, m.header_offset, m.size);
        print_elf_human(&m.name, &m.elf, show_notes, None);
    }
}

fn strict_elf_ok(report: &ElfReport) -> Result<(), String> {
    if report.deep_error != 0 {
        return Err(format!(
            "strict check failed: ELF64 deep validation error {} ({}): {}",
            report.deep_error,
            error_name(report.deep_error),
            error_detail(report.deep_error)
        ));
    }
    let Some(h) = &report.header else { return Err("strict check failed: missing ELF header".into()); };
    if h.e_type == ET_REL {
        if !report.rel_wx_clean {
            return Err("strict check failed: relocatable object has writable+executable section".into());
        }
        if !report.has_gnu_stack_section {
            return Err("strict check failed: relocatable object is missing non-executable `.note.GNU-stack`".into());
        }
    } else {
        if !report.wx_clean {
            return Err("strict check failed: binary has writable+executable PT_LOAD segment (W^X violation)".into());
        }
        if !report.has_nx_stack {
            return Err("strict check failed: binary lacks non-executable PT_GNU_STACK segment".into());
        }
    }
    Ok(())
}

fn audit_class_json(c: &AuditClass) -> Value {
    match c {
        AuditClass::Acyclic => json!({ "kind": "acyclic" }),
        AuditClass::PureLoop => json!({ "kind": "pure_loop" }),
        AuditClass::BufferLoop { base_reg, len_reg, elem_sz, stride, writable } => json!({
            "kind": "buffer_loop",
            "base_reg": base_reg,
            "len_reg": len_reg,
            "elem_sz": elem_sz,
            "stride": stride,
            "writable": writable,
        }),
    }
}

fn func_audit_to_json(f: &FunctionAudit) -> Value {
    json!({
        "name": f.name,
        "section": f.section,
        "offset": f.offset,
        "size": f.size,
        "status": match f.status {
            AuditStatus::Verified => "VERIFIED",
            AuditStatus::Refused => "REFUSED",
        },
        "class": f.class.as_ref().map(audit_class_json),
        "terminates": f.terminates,
        "properties": f.properties,
        "required_features": f.required_features,
        "stack_depth": f.stack_depth,
        "writable_contract": f.writable_contract,
        "theorems": f.theorem_names,
        "kernel_axioms": f.kernel_axioms,
        "check_ms": f.check_ms,
        "refusal_reason": f.refusal_reason,
    })
}

fn audit_to_json(a: &ObjectAuditReport) -> Value {
    json!({
        "audited_count": a.audited_count,
        "verified_count": a.verified_count,
        "refused_count": a.refused_count,
        "emitted_proof": a.emitted_proof_path,
        "functions": a.functions.iter().map(func_audit_to_json).collect::<Vec<_>>(),
    })
}

fn print_audit_human(a: &ObjectAuditReport) {
    println!(
        "audit:      {}/{} function(s) verified in Heather kernel (0 axioms), {} refused",
        a.verified_count, a.audited_count, a.refused_count
    );
    if let Some(p) = &a.emitted_proof_path {
        println!("  proof:    wrote {p}");
    }
    for f in &a.functions {
        match f.status {
            AuditStatus::Verified => {
                let feats = if f.required_features.is_empty() {
                    "baseline x86-64".to_string()
                } else {
                    f.required_features.join(", ")
                };
                println!(
                    "  [VERIFIED] {} ({}+0x{:x}, {} bytes, {:.1} ms, 0 axioms)",
                    f.name, f.section, f.offset, f.size, f.check_ms
                );
                println!("    features: {feats}");
                println!("    writes:   {} (stack depth {} bytes)", f.writable_contract, f.stack_depth);
                println!("    proved:   {}", f.properties.join("; "));
            }
            AuditStatus::Refused => {
                println!(
                    "  [REFUSED]  {} ({}+0x{:x}, {} bytes, {:.1} ms)",
                    f.name, f.section, f.offset, f.size, f.check_ms
                );
                if let Some(reason) = &f.refusal_reason {
                    println!("    reason:   {reason}");
                }
            }
        }
    }
}

pub fn run(args: &Args) -> Result<(), String> {
    let path = args.one()?;
    let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let json_mode = args.has("--json");
    let show_notes = args.has("--notes");
    let strict = args.has("--strict");
    let allow_axioms = args.has("--allow-axioms");
    let replay = args.has("--replay");
    let audit_all = args.has("--audit");
    let audit_fn = args.get("--audit-fn");
    let emit_proof = args.get("--emit-proof");
    let proof_path = args.get("--proof");
    let root = args.get("--root");
    let cache = args.get("--cache").map(Path::new);

    let do_audit = audit_all || audit_fn.is_some();
    if replay && proof_path.is_none() {
        return Err("--replay requires --proof <file.hthr>".into());
    }
    if emit_proof.is_some() && !do_audit {
        return Err("--emit-proof requires --audit or --audit-fn <sym>".into());
    }

    let verification = if let Some(p) = proof_path {
        Some(verify_certificate(path, &bytes, p, root, cache, allow_axioms, replay)?)
    } else {
        None
    };

    if is_archive(&bytes) {
        if do_audit {
            return Err(format!("{path}: --audit requires an ELF64 .o object file, not an archive"));
        }
        let arch = inspect_archive(&bytes)?;
        if json_mode {
            let members: Vec<Value> = arch
                .members
                .iter()
                .map(|m| {
                    json!({
                        "name": m.name,
                        "header_offset": m.header_offset,
                        "size": m.size,
                        "elf": elf_to_json(&m.elf, show_notes),
                    })
                })
                .collect();
            let any_note = arch.members.iter().any(|m| m.elf.has_heather_note);
            let out = json!({
                "path": path,
                "kind": "archive",
                "size": arch.size,
                "sha256": arch.sha256,
                "trust": trust_badge(any_note, verification.as_ref()),
                "symtab_entries": arch.symtab_entries,
                "symtab_sound": arch.symtab_sound,
                "symtab_issues": arch.symtab_issues,
                "members": members,
                "verification": verification.as_ref().map(verification_to_json),
            });
            println!("{}", serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?);
        } else {
            print_archive_human(path, &arch, show_notes, verification.as_ref());
        }
        if strict {
            if !arch.symtab_sound {
                return Err(format!("{path}: strict check failed: archive `/` symtab is unsound"));
            }
            for m in &arch.members {
                strict_elf_ok(&m.elf).map_err(|e| format!("{path} ({}): {e}", m.name))?;
            }
        }
        return Ok(());
    }

    let report = inspect_elf(&bytes);
    let audit_report = if do_audit {
        Some(audit_object(
            path,
            &bytes,
            &report,
            &AuditOptions {
                only_fn: audit_fn.map(str::to_string),
                emit_proof: emit_proof.map(str::to_string),
                cache: cache.map(Path::to_path_buf),
            },
        )?)
    } else {
        None
    };

    if json_mode {
        let mut val = elf_to_json(&report, show_notes);
        if let Value::Object(ref mut map) = val {
            map.insert("path".into(), json!(path));
            map.insert("trust".into(), json!(trust_badge(report.has_heather_note, verification.as_ref())));
            map.insert("verification".into(), match &verification {
                Some(v) => verification_to_json(v),
                None => Value::Null,
            });
            if let Some(a) = &audit_report {
                map.insert("audit".into(), audit_to_json(a));
            }
        }
        println!("{}", serde_json::to_string_pretty(&val).map_err(|e| e.to_string())?);
    } else {
        print_elf_human(path, &report, show_notes, verification.as_ref());
        if let Some(a) = &audit_report {
            print_audit_human(a);
        }
    }

    if report.deep_error != 0 {
        return Err(format!(
            "{path}: ELF64 validation failed (code {} {}: {})",
            report.deep_error,
            error_name(report.deep_error),
            error_detail(report.deep_error)
        ));
    }
    if strict {
        strict_elf_ok(&report).map_err(|e| format!("{path}: {e}"))?;
    }
    if let Some(a) = &audit_report {
        if let Some(sym) = audit_fn
            && a.refused_count > 0
        {
            let reason = a
                .functions
                .first()
                .and_then(|f| f.refusal_reason.as_deref())
                .unwrap_or("audit failed");
            return Err(format!("{path}: audit refused `{sym}`: {reason}"));
        }
        if strict && a.refused_count > 0 {
            return Err(format!(
                "{path}: strict audit failed: {} of {} function(s) refused",
                a.refused_count, a.audited_count
            ));
        }
    }
    Ok(())
}
