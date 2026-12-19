//! The assembly `crates/linked` links is what the compiler emits today.
//!
//! `crates/linked/generated/*.s` is checked in, so that building the
//! workspace needs no Heather compiler (docs/native/native-lexer-crypto-roadmap.md
//! §2, piece 7). A checked-in copy can go stale without anyone noticing: the
//! source module changes, or the lowering does, and the linked bytes are
//! then certified by nothing. This is the gate on that: every export in
//! `generated/EXPORTS.tsv` is compiled again, certificate checked, and its
//! assembly compared byte for byte; an export that is a function of another
//! export's program is compiled with it, as an entry of the one file; and
//! every `owned fn` of `generated/OWNED.tsv` is compiled by `compile-owned
//! --asm`, its `EndToEnd` certificate checked. A difference is fixed by
//! `scripts/linked`, which writes the files this test reads, and never by
//! editing them.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::process::Command;

#[test]
fn linked_exports_are_what_the_compiler_emits() {
    const COLD_EXPORT: &str = "cutsat_solve";
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let generated = root.join("crates/linked/generated");
    let manifest = std::fs::read_to_string(generated.join("EXPORTS.tsv")).unwrap();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = root.join(format!("target/native-linked-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&output).unwrap();
    let listed = heather_cli::linked::exports(&manifest).unwrap_or_else(|why| panic!("{why}"));
    for row in &listed {
        assert!(root.join(&row.module).is_file(), "EXPORTS.tsv names `{}`, which is not a file", row.module);
    }
    // A program for each row that has a file, its other exported functions
    // with it.
    // A row is compiled under its symbol, the label and the file's stem.
    let rows: Vec<(&str, &str, &str, Vec<String>)> = listed.iter().filter(|row| row.within.is_none()).map(|row| (row.module.as_str(), row.function.as_str(),
        row.symbol.as_str(), listed.iter().filter(|entry| entry.within.as_deref() == Some(row.symbol.as_str())).map(|entry| entry.entry()).collect())).collect();
    // Each compile: the symbol, and the command's arguments before `-o` /
    // `--asm` and its output. A `runtime fn` program is `compile-x86`'s; an
    // `owned fn` of `OWNED.tsv` is `compile-owned --asm`'s, its certificate
    // (`EndToEnd`, zero axioms) checked as it compiles.
    let owned_table = std::fs::read_to_string(generated.join("OWNED.tsv")).unwrap();
    let owned = heather_cli::linked::owned_exports(&owned_table, &manifest).unwrap_or_else(|why| panic!("{why}"));
    assert!(owned.iter().any(|row| row.symbol == COLD_EXPORT), "missing cold compilation case {COLD_EXPORT}");
    for row in &owned {
        assert!(root.join(&row.module).is_file(), "OWNED.tsv names `{}`, which is not a file", row.module);
    }
    let mut compiles: Vec<(String, Vec<String>)> = rows.iter().map(|(module, function, symbol, entries)| {
        let mut args: Vec<String> = ["compile-x86", module, function, "--symbol", symbol].map(str::to_string).to_vec();
        args.extend(entries.iter().flat_map(|entry| ["--entry".to_string(), entry.clone()]));
        args.extend(heather_cli::showcase::native_image_args().into_iter().map(|arg| arg.into_string().expect("a UTF-8 argument")));
        args.push("-o".to_string());
        (symbol.to_string(), args)
    }).collect();
    compiles.extend(owned.iter().map(|row| {
        let mut args: Vec<String> = ["compile-owned", &row.module, &row.function, "--symbol", &row.symbol].map(str::to_string).to_vec();
        if row.symbol == COLD_EXPORT {
            // A cached native answer skips oc_bundle, whose cold evaluation
            // used to exhaust the child's address space. Share just the
            // library images. Start with neither answers nor proof vouchers
            // and keep the compiler under the suite child's own limits.
            let cache = output.join("cold");
            std::fs::create_dir(&cache).unwrap();
            let shared = heather_cli::showcase::native_test_images();
            for dir in ["modules-v1", "decl-records"] {
                std::fs::create_dir_all(shared.join(dir)).unwrap();
                std::os::unix::fs::symlink(shared.join(dir), cache.join(dir)).unwrap();
            }
            args.extend(["--no-daemon".into(), "--cache-dir".into(), cache.to_str().unwrap().to_owned()]);
        } else {
            args.extend(heather_cli::showcase::native_image_args().into_iter().map(|arg| arg.into_string().expect("a UTF-8 argument")));
        }
        args.push("--asm".to_string());
        (row.symbol.clone(), args)
    }));
    // Round-robin interleave compiles across distinct source modules so the 4
    // worker threads warm each module's resident snapshot once before running
    // the remaining exports from that same module.
    let mut by_module: std::collections::BTreeMap<String, std::collections::VecDeque<(String, Vec<String>)>> =
        std::collections::BTreeMap::new();
    for item in compiles.iter().cloned() {
        let module_key = item.1.get(1).cloned().unwrap_or_default();
        by_module.entry(module_key).or_default().push_back(item);
    }
    let mut interleaved = std::collections::VecDeque::with_capacity(compiles.len());
    while !by_module.is_empty() {
        let mut empty = Vec::new();
        for (k, q) in &mut by_module {
            if let Some(item) = q.pop_front() {
                interleaved.push_back(item);
            }
            if q.is_empty() {
                empty.push(k.clone());
            }
        }
        for k in empty {
            by_module.remove(&k);
        }
    }
    // One compiler per export, four at a time as the library gate runs its
    // folders (`library.rs`): an export costs a certificate, and the
    // scanner alone is two dozen of them.
    let queue = std::sync::Mutex::new(interleaved);
    let failures = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some((symbol, args)) = queue.lock().expect("queue").pop_front() else { break };
                let assembly = output.join(format!("{symbol}.s"));
                let result = {
                    let _slot = heather_cli::showcase::bounded_compile_slot();
                    let mut child = Command::new(env!("CARGO_BIN_EXE_heather"));
                    if symbol == COLD_EXPORT {
                        // Exercise the CLI default even on a tuned test runner.
                        child.env_remove("MIMALLOC_ARENA_RESERVE");
                    }
                    child.current_dir(&root).args(&args).arg(&assembly).output().unwrap()
                };
                let command = args[..3].join(" ");
                if !result.status.success() {
                    // The exit status says a kill (a signal, empty stderr: the
                    // shared memory limit) from a refusal
                    // (issues/native-linked-gate-fails-under-load.md).
                    failures.lock().expect("failures").push(format!("{command} ({}):\n{}", result.status, String::from_utf8_lossy(&result.stderr)));
                    continue;
                }
                let emitted = std::fs::read_to_string(&assembly).unwrap();
                // A byte-for-byte match alone could miss a regression in
                // the statement the kernel checked about the public label.
                if args[0] == "compile-owned" {
                    let cert = std::fs::read_to_string(output.join(format!("{symbol}_certificate.hthr"))).unwrap();
                    assert!(cert.lines().any(|line| line.starts_with("theorem ") && line.contains("_sysv_entry<M>(")
                        && !line.contains("_source_sysv_entry<M>(")), "{symbol} lost its System V proof");
                    assert!(cert.lines().any(|line| line.starts_with("theorem ") && line.contains("_source_sysv_entry<M>(")),
                        "{symbol} lost its source proof");
                    assert!(emitted.lines().any(|l| l.starts_with("# source: public System V entry")),
                        "{symbol} lost its source header");
                    assert!(emitted.lines().any(|l| l.starts_with("# precondition: closed ")),
                        "{symbol} no longer proves its precondition for all well-coded inputs");
                    // The public source and entry theorems must use the
                    // same checked frame table as the assembly header.
                    let sig = heather_cli::linked::OwnedSignature::read(&emitted, &symbol).unwrap();
                    assert!(!sig.stack.guarded, "{symbol} can exit its caller");
                    let table = cert.lines().find_map(|line| line.split_once("_entry_rooms(k: Nat) → Nat { room_table(["))
                        .unwrap_or_else(|| panic!("{symbol} lost its public room table")).1;
                    let first: u64 = table.split([',', ']']).next().unwrap().parse().unwrap();
                    assert_eq!(first, sig.stack.entry, "{symbol} claims a different frame in the header");
                    let stack = format!("_sysv_stack(): PublicStack(SysvStack({}, {}, {}),", sig.stack.shim, sig.stack.entry, sig.stack.total);
                    assert!(cert.contains(&stack), "{symbol} lost its checked stack breakdown");
                    assert!(cert.contains("placed_tracks<M>(") && cert.contains("owned_end_to_end_tracked<M>("),
                        "{symbol} lost the proof of its public stack bound");
                } else {
                    let cert = std::fs::read_to_string(output.join(format!("{symbol}.certificate.hthr"))).unwrap();
                    // Every linked runtime translation must earn the scalar
                    // machine theorem for the same code and stack table.
                    let rows = cert.lines().filter(|line| line.starts_with("theorem ") && line.contains("_emits_") && line.contains("(): EmitsAs(")).count();
                    assert!(rows > 0 && cert.contains("_word_tracks<M>():") && cert.contains(".placed_tracks<M>("),
                        "{symbol} lost scalar lowering");
                    assert_eq!(cert.matches("width_cons(").count(), rows, "{symbol} width certificate count");
                    let labels = 1 + args.iter().filter(|a| *a == "--entry").count();
                    // One declaration, then one use at each exported entry.
                    assert_eq!(cert.matches("_word_tracks<M>()").count(), labels + 1, "{symbol} scalar entry proofs");
                    assert_eq!(cert.matches("_sysv_entry<M>(").count(), labels, "{symbol} public entry count");
                    assert!(emitted.starts_with("# Heather certified program (bytes_level_routines)"),
                        "{symbol} lost shared lowering");
                    if symbol.starts_with("sha512_") || matches!(symbol.as_str(), "sha256_t1" | "sha256_t2" | "sha256_next") {
                        assert!(cert.contains("placed_word_computes<M>("), "{symbol} lost shared word lowering");
                    }
                    if matches!(symbol.as_str(), "copy_span" | "copy_window" | "raise_span" | "list_raise_letters" | "scan_tokens" |
                        "sha256_init" | "sha256_compress" | "sha256_update" | "sha256_finish") {
                        for claim in ["rewritten_file(", "placed_write_counts<M>(", "SysvSpans<M>(", "_cut_program()"] {
                            assert!(cert.contains(claim), "{symbol} lacks {claim}");
                        }
                        assert!(cert.contains("guarded_write("), "{symbol} lost checked completion");
                        if symbol == "sha256_init" {
                            assert!(cert.matches("fit_join(").count() >= 2, "{symbol} lost staged store checks");
                        }
                    }
                    if matches!(symbol.as_str(), "count_newlines" | "scan_token") {
                        for claim in ["rewritten_read(", "placed_read_counts<M>(", "guarded_read(", "SysvSpans<M>(", "_cut_program()"] {
                            assert!(cert.contains(claim), "{symbol} lacks {claim}");
                        }
                        assert_eq!(cert.matches("placed_unlent_value<M>(").count(), labels - 1, "{symbol} additional labels");
                    }
                }
                match std::fs::read_to_string(generated.join(format!("{symbol}.s"))) {
                    Err(_) => failures.lock().expect("failures").push(format!("crates/linked/generated/{symbol}.s is missing: run scripts/linked")),
                    Ok(linked) if emitted != linked => failures.lock().expect("failures").push(format!(
                        "crates/linked/generated/{symbol}.s is not what `{command} --symbol {symbol}` emits: run scripts/linked\n\
                         emitted:\n{emitted}\nlinked:\n{linked}")),
                    Ok(_) => {}
                }
            });
        }
    });
    let failures = failures.into_inner().expect("failures");
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    let exports: Vec<String> = compiles.iter().map(|(symbol, _)| format!("{symbol}.s")).collect();
    assert!(!rows.is_empty(), "EXPORTS.tsv lists no export");
    assert!(!owned.is_empty(), "OWNED.tsv lists no export");
    // And nothing is linked that the manifests do not account for (the
    // tables and the Rust generated from them, and `kinds.rs` from the
    // token kinds' table, are held by `linked_exports.rs`).
    for entry in std::fs::read_dir(&generated).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        assert!(["EXPORTS.tsv", "exports.rs", "OWNED.tsv", "owned.rs", "CONSTANTS.tsv", "constants.rs", "kinds.rs"].contains(&name.as_str()) || exports.contains(&name),
            "crates/linked/generated/{name} is in no row of EXPORTS.tsv or OWNED.tsv");
    }
    std::fs::remove_dir_all(output).unwrap();
}

// Compile two actual public span entries. Their return proofs must be
// attached to the exact image and label used by the C caller.
#[test]
fn wide_span_entries_read_stack_words_and_preserve_guards() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root.join(format!("target/native-linked-wide-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let compile = |function: &str| {
        let _slot = heather_cli::showcase::bounded_compile_slot();
        Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(&root)
            .args(["compile-x86", "examples/x86-native/wide_spans.hthr", function, "-o"]).arg(dir.join(format!("{function}.s")))
            .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"])
            .output().unwrap()
    };
    let refused = compile("narrow_index");
    let why = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success() && why.contains("takes 9 words") && why.contains("64-bit words and result"), "{why}");
    assert!(!dir.join("narrow_index.s").exists() && !dir.join("narrow_index.certificate.hthr").exists());
    for (function, kind) in [("wide_span", "read"), ("wide_store", "write")] {
        let output = dir.join(format!("{function}.s"));
        let result = compile(function);
        assert!(result.status.success(), "{function}: {}", String::from_utf8_lossy(&result.stderr));
        let proof = std::fs::read_to_string(output.with_extension("certificate.hthr")).unwrap();
        for step in [format!("guarded_{kind}("), format!("placed_{kind}_counts<M>("),
                     format!("{function}_native_sysv_entry<M>"), "SysvSpans<M>(".into(), "sysv_spans<M>(".into()] {
            assert!(proof.contains(&step), "{function} lacks {step}");
        }
    }
    std::fs::write(dir.join("caller.c"), r#"#include <stdint.h>
#include <string.h>

extern uint64_t wide_span(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t wide_store(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
    uint8_t buf[34], expected[34];
    for (uint64_t n = 0; n <= 32; ++n) {
        for (uint64_t k = 0; k <= 34; ++k) {
            for (unsigned j = 0; j < sizeof buf; ++j)
                buf[j] = (uint8_t)(71*j + 17*k + n);
            memcpy(expected, buf, sizeof buf);
            // The pointer and length occupy rdi/rsi. The last three
            // words have distinct roles to expose swapped stack slots.
            const uint64_t a = UINT64_MAX-k, b = 0x0123456789abcdefULL;
            const uint64_t c = 0x80f0a8a8c1c1f7f7ULL+n, d = 0xfedcba9876543210ULL;
            const uint64_t e = 0x9988776655443322ULL-n, f = 0x1100220033004400ULL+k;
            const uint64_t i = k == 34 ? UINT64_MAX : k;
            uint64_t byte = i < n ? buf[i+1] : 0;
            if (wide_span(buf+1,n,a,b,c,d,e,f,i) != byte+a-b+c-d+e-f) return 1;
            if (memcmp(buf, expected, sizeof buf)) return 2;
            if (i < n) expected[i+1] = (uint8_t)e;
            if (wide_store(buf+1,n,a,b,c,d,i,f,e) != f+a-b+c-d) return 3;
            if (memcmp(buf, expected, sizeof buf)) return 4;
        }
    }
    return 0;
}
"#).unwrap();
    let linked = Command::new("cc").current_dir(&dir)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "wide_span.s", "wide_store.s", "-o", "caller"])
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let status = Command::new(dir.join("caller")).status().unwrap();
    assert!(status.success(), "wide span calls failed with {status}");
    std::fs::remove_dir_all(dir).unwrap();
}

// Unsupported additional entries and invalid public names must leave no
// assembly behind (docs/native/native-library-exports-design.md §6).
#[test]
fn what_the_contract_does_not_take_is_refused() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root.join(format!("target/native-linked-refusals-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spans = root.join("lib/native/native_tool_spans.hthr");
    // An entry is another function of the program compiled, found by its
    // name; for now a function of words, in a program that stores into no
    // span (§6.3). Anything else is refused by name, and nothing is written.
    let entry_cases = [
        ("count_newlines", "native_tool_spans::newlines_from", "`native_tool_spans::newlines_from` is lent 1 span: compile-x86 exports another function of a program only where it is a function of words"),
        ("count_newlines", "native_tool_spans::raise_word", "`native_tool_spans::raise_word` is no function of `native_tool_spans::count_newlines`'s program, which has: newlines_from, count_newlines"),
        ("count_newlines", "native_tool_spans::count_newlines", "--entry `native_tool_spans::count_newlines` is the function compiled"),
        ("count_newlines", "nowhere::step", "--entry `nowhere::step` is no function `count_newlines`'s module reaches"),
        ("count_newlines", "newlines_from", "--entry `newlines_from` is not `<module>::<function>`"),
        ("raise_span", "native_tool_spans::raise_word", "stores into its span: compile-x86 exports another function of a program only where the program stores into no span"),
    ];
    let queue = std::sync::Mutex::new(0..entry_cases.len());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(j) = queue.lock().unwrap().next() else { break };
                let (function, entry, why) = entry_cases[j];
                let output = dir.join(format!("{function}_{j}.s"));
                let result = {
                    let _slot = heather_cli::showcase::bounded_compile_slot();
                    Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(&root)
                        .arg("compile-x86").arg(&spans).args([function, "--entry", entry, "-o"]).arg(&output)
                        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"])
                        .output().unwrap()
                };
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success() && stderr.contains(why), "{function} --entry {entry}: {stderr}");
                assert!(!output.exists(), "{function} --entry {entry}: a refused entry wrote assembly");
            });
        }
    });
    // A function is a name or a method's path, and a symbol given for it an
    // identifier; neither is read further than that.
    for (args, why) in [
        (&["List::9f"][..], "function must be a name or a method's path (`Type::method`)"),
        (&["List::raise_letters", "--symbol", "9raise"], "--symbol `9raise` is not an ASCII C/assembly identifier"),
        (&["raise::"], "function must be a name or a method's path"),
    ] {
        let output = dir.join("named.s");
        let result = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(&root)
            .arg("compile-x86").arg(&spans).args(args).arg("-o").arg(&output)
            .output().unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success() && stderr.contains(why), "{args:?}: {stderr}");
        assert!(!output.exists(), "{args:?}: a refused name wrote assembly");
    }
    std::fs::remove_dir_all(dir).unwrap();
}
