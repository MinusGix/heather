//! End-to-end tests for Track 7D-2: zero-axiom compositional multi-`.o`
//! Heather-to-Heather linking (`R_X86_64_PLT32` + `SHN_UNDEF` + `ExportedWithExterns`
//! + `Elf::compose_exported` + `heather build --extern <fn>[=<sym>]`).
mod place;
use place::{Place, ROOT};
use std::{fs, process::Command};

/// Run `heather` with `--root .` and `HEATHER_LIB_DIR={ROOT}/lib` so sibling
/// modules and `--proof` files in the test directory resolve cleanly.
fn heather_beside(at: &Place, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(args)
        .args(["--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
        .env("HEATHER_LIB_DIR", format!("{ROOT}/lib"))
        .current_dir(&at.0)
        .output()
        .unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

fn run_stdout(at: &Place, program: &str, args: &[&str]) -> String {
    let out = Command::new(program).env("LC_ALL", "C").args(args).current_dir(&at.0).output().unwrap();
    assert!(
        out.status.success(),
        "{program} {args:?}: {}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(out.stderr.is_empty(), "{program} {args:?} stderr: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

fn has_undef_global(symtab: &str, sym: &str) -> bool {
    symtab.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 8 && cols[4] == "GLOBAL" && cols[6] == "UND" && cols[7] == sym
    })
}

fn has_defined_func(symtab: &str, sym: &str) -> bool {
    symtab.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 8 && cols[3] == "FUNC" && cols[6] != "UND" && cols[7] == sym
    })
}

fn has_defined_global_func(symtab: &str, sym: &str) -> bool {
    symtab.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 8 && cols[3] == "FUNC" && cols[4] == "GLOBAL" && cols[6] != "UND" && cols[7] == sym
    })
}

fn has_plt32_reloc(relocs: &str, sym: &str) -> bool {
    relocs.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 7 && cols[2] == "R_X86_64_PLT32" && cols[4] == sym && cols[5] == "-" && cols[6] == "4"
    })
}

fn has_pc32_rodata_reloc(relocs: &str) -> bool {
    relocs.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 5 && cols[2] == "R_X86_64_PC32" && cols[4] == ".rodata"
    })
}

const CALLEE: &str = r#"import std::std;

fn weights → List<u64> { [10, 20, 30, 40] }

fn add_scaled(x, y: u64) → u64 { x * 3 + y }

fn double_it(x: u64) → u64 { x + x }

fn table_lookup(i: u64) → u64 {
    let k := i & 3;
    let xs := weights;
    if h: k.to_nat() < xs.len() { xs[k] } else { 0 }
}
"#;

const CALLER: &str = r#"import std::std;
import callee;

fn offsets → List<u64> { [100, 200, 300, 400] }

fn compute(x, y: u64) → u64 {
    let a := add_scaled(x, y);
    let b := double_it(x);
    let c := table_lookup(y);
    let k := x & 3;
    let os := offsets;
    let d := if h: k.to_nat() < os.len() { os[k] } else { 0 };
    a + b + c + d
}
"#;

const PURE_CALLEE: &str = r#"import std::std;

fn triple(x: u64) → u64 { x * 3 }
"#;

const PURE_CALLER: &str = r#"import std::std;
import pure_callee;

fn use_triple(x: u64) → u64 { triple(x) + 1 }
"#;

const RENAMED: &str = r#"import std::std;

fn helper(x: u64) → u64 { x * 7 }

fn use_helper(x: u64) → u64 { helper(x) + 1 }
"#;

#[test]
fn two_heather_objects_link_and_compose_proofs() {
    let at = Place::new("multi-obj-compose");
    at.write("callee.hthr", CALLEE);
    at.write("caller.hthr", CALLER);

    // 1. Build `callee.o` (+ C header + static archive + standalone proof).
    at.beside(&[
        "build", "callee.hthr",
        "--export", "add_scaled",
        "--export", "double_it",
        "--export", "table_lookup",
        "--obj", "callee.o",
        "--header", "callee.h",
        "--archive", "libcallee.a",
        "--proof", "callee_proof.hthr",
    ]);

    // 2. Build `caller.o` importing `add_scaled`, `double_it`, and `table_lookup` as externs.
    at.beside(&[
        "build", "caller.hthr",
        "--export", "compute",
        "--extern", "add_scaled",
        "--extern", "double_it",
        "--extern", "table_lookup",
        "--obj", "caller.o",
        "--header", "caller.h",
        "--proof", "caller_proof.hthr",
    ]);

    // 3. Inspect `caller.o` symbol table and relocations with real `readelf`.
    let symtab = run_stdout(&at, "readelf", &["-sW", "caller.o"]);
    assert!(has_defined_global_func(&symtab, "compute"), "expected GLOBAL FUNC `compute` in:\n{symtab}");
    for ext in ["add_scaled", "double_it", "table_lookup"] {
        assert!(has_undef_global(&symtab, ext), "expected UND GLOBAL `{ext}` in:\n{symtab}");
        assert!(!has_defined_func(&symtab, ext), "extern `{ext}` must not be defined in caller.o:\n{symtab}");
    }

    let relocs = run_stdout(&at, "readelf", &["-rW", "caller.o"]);
    for ext in ["add_scaled", "double_it", "table_lookup"] {
        assert!(has_plt32_reloc(&relocs, ext), "expected R_X86_64_PLT32 `{ext} - 4` in:\n{relocs}");
    }
    assert!(has_pc32_rodata_reloc(&relocs), "expected R_X86_64_PC32 `.rodata` in:\n{relocs}");

    // 4. Link and run against BOTH `callee.o` and `libcallee.a` with strict C99 & linker flags.
    at.write(
        "main.c",
        r#"#include <stdint.h>
#include <stdio.h>
#include "caller.h"

static uint64_t expected(uint64_t x, uint64_t y) {
    static const uint64_t weights[4] = {10, 20, 30, 40};
    static const uint64_t offsets[4] = {100, 200, 300, 400};
    uint64_t a = x * 3u + y;
    uint64_t b = x + x;
    uint64_t c = weights[y & 3u];
    uint64_t d = offsets[x & 3u];
    return a + b + c + d;
}

int main(void) {
    const uint64_t xs[] = {0, 1, 2, 3, 7, 42, UINT64_MAX};
    const uint64_t ys[] = {0, 1, 2, 3, 9, 100, UINT64_MAX - 5};
    for (size_t i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
        for (size_t j = 0; j < sizeof(ys) / sizeof(ys[0]); j++) {
            uint64_t got = compute(xs[i], ys[j]);
            uint64_t want = expected(xs[i], ys[j]);
            if (got != want) {
                fprintf(stderr, "mismatch for (%llu, %llu): got %llu, want %llu\n",
                    (unsigned long long)xs[i], (unsigned long long)ys[j],
                    (unsigned long long)got, (unsigned long long)want);
                return 1;
            }
        }
    }
    return 0;
}
"#,
    );
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "main.c", "caller.o", "callee.o", "-o", "app_obj"]);
    at.run("./app_obj", &[]);
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "main.c", "caller.o", "libcallee.a", "-o", "app_arc"]);
    at.run("./app_arc", &[]);

    // 5. Verify symbol renaming `--extern helper=my_helper`.
    at.write("renamed.hthr", RENAMED);
    at.beside(&[
        "build", "renamed.hthr",
        "--export", "use_helper",
        "--extern", "helper=my_helper",
        "--obj", "renamed.o",
        "--header", "renamed.h",
    ]);
    let ren_symtab = run_stdout(&at, "readelf", &["-sW", "renamed.o"]);
    assert!(has_undef_global(&ren_symtab, "my_helper"), "expected UND GLOBAL `my_helper` in:\n{ren_symtab}");
    assert!(!has_defined_func(&ren_symtab, "helper"), "extern `helper` must not be defined in renamed.o:\n{ren_symtab}");
    let ren_relocs = run_stdout(&at, "readelf", &["-rW", "renamed.o"]);
    assert!(has_plt32_reloc(&ren_relocs, "my_helper"), "expected R_X86_64_PLT32 `my_helper - 4` in:\n{ren_relocs}");
    at.write(
        "renamed_main.c",
        r#"#include <stdint.h>
#include "renamed.h"

uint64_t my_helper(uint64_t x) { return x * 7u; }

int main(void) {
    if (use_helper(0) != 1) return 1;
    if (use_helper(6) != 43) return 2;
    if (use_helper(100) != 701) return 3;
    return 0;
}
"#,
    );
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "renamed_main.c", "renamed.o", "-o", "app_renamed"]);
    at.run("./app_renamed", &[]);

    // 6. Verify BOTH generated proof files and a zero-axiom compositional proof module!
    let callee_proof = at.read("callee_proof.hthr");
    let caller_proof = at.read("caller_proof.hthr");
    assert!(!callee_proof.contains("axiom "), "callee_proof.hthr must not contain axioms");
    assert!(!caller_proof.contains("axiom "), "caller_proof.hthr must not contain axioms");
    assert!(caller_proof.contains("Elf::ExportedWithExterns("), "missing ExportedWithExterns in caller_proof.hthr");
    assert!(at.beside(&["check", "callee_proof.hthr"]).contains("callee_proof.hthr: checked "));
    assert!(at.beside(&["check", "caller_proof.hthr"]).contains("caller_proof.hthr: checked "));

    at.write(
        "composed_proof.hthr",
        r#"import x86::Base::Bits;
import x86::Base::Prelude;
import native::object::compose;
import callee_proof;
import caller_proof;

theorem compute_composed(
    own: Rights,
    address: List<u8> → Linear,
    l_callee: Elf::Linked(callee_proof::Proof::file, own, address),
    l_caller: Elf::Linked(caller_proof::Proof::file, own, address),
):
    Elf::CalledWith(
        own,
        caller_proof::Proof::tables,
        l_caller.rodata(),
        address(b"compute"),
        [Elf::rodata_of_linked(callee_proof::Proof::written, l_callee)],
        caller_proof::Proof::routine_0.facts,
        _,
        _,
        caller_proof::Proof::compute::native,
        [],
        None,
    )
{
    let ro_callee := Elf::rodata_of_linked(callee_proof::Proof::written, l_callee);
    let h0 := caller_proof::Proof::compute::exported(own, address, l_caller, [ro_callee]);
    let h1 := Elf::compose_exported(
        h0,
        callee_proof::Proof::written,
        l_callee,
        callee_proof::Proof::add_scaled::exported(own, address, l_callee),
        chain(Refl(), Refl()),
        caller_proof::Proof::extern_0::all_open,
        caller_proof::Proof::extern_0::guard.any,
        caller_proof::Proof::extern_0::runs,
        λ _ st => st.fst,
        Refl(),
        Refl(),
    );
    let h2 := Elf::compose_exported(
        h1,
        callee_proof::Proof::written,
        l_callee,
        callee_proof::Proof::double_it::exported(own, address, l_callee),
        chain(Refl(), Refl()),
        caller_proof::Proof::extern_1::all_open,
        caller_proof::Proof::extern_1::guard.any,
        caller_proof::Proof::extern_1::runs,
        λ _ st => st.fst,
        Refl(),
        Refl(),
    );
    let h3 := Elf::compose_exported(
        h2,
        callee_proof::Proof::written,
        l_callee,
        callee_proof::Proof::table_lookup::exported(own, address, l_callee),
        chain(Refl(), Refl()),
        caller_proof::Proof::extern_2::all_open,
        caller_proof::Proof::extern_2::guard.any,
        caller_proof::Proof::extern_2::runs,
        λ _ st => st.fst,
        Refl(),
        Refl(),
    );
    Elf::compose_exported_done(h3)
}
"#,
    );
    assert!(at.beside(&["check", "composed_proof.hthr"]).contains("composed_proof.hthr: checked "));

    // 7. Also verify zero-.rodata unconditional plain `Elf::Called` recovery via `called_with_to_called`.
    at.write("pure_callee.hthr", PURE_CALLEE);
    at.write("pure_caller.hthr", PURE_CALLER);
    at.beside(&[
        "build", "pure_callee.hthr",
        "--export", "triple",
        "--obj", "pure_callee.o",
        "--proof", "pure_callee_proof.hthr",
    ]);
    at.beside(&[
        "build", "pure_caller.hthr",
        "--export", "use_triple",
        "--extern", "triple",
        "--obj", "pure_caller.o",
        "--proof", "pure_caller_proof.hthr",
    ]);
    at.write(
        "pure_composed_proof.hthr",
        r#"import x86::Base::Bits;
import x86::Base::Prelude;
import native::object::compose;
import pure_callee_proof;
import pure_caller_proof;

theorem use_triple_composed(
    own: Rights,
    address: List<u8> → Linear,
    l_callee: Elf::Linked(pure_callee_proof::Proof::file, own, address),
    l_caller: Elf::Linked(pure_caller_proof::Proof::file, own, address),
):
    Elf::Called(
        own,
        pure_caller_proof::Proof::tables,
        l_caller.rodata(),
        address(b"use_triple"),
        pure_caller_proof::Proof::routine_0.facts,
        _,
        _,
        pure_caller_proof::Proof::use_triple::native,
        Nil,
        None,
    )
{
    let h0 := pure_caller_proof::Proof::use_triple::exported(own, address, l_caller, []);
    let h1 := Elf::compose_exported(
        h0,
        pure_callee_proof::Proof::written,
        l_callee,
        pure_callee_proof::Proof::triple::exported(own, address, l_callee),
        chain(Refl(), Refl()),
        pure_caller_proof::Proof::extern_0::all_open,
        pure_caller_proof::Proof::extern_0::guard.any,
        pure_caller_proof::Proof::extern_0::runs,
        λ _ _ i lt => false_elim(by omega),
        Refl(),
        Refl(),
    );
    Elf::called_with_to_called((), Elf::compose_exported_done(h1))
}
"#,
    );
    assert!(at.beside(&["check", "pure_composed_proof.hthr"]).contains("pure_composed_proof.hthr: checked "));
}

#[test]
fn extern_with_header_rust_contract_and_note() {
    let at = Place::new("multi-obj-artifacts");
    at.write("callee.hthr", CALLEE);
    at.write("caller.hthr", CALLER);

    at.beside(&[
        "build", "callee.hthr",
        "--export", "add_scaled",
        "--export", "double_it",
        "--export", "table_lookup",
        "--obj", "callee.o",
    ]);

    let said = at.beside(&[
        "build", "caller.hthr",
        "--export", "compute",
        "--extern", "add_scaled",
        "--extern", "double_it",
        "--extern", "table_lookup",
        "--obj", "caller.o",
        "--header", "caller.h",
        "--rust", "caller.rs",
        "--contract", "caller.contract",
        "--note",
        "--archive", "libcaller.a",
        "--proof", "caller_proof.hthr",
    ]);
    assert!(said.contains("calls through --extern meet Heather's internal calling contract"), "{said}");

    // The caller has no recursion. The stack depth of an import belongs to the other object.
    for path in ["caller.h", "caller.rs"] {
        let text = at.read(path);
        assert!(text.contains("No fixed stack bound was proved"), "{path}:\n{text}");
        assert!(!text.contains("calls itself"), "{path}:\n{text}");
    }

    // Proof file checks cleanly with 0 axioms and pins every requested artifact.
    assert!(at.beside(&["check", "caller_proof.hthr"]).contains("caller_proof.hthr: checked "));
    let proof = at.read("caller_proof.hthr");
    assert!(!proof.contains("axiom "), "caller_proof.hthr must not contain axioms");
    for needle in [
        "Native::FileMadeExtWithExtras(",
        "theorem notes_read: Native::FileNotesRead(",
        "theorem header_abi_sound: Native::CAbi::HeaderAbiSound(",
        "theorem rust_abi_sound: Native::Rust::RustAbiSound(",
        "theorem contract_is: Native::Contract::render_object_contract(",
        "theorem archive_symtab_sound: Native::ArchiveSound(",
        "Elf::ExportedWithExterns(",
    ] {
        assert!(proof.contains(needle), "missing `{needle}` in caller_proof.hthr");
    }

    // `.note.heather` section and `HEATHER` ELF notes are present in `caller.o`.
    let sh_out = run_stdout(&at, "readelf", &["-SW", "caller.o"]);
    assert!(sh_out.contains(".note.heather"), "missing .note.heather in:\n{sh_out}");
    let notes_out = run_stdout(&at, "readelf", &["-n", "caller.o"]);
    assert!(notes_out.contains("HEATHER"), "missing HEATHER note in:\n{notes_out}");

    // This caller refers both to its own offsets table and to other objects.
    // Compare both reports to the relocations in the resulting ELF, by kind.
    let contract = at.read("caller.contract");
    assert!(contract.contains("export compute: no fixed stack bound proved"), "{contract}");
    assert!(contract.contains("[presumed] imports:") && contract.contains("internal calling contract"), "{contract}");
    let file = fs::read(at.0.join("caller.o")).unwrap();
    let object = String::from_utf8_lossy(&file);
    assert!(object.contains("\nexport.compute=stack:unknown,"), "missing stack status");
    assert!(object.contains("\nimports=heather-internal\n"), "missing import convention");
    let relocs = run_stdout(&at, "readelf", &["-rW", "caller.o"]);
    for kind in ["PC32", "PLT32"] {
        let tag = format!("R_X86_64_{kind}");
        let n = relocs.split_whitespace().filter(|field| *field == tag).count();
        assert!(n > 0, "expected {tag} in:\n{relocs}");
        let suffix = if kind == "PC32" { "," } else { " reloc(s)" };
        assert!(contract.contains(&format!(" {n} {tag}{suffix}")), "{contract}\n{relocs}");
        let key = format!("rela_{}={n}", kind.to_lowercase());
        assert!(object.contains(&format!("\n{key}\n")), "missing {key} in contract note");
    }

    // Compile and run a real Rust Edition 2024 driver linked against `caller.o` + `callee.o`.
    at.write(
        "driver.rs",
        r#"mod caller;

fn expected(x: u64, y: u64) -> u64 {
    const WEIGHTS: [u64; 4] = [10, 20, 30, 40];
    const OFFSETS: [u64; 4] = [100, 200, 300, 400];
    let a = x.wrapping_mul(3).wrapping_add(y);
    let b = x.wrapping_add(x);
    let c = WEIGHTS[(y & 3) as usize];
    let d = OFFSETS[(x & 3) as usize];
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d)
}

fn main() {
    for &x in &[0u64, 1, 2, 3, 19, u64::MAX] {
        for &y in &[0u64, 1, 2, 3, 27, u64::MAX - 3] {
            assert_eq!(caller::compute(x, y), expected(x, y), "mismatch for ({x}, {y})");
        }
    }
}
"#,
    );
    at.run(
        "rustc",
        &[
            "--edition", "2024", "-D", "warnings",
            "-C", "link-arg=caller.o",
            "-C", "link-arg=callee.o",
            "driver.rs", "-o", "driver",
        ],
    );
    at.run("./driver", &[]);
}

#[test]
fn extern_flag_refusals_and_cache() {
    let at = Place::new("multi-obj-refuse");
    at.write("callee.hthr", CALLEE);
    at.write("caller.hthr", CALLER);
    at.write(
        "prog.hthr",
        r#"import std::std;

fn add_scaled(x, y: u64) → u64 { x * 3 + y }
fn double_it(x: u64) → u64 { x + x }
fn bad_nat(x: Nat) → Nat { x + 1 }
fn guarded_add(x: u64, h: x.to_nat() < 10) → u64 { x + 1 }
fn use_add(x, y: u64) → u64 { add_scaled(x, y) + double_it(x) }
fn main() {}
"#,
    );

    // 1. CLI and ABI refusals.
    for (args, why) in [
        (&["build", "prog.hthr", "--extern", "add_scaled"][..], "--extern is for an object file"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "add_scaled", "--pie", "--obj", "r.o"], "--pie is for a program"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "add_scaled", "--stack", "segment", "--obj", "r.o"], "--stack is for a program"),
        (&["build", "prog.hthr", "--export", "add_scaled", "--extern", "add_scaled", "--obj", "r.o"], "cannot be both --export and --extern"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "add_scaled=use_add", "--obj", "r.o"], "collides with exported function"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "add_scaled", "--extern", "add_scaled", "--obj", "r.o"], "duplicate --extern"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "add_scaled=same_sym", "--extern", "double_it=same_sym", "--obj", "r.o"], "two --extern declarations use the symbol"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "a=b=c", "--obj", "r.o"], "invalid --extern"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "does_not_exist", "--obj", "r.o"], "no such function"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "bad_nat", "--obj", "r.o"], "cannot use `bad_nat` with --extern"),
        (&["build", "prog.hthr", "--export", "use_add", "--extern", "guarded_add", "--obj", "r.o"], "erased precondition parameters"),
    ] {
        let (good, said) = heather_beside(&at, args);
        assert!(!good && said.contains(why), "expected failure containing `{why}` for {args:?}, got:\n{said}");
    }

    // 2. Cache invalidation when toggling `--extern` on the same source module and cache.
    at.beside(&["build", "caller.hthr", "--export", "compute", "--obj", "inline1.o"]);
    let sym_inline1 = run_stdout(&at, "readelf", &["-sW", "inline1.o"]);
    assert!(!has_undef_global(&sym_inline1, "add_scaled"), "inline build must not leave UND add_scaled:\n{sym_inline1}");

    at.beside(&["build", "caller.hthr", "--export", "compute", "--extern", "add_scaled", "--obj", "with_ext.o"]);
    let sym_ext = run_stdout(&at, "readelf", &["-sW", "with_ext.o"]);
    assert!(has_undef_global(&sym_ext, "add_scaled"), "--extern build must emit UND add_scaled:\n{sym_ext}");

    at.beside(&["build", "caller.hthr", "--export", "compute", "--obj", "inline2.o"]);
    let sym_inline2 = run_stdout(&at, "readelf", &["-sW", "inline2.o"]);
    assert!(!has_undef_global(&sym_inline2, "add_scaled"), "rebuilt inline object must not reuse --extern cache:\n{sym_inline2}");
    assert_eq!(fs::read(at.0.join("inline1.o")).unwrap(), fs::read(at.0.join("inline2.o")).unwrap());
}
