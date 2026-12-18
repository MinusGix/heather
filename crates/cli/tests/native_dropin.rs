//! Drop-in `.o` replacements, stage D0 of
//! docs/native/verified-drop-in-equivalence-design.md: `owned fn` cores with
//! a mathematical specification proved with no axioms
//! (examples/owned-native/dropin.hthr), compiled by `heather compile-owned
//! --asm` with the certificate's unconditional `EndToEnd`, assembled by GNU
//! `as` into ordinary System V relocatable objects, and linked into C.
//!
//! `memchr8` goes behind a ten-line C adapter with libc's own signature,
//! `void *memchr(const void *, int, size_t)`: the client is plain C that
//! calls `memchr` (built with `-fno-builtin`, so the call is a call), and the
//! executable's definition interposes on libc's. A counter in the adapter
//! shows the calls reached it. `sort_u64` (examples/owned-native/nested.hthr)
//! links beside it and sorts against `qsort`. `crc32`
//! (examples/owned-native/crc.hthr) builds its table in a stack array its
//! shim carves, and goes behind zlib's `crc32_z` signature against a bitwise
//! reference.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/native-dropin-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// `function` of `file` compiled to `<dir>/<function>.s`, its certificate
/// kernel-checked through `EndToEnd`, then assembled to `<function>.o`.
fn object(dir: &Path, file: &str, function: &str, declaration: &str) -> PathBuf {
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["compile-owned", file, function, "--asm"]).arg(dir.join(format!("{function}.s")))
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    assert!(out.status.success(), "{function}: {}", text(&out));
    assemble(dir, function, declaration, &text(&out))
}

fn objects<const N: usize>(dir: &Path, file: &str, exports: [(&str, &str); N]) -> [PathBuf; N] {
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["compile-owned", file]).args(exports.map(|(name, _)| name)).arg("--asm-dir").arg(dir)
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    let said = text(&out);
    assert!(out.status.success(), "{file}: {said}");
    // Check each report independently so a neighboring export cannot
    // satisfy the certificate or C signature assertions.
    let mut reports = said.split("export ").skip(1);
    let paths = exports.map(|(name, declaration)| {
        let report = reports.next().expect("missing export report");
        assert_eq!(report.lines().next(), Some(name), "{said}");
        assemble(dir, name, declaration, report)
    });
    assert!(reports.next().is_none(), "{said}");
    paths
}

fn assemble(dir: &Path, function: &str, declaration: &str, said: &str) -> PathBuf {
    let assembly = dir.join(format!("{function}.s"));
    assert!(said.contains("kernel-checked") && said.contains("`EndToEnd` at them") && said.contains(declaration), "{function}: {said}");
    let object = dir.join(format!("{function}.o"));
    let out = Command::new("as").arg(&assembly).arg("-o").arg(&object).output().unwrap();
    assert!(out.status.success(), "{function}: {}", text(&out));
    // A System V relocatable object (ET_REL, x86-64) defining the symbol.
    let bytes = std::fs::read(&object).unwrap();
    assert!(bytes.starts_with(b"\x7fELF\x02\x01") && bytes[16] == 1 && bytes[18] == 62, "{function}.o is not an x86-64 ELF relocatable object");
    let nm = Command::new("nm").arg(&object).output().unwrap();
    assert!(String::from_utf8_lossy(&nm.stdout).contains(&format!(" T {function}")), "{}", text(&nm));
    object
}

#[test]
fn dropin_spec_has_no_axioms() {
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["check", "--deny-axioms", "examples/owned-native/dropin.hthr", "examples/owned-native/crc.hthr",
            "examples/owned-native/levenshtein_specialize.hthr"])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
}

#[test]
fn dropin_objects_link_into_c_behind_libc_signatures() {
    let dir = scratch("link");
    let memchr8 = object(&dir, "examples/owned-native/dropin.hthr", "memchr8", "uint64_t memchr8(const uint8_t *s, uint64_t s_len, uint8_t c, uint64_t n);");
    let sort = object(&dir, "examples/owned-native/nested.hthr", "sort_u64", "void sort_u64(uint64_t *xs, uint64_t xs_len, uint64_t n);");
    // The thin C-ABI adapter: libc's `memchr` over the verified core. Outside
    // the proof, as the `.s` file's shim is.
    let adapter = dir.join("memchr_abi.c");
    std::fs::write(&adapter, r#"
#include <stddef.h>
#include <stdint.h>
uint64_t memchr8(const uint8_t *s, uint64_t s_len, uint8_t c, uint64_t n);
unsigned long memchr_calls;
void *memchr(const void *s, int c, size_t n) {
    ++memchr_calls;
    uint64_t k = memchr8(s, n, (uint8_t)c, n);
    return k < n ? (void *)((const uint8_t *)s + k) : NULL;
}
"#).unwrap();
    let client = dir.join("client.c");
    std::fs::write(&client, r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern unsigned long memchr_calls;
void sort_u64(uint64_t *xs, uint64_t xs_len, uint64_t n);

static uint64_t state = 7;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407); return state >> 11; }

static const void *memchr_ref(const void *s, int c, size_t n) {
    const unsigned char *p = s;
    for (size_t i = 0; i < n; ++i) if (p[i] == (unsigned char)c) return p + i;
    return NULL;
}
static int by_value(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    unsigned char buf[300];
    unsigned long calls = 0;
    for (unsigned round = 0; round < 20000; ++round) {
        size_t n = next() % 301;
        for (size_t i = 0; i < sizeof buf; ++i) buf[i] = (unsigned char)(next() % 16);
        // Sometimes absent, sometimes past a byte (only its low byte counts).
        int c = round % 7 == 0 ? 0x100 + (int)(next() % 16) : (int)(next() % 20) - 2;
        if (memchr(buf, c, n) != memchr_ref(buf, c, n)) { printf("memchr %u\n", round); return 1; }
        ++calls;
    }
    if (memchr("", 'a', 0) != NULL) { puts("memchr empty"); return 2; }
    ++calls;
    const char *text = "drop-in verified";
    if (memchr(text, 'v', strlen(text)) != text + 8) { puts("memchr text"); return 3; }
    ++calls;
    if (memchr_calls != calls) { printf("memchr reached the adapter %lu times of %lu\n", memchr_calls, calls); return 4; }

    uint64_t xs[64], ref[64];
    for (unsigned round = 0; round < 2000; ++round) {
        uint64_t n = next() % 65;
        for (unsigned i = 0; i < 64; ++i) xs[i] = ref[i] = round % 3 ? next() : next() % 5;
        sort_u64(xs, 64, n);
        qsort(ref, n, sizeof ref[0], by_value);
        if (memcmp(xs, ref, sizeof xs)) { printf("sort_u64 %u\n", round); return 5; }
    }
    puts("drop-in objects agree with C");
    return 0;
}
"#).unwrap();
    let binary = dir.join("client");
    let built = Command::new("cc").args(["-std=c11", "-O2", "-fno-builtin", "-Wall", "-Wextra", "-Werror"])
        .arg(&client).arg(&adapter).arg(&memchr8).arg(&sort).arg("-o").arg(&binary).output().unwrap();
    assert!(built.status.success(), "{}", text(&built));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success() && text(&out).contains("drop-in objects agree with C"), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

// Look only at the certified .byte stream. A REP in the shim would not
// exercise the lowering proof, and the instruction can cross a line.
fn program_bytes(assembly: &str) -> Vec<u8> {
    assembly.lines().filter_map(|line| line.trim().strip_prefix(".byte "))
        .flat_map(|line| line.split(',').map(|b| u8::from_str_radix(b.trim().trim_start_matches("0x"), 16).unwrap()))
        .collect()
}

// The compact byte loops jump over their first MOVZX to the guard.
// Check both displacements, including that JB takes us back to MOVZX.
fn rotated_byte_loops(bytes: &[u8]) -> Vec<&[u8]> {
    bytes.windows(7).enumerate().filter_map(|(i, b)| {
        if b[0] != 0xeb || b[1] > 127 || b[2] & 0xf8 != 0x48 || b[3..5] != [0x0f, 0xb6] { return None; }
        let start = i + 2;
        let guard = start + b[1] as usize;
        let end = guard + 5;
        let test = bytes.get(guard..end)?;
        (test[0] & 0xf8 == 0x48 && test[1] == 0x39 && test[2] & 0xc0 == 0xc0 && test[3] == 0x72 &&
            end.checked_add_signed(test[4] as i8 as isize) == Some(start)).then(|| &bytes[start..end])
    }).collect()
}

fn has_stos(assembly: &str, wide: bool) -> bool {
    let bytes = program_bytes(assembly);
    let opcode: &[u8] = if wide { &[0xf3, 0x48, 0xab] } else { &[0xf3, 0xab] };
    bytes.windows(opcode.len()).any(|window| window == opcode)
}

#[test]
fn owned_bulk_fills_respect_count_and_word_width() {
    let dir = scratch("fill");
    let file = "lib/lang/ownership/owned_stack.hthr";
    let [d, q] = objects(&dir, file, [
        ("stack_fill_u32", "void stack_fill_u32(uint32_t *w, uint64_t w_len, uint32_t v);"),
        ("stack_fill_u64", "void stack_fill_u64(uint64_t *w, uint64_t w_len, uint64_t v);"),
    ]);
    let variants = "lib/_tests/lang/ownership/owned_fill_tests.hthr";
    let [counted, local] = objects(&dir, variants, [
        ("while_fill", "void while_fill(uint64_t *w, uint64_t w_len, uint64_t v);"),
        ("local_fill", "void local_fill(uint32_t *w, uint64_t w_len, uint32_t v);"),
    ]);
    for (name, wide) in [("stack_fill_u32", false), ("stack_fill_u64", true), ("while_fill", true), ("local_fill", false)] {
        let assembly = std::fs::read_to_string(dir.join(format!("{name}.s"))).unwrap();
        assert!(has_stos(&assembly, wide), "{assembly}");
    }
    // Exercise the helpers directly. CRC overwrites its table, so a
    // missing or truncated initialization could escape a checksum test.
    let client = dir.join("fill.c");
    std::fs::write(&client, r#"
#include <stdint.h>
void stack_fill_u32(uint32_t *, uint64_t, uint32_t);
void stack_fill_u64(uint64_t *, uint64_t, uint64_t);
void while_fill(uint64_t *, uint64_t, uint64_t);
void local_fill(uint32_t *, uint64_t, uint32_t);
int main(void) {
    const uint32_t d = UINT32_C(0xf1e2d3c4);
    const uint64_t q = UINT64_C(0xf1e2d3c4b5a69788);
    for (unsigned n = 0; n <= 257; ++n) {
        uint32_t a[259], c[259];
        uint64_t b[259], e[259];
        for (unsigned i = 0; i < 259; ++i) a[i] = b[i] = c[i] = e[i] = i + 1;
        stack_fill_u32(a + 1, n, d);
        stack_fill_u64(b + 1, n, q);
        local_fill(c + 1, n, d);
        while_fill(e + 1, n, q);
        for (unsigned i = 0; i < 259; ++i) {
            int written = i > 0 && i <= n;
            if (a[i] != (written ? d : i + 1)) return 1;
            if (b[i] != (written ? q : i + 1)) return 2;
            if (c[i] != a[i]) return 3;
            if (e[i] != b[i]) return 4;
        }
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("fill");
    let out = Command::new("cc").arg("-O2").arg(client).arg(d).arg(q).arg(counted).arg(local).arg("-o").arg(&binary).output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}: {}", out.status, text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn crc32_with_a_stack_table_links_behind_zlibs_signature() {
    let dir = scratch("crc32");
    let crc32 = object(&dir, "examples/owned-native/crc.hthr", "crc32", "uint32_t crc32(uint32_t crc, const uint8_t *s, uint64_t s_len);");
    // The table is no parameter of the C function: the `.s` file's shim
    // carves it from its own frame.
    let assembly = std::fs::read_to_string(dir.join("crc32.s")).unwrap();
    assert!(has_stos(&assembly, false), "{assembly}");
    assert_eq!(rotated_byte_loops(&program_bytes(&assembly)).len(), 1);
    assert!(assembly.contains("stack-array System V entry bytes are certified") && assembly.contains("the shim's 1040 "), "{assembly}");
    let cert = std::fs::read_to_string(dir.join("crc32_certificate.hthr")).unwrap();
    assert!(cert.contains("SysvArraysEntry<M>(") && cert.contains("blocks, [SysvNarrow(0, 4)], 3, [Scratch(4, 256)], ["));
    let client = dir.join("client.c");
    std::fs::write(&client, r#"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
uint32_t crc32(uint32_t crc, const uint8_t *s, uint64_t s_len);
/* zlib's signature, over the verified core. */
static unsigned long crc32_z(unsigned long crc, const unsigned char *buf, size_t len) {
    return crc32((uint32_t)crc, buf, len);
}

static uint64_t state = 11;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407); return state >> 11; }

static uint32_t crc32_ref(uint32_t crc, const unsigned char *p, size_t n) {
    crc = ~crc;
    for (size_t i = 0; i < n; ++i) {
        crc ^= p[i];
        for (int k = 0; k < 8; ++k) crc = crc & 1 ? (crc >> 1) ^ 0xEDB88320u : crc >> 1;
    }
    return ~crc;
}

int main(void) {
    if (crc32_z(0, (const unsigned char *)"123456789", 9) != 0xCBF43926u) { puts("crc32 check value"); return 1; }
    if (crc32_z(0, (const unsigned char *)"", 0) != 0) { puts("crc32 empty"); return 2; }
    unsigned char buf[600];
    for (unsigned round = 0; round < 3000; ++round) {
        size_t n = next() % 601;
        for (size_t i = 0; i < n; ++i) buf[i] = (unsigned char)next();
        uint32_t seed = round % 4 ? (uint32_t)next() : 0;
        if (crc32_z(seed, buf, n) != crc32_ref(seed, buf, n)) { printf("crc32 %u\n", round); return 3; }
        /* Chained over a split, as zlib's callers do. */
        size_t cut = n ? next() % n : 0;
        if (crc32_z(crc32_z(seed, buf, cut), buf + cut, n - cut) != crc32_ref(seed, buf, n)) { printf("crc32 chained %u\n", round); return 4; }
    }
    puts("crc32 agrees with C");
    return 0;
}
"#).unwrap();
    let binary = dir.join("client");
    let built = Command::new("cc").args(["-std=c11", "-O2", "-fno-builtin", "-Wall", "-Wextra", "-Werror"])
        .arg(&client).arg(&crc32).arg("-o").arg(&binary).output().unwrap();
    assert!(built.status.success(), "{}", text(&built));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success() && text(&out).contains("crc32 agrees with C"), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn levenshtein_minimum_and_native_byte_distances() {
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["axioms", "distance_optimal", "--deny-axioms", "examples/owned-native/levenshtein_proof.hthr"])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    assert!(out.status.success() && text(&out).contains("distance_optimal: no axioms"), "{}", text(&out));

    let dir = scratch("levenshtein");
    let [fast, masks, scan] = objects(&dir, "examples/owned-native/levenshtein.hthr", [
        ("distance", "uint64_t distance(const uint8_t *pattern, uint64_t pattern_len, const uint8_t *text, uint64_t text_len);"),
        ("masks", "void masks(uint64_t *t, uint64_t t_len, const uint8_t *pattern, uint64_t pattern_len);"),
        ("scan", "uint64_t scan(const uint64_t *t, uint64_t t_len, const uint8_t *text, uint64_t text_len, uint64_t m);"),
    ]);
    let row = object(&dir, "examples/owned-native/levenshtein_row.hthr", "row_distance",
        "uint64_t row_distance(const uint8_t *pattern, uint64_t pattern_len, const uint8_t *text, uint64_t text_len);");
    // One dispatch and two loop tests. Only the fallback still needs
    // the fused table guard. The fast arm must justify pruning it.
    let cert = std::fs::read_to_string(dir.join("masks_certificate.hthr")).unwrap();
    let branches = |prefix: &str| cert.lines().filter(|line|
        line.starts_with(prefix) && line.contains("bytes_level::Branch(")
    ).count();
    assert_eq!(branches("fn levenshtein_masks_input_k"), 2);
    assert_eq!(branches("fn levenshtein_masks_k"), 4);
    assert_eq!(cert.matches("Edit::PruneBy(").count(), 1);
    // Both schemas use one replay per optimized loop, including the
    // versioned builder when it appears inside distance.
    for (name, shared) in [("masks", 1), ("scan", 1), ("distance", 2)] {
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert_eq!(cert.matches("owned_plans::replay_words(").count(), shared, "{name}");
        assert_eq!(cert.matches("place_replay_one_of(").count(), 2 * shared, "{name}");
    }
    // Stable library slots (function_ir_rules::library). Require both
    // rewrites in the certified loop, including the one inside distance.
    for name in ["scan", "distance"] {
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        for (slot, rule) in [(46, "xor_or_mask"), (47, "masked_add_carries")] {
            assert!(cert.contains(&format!("Edit::Rule({slot},")), "{name} did not use {rule}");
        }
    }
    for name in ["distance", "row_distance", "masks", "scan"] {
        let assembly = std::fs::read_to_string(dir.join(format!("{name}.s"))).unwrap();
        assert!(assembly.contains("precondition: closed"), "{assembly}");
        assert_eq!(has_stos(&assembly, true), matches!(name, "distance" | "row_distance"), "{name}");
        if matches!(name, "distance" | "row_distance") {
            let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
            let count = if name == "distance" { 256 } else { 65 };
            assert!(assembly.contains("stack-array System V entry bytes are certified"));
            assert!(cert.contains("SysvArraysEntry<M>(") && cert.contains(&format!("blocks, [], 4, [Scratch(8, {count})], [")));
        }
        let bytes = program_bytes(&assembly);
        // MOVZX r64, byte [base + index] in both builder arms, the
        // scan, and the two row loops. SIB index 100 needs REX.X.
        let indexed = bytes.windows(5).filter(|b|
            b[0] & 0xf8 == 0x48 && b[1] == 0x0f && b[2] == 0xb6 &&
            b[3] & 0xc7 == 4 && b[4] & 0xc0 == 0 && (b[4] & 0x38 != 0x20 || b[0] & 2 != 0)
        ).count();
        assert_eq!(indexed, match name { "scan" => 1, "distance" => 3, _ => 2 }, "{name}");
        // REX.W 09 /r with mod 00, SIB and scale eight. Expect one in
        // each builder arm, independent of register allocation.
        let updates = bytes.windows(4).enumerate().filter_map(|(i, b)|
            (b[0] & 0xf8 == 0x48 && b[1] == 0x09 && b[2] & 0xc7 == 4 && b[3] & 0xc0 == 0xc0).then_some(i)
        ).collect::<Vec<_>>();
        assert_eq!(updates.len(), if matches!(name, "masks" | "distance") { 2 } else { 0 }, "{name}");
        let loops = rotated_byte_loops(&bytes);
        if name != "row_distance" { assert_eq!(loops.len(), indexed, "{name}"); }
        if let [fast, _] = updates[..] {
            let body = loops[0];
            assert_eq!(body.len(), 21, "{name}: {body:02x?}");
            assert_eq!(&body[5..9], &bytes[fast..fast + 4]);
            // MOV r32, imm32 uses B8+r, optionally preceded by REX.
            assert!(!body.windows(5).any(|b| b[0] & 0xf8 == 0xb8 &&
                (b[1..] == 1u32.to_le_bytes() || b[1..] == 256u32.to_le_bytes())), "{name}: {body:02x?}");
        }
    }
    if std::is_x86_feature_detected!("popcnt") {
        let binary = dir.join("client");
        let built = Command::new("cc").args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(root().join("examples/owned-native/levenshtein_test.c"))
            .arg(fast).arg(row).arg(masks).arg(scan).arg("-o").arg(&binary).output().unwrap();
        assert!(built.status.success(), "{}", text(&built));
        let out = Command::new(&binary).output().unwrap();
        assert!(out.status.success() && text(&out).contains("cases passed"), "{}", text(&out));
    }
    std::fs::remove_dir_all(dir).unwrap();
}
