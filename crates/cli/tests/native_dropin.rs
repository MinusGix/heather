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
//! links beside it and sorts against `qsort`.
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
    let assembly = dir.join(format!("{function}.s"));
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["compile-owned", file, function, "--asm", assembly.to_str().unwrap()])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    let said = text(&out);
    assert!(out.status.success(), "{function}: {said}");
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
        .args(["check", "--deny-axioms", "examples/owned-native/dropin.hthr"])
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
