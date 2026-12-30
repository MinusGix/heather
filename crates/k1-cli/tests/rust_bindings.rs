//! Verified Rust Edition 2024 FFI bindings (`heather build --rust <path>`),
//! compiled with real `rustc --edition 2024 -D warnings` and linked against
//! Heather's proved ELF64 `.o` object files.
mod place;
use place::{IMPORTS, Place, ROOT};
use std::{fs, process::Command};

/// Run `heather` with `--root .` and `HEATHER_LIB_DIR={ROOT}/lib` so `--proof`
/// can import modules written in the test's temporary directory.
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

const MODULE: &str = r#"import std::data::list::buffer;

inductive Found { nothing, small(value: u8), flagged(yes: Bool), large(value: u32) }
inductive Order { less, equal, greater }
inductive KwTag { type, self(v: u8), crate(w: u32) }

fn add_u64(x, y: u64) → u64 { x + y }
fn mix_words(a: u8, b: u32, flag: Bool) → Bool { if flag { a.resize(32) < b } else { b == 0 } }
fn sum_bytes(xs: List<u8>) → u8 {
    let mut s: u8 = 0;
    for x in xs { s := s + x; }
    s
}
fn copied(from, to: List<u16>, n: u64, room: n.to_nat() <= to.len(), fits: n.to_nat() <= from.len()) → List<u16> {
    let mut out = Buffer::mk(to, room);
    for i in n { out[i] := from[i]; }
    out.items
}
fn halves(x: u16) → Pair<u8, u32> { (x.resize(8), x.resize(32) + 65536) }
fn cmp_u64(x, y: u64) → Order { if x < y { Order::less } else if x == y { Order::equal } else { Order::greater } }
fn maybe_bool(x: u64) → Option<Bool> { if x == 0 { None } else { Some(x == 1) } }
fn sort_of(x: u32, b: Bool) → Found {
    if x == 0 { Found::nothing } else if x < 256 { Found::small(x.resize(8)) } else if b { Found::flagged(x < 1000) } else { Found::large(x) }
}
fn type(in: u64, self: u64) → u64 { in + self * 2 }
fn crate(gen: u64, super: u64) → u64 { gen * 10 + super }
fn kw_tag(x: u32) → KwTag {
    if x == 0 { KwTag::type } else if x < 256 { KwTag::self(x.resize(8)) } else { KwTag::crate(x) }
}
fn listed(xs: List<u8>, h: xs == [1, 2]) → u64 { 7 }
"#;

const DRIVER: &str = r#"mod bindings;
use bindings::raw;
use core::mem::{align_of, offset_of, size_of};

// Compile-time ABI layout & discriminant verification against Heather's proved `c_abi::rust` model.
const _: () = {
    assert!(size_of::<raw::halves_result>() == 12);
    assert!(align_of::<raw::halves_result>() == 4);
    assert!(offset_of!(raw::halves_result, first) == 0);
    assert!(offset_of!(raw::halves_result, unused) == 1);
    assert!(offset_of!(raw::halves_result, second) == 8);

    assert!(size_of::<raw::copied_result>() == 16);
    assert!(align_of::<raw::copied_result>() == 8);
    assert!(offset_of!(raw::copied_result, items) == 0);
    assert!(offset_of!(raw::copied_result, length) == 8);

    assert!(size_of::<raw::sort_of_value>() == 4);
    assert!(align_of::<raw::sort_of_value>() == 4);
    assert!(size_of::<raw::sort_of_result>() == 16);
    assert!(align_of::<raw::sort_of_result>() == 8);
    assert!(offset_of!(raw::sort_of_result, way) == 0);
    assert!(offset_of!(raw::sort_of_result, value) == 8);

    assert!(size_of::<raw::maybe_bool_result>() == 16);
    assert!(align_of::<raw::maybe_bool_result>() == 8);
    assert!(offset_of!(raw::maybe_bool_result, way) == 0);
    assert!(offset_of!(raw::maybe_bool_result, value) == 8);

    assert!(size_of::<raw::kw_tag_value>() == 4);
    assert!(align_of::<raw::kw_tag_value>() == 4);
    assert!(size_of::<raw::kw_tag_result>() == 16);
    assert!(align_of::<raw::kw_tag_result>() == 8);
    assert!(offset_of!(raw::kw_tag_result, way) == 0);
    assert!(offset_of!(raw::kw_tag_result, value) == 8);

    assert!(raw::cmp_u64_less == 0);
    assert!(raw::cmp_u64_equal == 1);
    assert!(raw::cmp_u64_greater == 2);

    assert!(raw::maybe_bool_None == 0);
    assert!(raw::maybe_bool_Some == 1);

    assert!(raw::sort_of_nothing == 0);
    assert!(raw::sort_of_small == 1);
    assert!(raw::sort_of_flagged == 2);
    assert!(raw::sort_of_large == 3);

    assert!(raw::kw_tag_type == 0);
    assert!(raw::kw_tag_self == 1);
    assert!(raw::kw_tag_crate == 2);
};

fn main() {
    // Scalar arithmetic and bool conversion.
    assert_eq!(bindings::add_u64(40, 2), 42);
    assert_eq!(bindings::add_u64(u64::MAX, 1), 0);
    assert!(bindings::mix_words(5, 10, true));
    assert!(!bindings::mix_words(10, 5, true));
    assert!(bindings::mix_words(99, 0, false));
    assert!(!bindings::mix_words(0, 1, false));

    // Read-only slice and empty slice.
    assert_eq!(bindings::sum_bytes(&[]), 0);
    assert_eq!(bindings::sum_bytes(&[10, 20, 30, 200]), 4);

    // Mutable slice write returning raw::copied_result without fabricating lifetimes.
    let from = [1u16, 2, 65535, 4];
    let mut to = [9u16, 9, 9, 9, 9];
    let copied = bindings::copied(&from, &mut to, 3);
    assert_eq!(copied.items, to.as_mut_ptr());
    assert_eq!(copied.length, 5);
    assert_eq!(to, [1, 2, 65535, 9, 9]);
    let mut empty: [u16; 0] = [];
    let empty_res = bindings::copied(&[], &mut empty, 0);
    assert_eq!(empty_res.length, 0);

    // Padded pair return (wrapper tuple + raw struct).
    assert_eq!(bindings::halves(0xabcd), (0xcd, 0x1abcd));
    let raw_h = unsafe { raw::halves(0x1234) };
    assert_eq!((raw_h.first, raw_h.second), (0x34, 0x11234));

    // Fieldless enum return.
    assert_eq!(bindings::cmp_u64(1, 2), bindings::cmp_u64_result::less);
    assert_eq!(bindings::cmp_u64(5, 5), bindings::cmp_u64_result::equal);
    assert_eq!(bindings::cmp_u64(9, 2), bindings::cmp_u64_result::greater);

    // Option<Bool> return (UB-safe u8 raw payload + bool wrapper).
    assert_eq!(bindings::maybe_bool(0), bindings::maybe_bool_result::None);
    assert_eq!(bindings::maybe_bool(1), bindings::maybe_bool_result::Some(true));
    assert_eq!(bindings::maybe_bool(2), bindings::maybe_bool_result::Some(false));

    // Tagged union return.
    assert_eq!(bindings::sort_of(0, true), bindings::sort_of_result::nothing);
    assert_eq!(bindings::sort_of(200, true), bindings::sort_of_result::small(200));
    assert_eq!(bindings::sort_of(999, true), bindings::sort_of_result::flagged(true));
    assert_eq!(bindings::sort_of(1000, true), bindings::sort_of_result::flagged(false));
    assert_eq!(bindings::sort_of(4_000_000_000, false), bindings::sort_of_result::large(4_000_000_000));

    // Rust keywords & NOT_RAW keywords on functions, parameters, and constructors.
    assert_eq!(bindings::r#type(7, 10), 27);
    assert_eq!(bindings::crate_(3, 4), 34);
    assert_eq!(bindings::kw_tag(0), bindings::kw_tag_result::r#type);
    assert_eq!(bindings::kw_tag(42), bindings::kw_tag_result::self_(42));
    assert_eq!(bindings::kw_tag(1000), bindings::kw_tag_result::crate_(1000));

    // Unguarded precondition wrapper requires `unsafe`.
    let listed_val = unsafe { bindings::listed(&[1, 2]) };
    assert_eq!(listed_val, 7);
}
"#;

#[test]
fn a_rust_program_links_and_calls_proved_code() {
    let at = Place::new("rust-e2e");
    at.write("sample.hthr", &format!("{IMPORTS}{MODULE}"));
    let exports = [
        "add_u64", "mix_words", "sum_bytes", "copied", "halves",
        "cmp_u64", "maybe_bool", "sort_of", "type", "crate", "kw_tag", "listed",
    ].map(|name| ["--export", name]).concat();
    let said = at.beside(&[
        &["build", "sample.hthr", "--obj", "lib.o", "--header", "lib.h", "--rust", "bindings.rs", "--proof", "proof.hthr"],
        &exports[..],
    ].concat());
    assert!(
        said.contains("and the header matches the C99/System V ABI, and the Rust bindings match the Rust #[repr(C)]/System V ABI."),
        "{said}"
    );

    let bindings = at.read("bindings.rs");
    for expected in [
        "pub mod raw {",
        "unsafe extern \"C\" {",
        "#[link_name = \"type\"]\n    pub fn r#type(r#in: u64, self_: u64) -> u64;",
        "#[link_name = \"crate\"]\n    pub fn crate_(r#gen: u64, super_: u64) -> u64;",
        "pub union sort_of_value {",
        "pub union kw_tag_value {",
        "pub struct maybe_bool_result {\n    pub way: u64,\n    pub value: u8,\n}",
        "pub fn add_u64(x: u64, y: u64) -> u64 {",
        "pub fn sum_bytes(xs: &[u8]) -> u8 {",
        "pub fn copied(from: &[u16], to: &mut [u16], n: u64) -> self::raw::copied_result {",
        "pub fn halves(x: u16) -> (u8, u32) {",
        "pub fn r#type(r#in: u64, self_: u64) -> u64 {",
        "pub fn crate_(r#gen: u64, super_: u64) -> u64 {",
        "/// # Safety\n///\n/// The caller must guarantee these unguarded preconditions:\n/// - h: xs == [1, 2]\npub unsafe fn listed(xs: &[u8]) -> u64 {",
    ] {
        assert!(bindings.contains(expected), "missing `{expected}` in:\n{bindings}");
    }
    // Only `listed` has an unguarded precondition; every other wrapper must be a safe `pub fn`.
    assert_eq!(bindings.matches("pub unsafe fn ").count(), 1, "{bindings}");

    // Standalone compilation (both default and `#![no_std]`) with `-D warnings` must succeed with zero warnings.
    at.run("rustc", &["--edition", "2024", "--crate-type", "lib", "-D", "warnings", "bindings.rs", "-o", "libbindings.rlib"]);
    at.write("nostd_lib.rs", "#![no_std]\npub mod bindings;\n");
    at.run("rustc", &["--edition", "2024", "--crate-type", "lib", "-D", "warnings", "nostd_lib.rs", "-o", "libnostd.rlib"]);

    // Link and run the Rust Edition 2024 driver against `lib.o` at both -O0 and -O2 with `-D warnings`.
    at.write("driver.rs", DRIVER);
    for opt in ["0", "2"] {
        at.run("rustc", &[
            "--edition", "2024", "-D", "warnings",
            "-C", &format!("opt-level={opt}"),
            "-C", "link-arg=lib.o",
            "driver.rs", "-o", "driver",
        ]);
        at.run("./driver", &[]);
    }

    // Proof file checks cleanly and pins both `rust_right` and `rust_abi_sound`.
    assert!(at.beside(&["check", "proof.hthr"]).contains("proof.hthr: checked "));
    let proof = at.read("proof.hthr");
    for theorem in ["theorem header_right:", "theorem header_abi_sound:", "theorem rust_right:", "theorem rust_abi_sound:"] {
        assert!(proof.contains(theorem), "missing `{theorem}` in proof.hthr");
    }
    let (r_start, r_end) = (proof.find("fn rust_bindings →").unwrap(), proof.find("theorem rust_right").unwrap());
    let r_bytes: Vec<_> = proof[r_start..r_end].match_indices("\\x").map(|(i, _)| r_start + i + 2).collect();
    let pinned: Vec<_> = r_bytes.iter().map(|&i| u8::from_str_radix(&proof[i..i + 2], 16).unwrap()).collect();
    assert_eq!(pinned, fs::read(at.0.join("bindings.rs")).unwrap());

    // Tampering with a single byte of `fn rust_bindings` in `proof.hthr` must be rejected by `heather check`.
    let byte = r_bytes[0];
    let flipped = u8::from_str_radix(&proof[byte..byte + 2], 16).unwrap() ^ 1;
    at.write("wrong_rust.hthr", &format!("{}{flipped:02x}{}", &proof[..byte], &proof[byte + 2..]));
    let (good, said) = heather_beside(&at, &["check", "wrong_rust.hthr"]);
    assert!(!good && said.contains("theorem rust_right: "), "{said}");
}

#[test]
fn rust_bindings_work_without_header_and_respect_cache() {
    let at = Place::new("rust-solo");
    at.write("solo.hthr", &format!("{IMPORTS}fn inc(x: u64) → u64 {{ x + 1 }}\n"));

    // `--rust` alone with `--obj` (no `--header`).
    at.beside(&["build", "solo.hthr", "--export", "inc", "--obj", "solo.o", "--rust", "solo.rs"]);
    assert!(at.0.join("solo.o").is_file());
    assert!(at.0.join("solo.rs").is_file());
    assert!(!at.0.join("solo.h").exists());
    let first = at.read("solo.rs");
    assert!(first.contains("pub fn inc(x: u64) -> u64 {"), "{first}");

    // Rebuild without `--rust`, then with `--rust` and `--proof`: cache keys stay distinct and proof checks.
    at.beside(&["build", "solo.hthr", "--export", "inc", "--obj", "no_rust.o", "--header", "no_rust.h", "--proof", "no_rust.hthr"]);
    assert!(!at.read("no_rust.hthr").contains("theorem rust_right:"));

    at.beside(&["build", "solo.hthr", "--export", "inc", "--obj", "with_rust.o", "--rust", "with_rust.rs", "--proof", "with_rust.hthr"]);
    assert_eq!(at.read("with_rust.rs"), first);
    assert!(at.read("with_rust.hthr").contains("theorem rust_right:"));
    assert!(at.beside(&["check", "with_rust.hthr"]).contains("with_rust.hthr: checked "));
}

#[test]
fn rust_flag_refusals_are_clear() {
    let at = Place::new("rust-refuse");
    at.write("prog.hthr", &format!("{IMPORTS}fn main() {{}}\nfn inc(x: u64) → u64 {{ x + 1 }}\nfn crate(x: u64) → u64 {{ x }}\nfn crate_(x: u64) → u64 {{ x + 1 }}\n"));

    for (args, why) in [
        (&["build", "prog.hthr", "--rust", "prog.rs"][..], "--rust is for an object file, and no function is exported"),
        (&["build", "prog.hthr", "--export", "inc", "--obj", "f.o", "--rust", "f.rs", "--pie"], "--pie is for a program"),
        (&["build", "prog.hthr", "--export", "inc", "--obj", "f.o", "--rust", "f.o"], "distinct"),
        (&["build", "prog.hthr", "--export", "inc", "--obj", "f.o", "--rust", "prog.hthr"], "overwrite"),
        (&["build", "prog.hthr", "--export", "crate", "--export", "crate_", "--obj", "c.o", "--rust", "c.rs"], "Rust needs different names"),
    ] {
        let (good, said) = at.heather(args);
        assert!(!good && said.contains(why), "{args:?}\n{said}");
    }
}
