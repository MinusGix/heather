#![forbid(unsafe_code)]

use heather_k1_modules::{check_files, files};
use std::{fs, path::Path};

const REPO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

#[test]
fn reader_promoted_instances_and_word_sint_synthesize() {
    let dir = std::env::temp_dir().join(format!("heather-reader-inst-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let entry = dir.join("check_reader.hthr");
    fs::write(
        &entry,
        r#"
import std::core;
import std::data::bitvec::byte;
import std::data::list::list;
import std::parse;
import std::tactic::ground;
import std::word;

// Verify `std::word` exports `sint` directly.
fn zero_i32() → i32 { SInt::of_nat(0) }
theorem word_exports_sint: zero_i32().to_int() = 0 { Refl() }

fn pick_a(c: u8) → Option<ℕ> {
    if c == b'a' { Some(1) } else { None }
}

// 1. `Reader::recognize` synthesizes automatically and yields the `recognize` word relation.
theorem recognize_synthesizes(w: List<u8>, a: ℕ):
    Parser::recognize(pick_a, "a").Word(w, a) ↔ ∃ x: u8, w = [x] ∧ pick_a(x) = Some(a)
{
    ⟨λ h => h, λ h => h⟩
}

// 2. `Reader::fail` synthesizes automatically and yields `Empty`.
theorem fail_synthesizes(w: List<u8>, a: ℕ):
    (Parser::fail("none"): Parser<u8, ℕ>).Word(w, a) ↔ Empty
{
    ⟨λ h => h, λ h => h⟩
}

// 3. `Reader::exact` synthesizes automatically and yields the exact-item word relation.
theorem exact_synthesizes(w: List<u8>, x: u8):
    Parser::exact(b'a', "`a`").Word(w, x) ↔ w = [b'a'] ∧ x = b'a'
{
    ⟨λ h => h, λ h => h⟩
}

// 4. `Reader::separated` synthesizes automatically and yields `Parser::Separated`.
theorem separated_synthesizes(w: List<u8>, xs: List<u8>):
    Parser::exact(b'a', "`a`").separated(Parser::exact(b',', "`,`")).Word(w, xs)
        ↔ Parser::Separated(
            Parser::exact(b'a', "`a`").Word(),
            Parser::exact(b',', "`,`").then(Parser::exact(b'a', "`a`")).Word(),
            w,
            xs,
        )
{
    ⟨λ h => h, λ h => h⟩
}

// 5. Fallback: `p.some()` on non-`one_of` `p` declines `Reader::some_items`, peels `Parser::some`,
//    unfolds to `Parser::bind`, and synthesizes cleanly.
theorem some_non_one_of_falls_back(w: List<u8>, xs: List<ℕ>):
    Parser::recognize(pick_a, "a").some().Word(w, xs)
        ↔ Parser::recognize(pick_a, "a").some().Word(w, xs)
{
    ⟨λ h => h, λ h => h⟩
}

theorem some_recognize_whole:
    Parser::recognize(pick_a, "a").some().whole(b"aa") = Ok([1, 1])
{
    Refl()
}

// 6. Transparent Sort marker wrappers (like `Native::unguessable`) beat `Head::Fst(pkg)`
//    instances (like `Nat::le_decide`) when the marker appears in the goal, while plain
//    `x < y` still selects the `Head::Fst(pkg)` instance.
fn marked(P: Sort) → Sort { P }
class Pick(P: Sort) {
    via_marker: Bool,
}
inst fn pick_lt({ x, y: u64 }) → Pick(x < y) { Pick { via_marker: false } }
inst fn pick_marked<P>(inst p: Pick(P)) → Pick(marked(P)) { Pick { via_marker: true } }
fn picked_flag(P: Sort, inst p: Pick(P)) → Bool { p.via_marker }
theorem marked_beats_fst(x, y: u64): picked_flag(marked(x < y)) = true { Refl() }
theorem plain_uses_fst(x, y: u64): picked_flag(x < y) = false { Refl() }
"#,
    )
    .unwrap();
    let lib = Path::new(REPO).join("lib");
    let cache = Path::new(REPO).join("target/k1-cache");
    let sources = files::discover_all(&[entry.as_path()], &lib).unwrap();
    let result = check_files(&cache, &sources);
    let _ = fs::remove_dir_all(&dir);
    if let Err(e) = result {
        panic!("reader promoted instances test failed: {e}");
    }
}
