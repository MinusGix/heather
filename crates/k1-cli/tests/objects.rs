//! Object files with code from the compiler in Heather, linked into C programs.
//! What the code does is proved. These check what the proof assumes: that a
//! linker, a loader and a C compiler do what `lib/native/object` and the
//! convention say, and that the header fits.
use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

/// A folder for one test, with the library's cache.
struct Place(PathBuf);

impl Place {
    fn new(test: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-objects-{}-{test}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }
    fn heather(&self, args: &[&str]) -> (bool, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
            .current_dir(&self.0).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }
    fn ok(&self, args: &[&str]) -> String {
        let (good, said) = self.heather(args);
        assert!(good, "{args:?}\n{said}");
        said
    }
    fn write(&self, name: &str, text: &str) { fs::write(self.0.join(name), text).unwrap() }
    fn read(&self, name: &str) -> String { fs::read_to_string(self.0.join(name)).unwrap() }
    fn run(&self, program: &str, args: &[&str]) {
        let out = Command::new(program).args(args).current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}\n{}{}", out.status, String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.stderr.is_empty(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
impl Drop for Place { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

/// Compare with the plain C version of each function, on buffers that end where
/// a page ends that nobody may read.
const CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "found.h"
#include <stdio.h>
#include <stddef.h>
#include <sys/mman.h>
#define CHECK(x) do { if (!(x)) { printf("%s at n = %d\n", #x, (int)n); return 1; } } while (0)

static uint32_t next(void) { static uint32_t x = 2463534242u; x ^= x << 13; x ^= x >> 17; x ^= x << 5; return x; }
/* The last n bytes of a page, before one that can't be read. */
static uint8_t *room(uint64_t n) {
    uint8_t *p = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || mprotect(p + 4096, 4096, PROT_NONE)) return NULL;
    return p + 4096 - n;
}

int main(void) {
    uint64_t n = 0;
    CHECK(sum(NULL, 0) == 0);
    CHECK(memchr(NULL, 0, 0, 7).way == 0);
    CHECK(memcmp(NULL, 0, NULL, 0, 0) == 1);
    CHECK(lower_bound(NULL, 0, 5, 0) == 0);
    /* The upper bits of an argument that is shorter than its register can be anything. */
    struct memchr_result (*wide)(const uint8_t *, uint64_t, uint64_t, uint64_t) = (struct memchr_result (*)(const uint8_t *, uint64_t, uint64_t, uint64_t))(void (*)(void))memchr;
    for (int round = 0; round < 600; round++) {
        n = round < 40 ? (uint64_t)round : next() % 1000;
        uint8_t *xs = room(n), *ys = room(n);
        uint32_t *ws = (uint32_t *)room(4 * n);
        CHECK(xs && ys && ws);
        uint8_t total = 0, c = (uint8_t)next();
        uint32_t last = 0, w;
        uint64_t at, count = n ? next() % (n + 1) : 0;
        for (uint64_t i = 0; i < n; i++) {
            xs[i] = (uint8_t)(next() % (round % 3 ? 256 : 3));
            ys[i] = xs[i];
            last += next() % 5 * (round % 7 ? 1 : 100000000u / 1000);
            ws[i] = last;
            total += xs[i];
        }
        CHECK(sum(xs, n) == total);

        for (at = 0; at < count && xs[at] != c; at++) {}
        struct memchr_result found = memchr(xs, n, count, c), same = wide(xs, n, count, 0xabcdef0123456700u | c);
        CHECK(found.way == (at < count) && (found.way == 0 || found.value == at));
        CHECK(same.way == found.way && (same.way == 0 || same.value == at));

        CHECK(memcmp(xs, n, ys, n, n) == 1);
        if (n) {
            ys[next() % n] ^= (uint8_t)(1 + next() % 255);
            for (at = 0; at < count && xs[at] == ys[at]; at++) {}
            CHECK(memcmp(xs, n, ys, n, count) == (at == count ? 1u : xs[at] < ys[at] ? 0u : 2u));
        }

        w = round % 4 ? next() % (last + 2) : round % 8 ? 0 : UINT32_MAX;
        for (at = 0; at < count && ws[at] < w; at++) {}
        CHECK(lower_bound(ws, n, w, count) == at);
        munmap(xs + n - 4096, 8192); munmap(ys + n - 4096, 8192); munmap((uint8_t *)ws + 4 * n - 4096, 8192);
    }
    return 0;
}
"#;

#[test]
fn a_c_program_links_and_calls_proved_code() {
    let at = Place::new("call");
    let buffers = format!("{ROOT}/lib/native/examples/buffers.hthr");
    let said = at.ok(&["build", &buffers, "--export", "sum", "--export", "memchr", "--export", "memcmp", "--export", "lower_bound",
        "--obj", "found.o", "--header", "found.h", "--proof", "found.hthr"]);
    assert!(said.contains("Compiling for x86-64 (x86-64-v1)") && said.contains("Proved: ") && said.contains("The header isn't proved"), "{said}");

    at.write("caller.c", CALLER);
    for (level, layout) in [("-O0", "-no-pie"), ("-O2", "-pie"), ("-O2", "-static")] {
        let place = if layout == "-pie" { "-fPIE" } else { "-fno-pie" };
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-fno-builtin", level, place, layout, "-Wl,--fatal-warnings", "caller.c", "found.o", "-o", "caller"]);
        // This `memcmp` takes the place of the C library's, also for the library itself (see the README
        // of the CLI). A static program calls it when it starts, to compare the paths in this variable.
        let out = Command::new("./caller").env_remove("LD_LIBRARY_PATH").current_dir(&at.0).output().unwrap();
        assert!(out.status.success(), "{level} {layout}: {}\n{}", out.status, String::from_utf8_lossy(&out.stdout));
    }
    // The file asks for no stack that can run, and has nothing else in it.
    let symbols = Command::new("nm").arg("found.o").current_dir(&at.0).output().unwrap();
    let symbols = String::from_utf8(symbols.stdout).unwrap();
    assert_eq!(symbols.lines().map(|l| l[17..].to_owned()).collect::<Vec<_>>(), ["T lower_bound", "T memchr", "T memcmp", "T sum"]);

    // Anyone can check the proof again. It holds for these bytes only.
    assert!(at.ok(&["check", "--deny-axioms", "found.hthr"]).contains("found.hthr: checked "));
    let proof = at.read("found.hthr");
    let (start, end) = (proof.find("fn file").unwrap(), proof.find("theorem written").unwrap());
    let bytes: Vec<_> = proof[start..end].match_indices("\\x").map(|(i, _)| start + i + 2).collect();
    let object: Vec<_> = bytes.iter().map(|&i| u8::from_str_radix(&proof[i..i + 2], 16).unwrap()).collect();
    assert_eq!(object, fs::read(at.0.join("found.o")).unwrap());
    // The first symbol's value: `sum` would start one byte later.
    let byte = bytes[384 + 24 + 8];
    assert_eq!(&proof[byte..byte + 2], "00");
    at.write("wrong.hthr", &format!("{}01{}", &proof[..byte], &proof[byte + 2..]));
    let (good, said) = at.heather(&["check", "wrong.hthr"]);
    assert!(!good && said.contains("theorem written: "), "{said}");
}

/// One function for each form that a header can have.
const SHAPES: &str = r#"import std::data::list::buffer;

inductive Found { nothing, small(value: u8), flagged(yes: Bool), large(value: u32) }

fn sort_of(x: u32, b: Bool) → Found {
    if x == 0 { Found::nothing } else {
        if x < 256 { Found::small(x.resize(8)) } else { if b { Found::flagged(x < 1000) } else { Found::large(x) } }
    }
}

fn halves(x: u16) → Pair<u8, u32> { (x.resize(8), x.resize(32) + 65536) }
fn same_bits(a, b: Bool, x, y: u16) → Bool { if a { b } else { x == y } }
fn six(a: u8, b: u16, c: u32, d: u64, e: u8, f: u64) → u64 { d - f + a.resize(64) + b.resize(64) + c.resize(64) + e.resize(64) }
fn count_down(x: &mut u64, y: u8) { x := x - y.resize(64); }
fn taken(x: &mut u64, y: u8) → u8 {
    x := x + 1;
    y
}
fn copied(from, to: List<u16>, n: u64, room: n.toNat() <= len(to), fits: n.toNat() <= len(from)) → List<u16> {
    let mut out = Buffer::mk(to, room);
    for i in n {
        out[i] := from[i];
    }
    out.items
}
fn odds → List<u16> { [1, 3, 5, 7, 65535] }
fn odd(i: u64, small: i.toNat() < 5) → u16 { odds()[i] }
fn the_odds(n: u64) → List<u16> { odds() }
fn odd_or(xs: List<u16>, some: 5 <= len(xs), b: Bool, i: u64, small: i.toNat() < 5) → u16 { if b { odds()[i] } else { xs[i] } }
"#;
const SHAPES_CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "shapes.h"
#include <stdio.h>
#define CHECK(x) do { if (!(x)) { printf("%s\n", #x); return 1; } } while (0)

int main(void) {
    struct sort_of_result r = sort_of(0, 1);
    CHECK(r.way == 0);
    r = sort_of(200, 1);
    CHECK(r.way == 1 && r.value.way1 == 200);
    r = sort_of(999, 1);
    CHECK(r.way == 2 && r.value.way2 == true);
    r = sort_of(1000, 1);
    CHECK(r.way == 2 && r.value.way2 == false);
    r = sort_of(4000000000u, 0);
    CHECK(r.way == 3 && r.value.way3 == 4000000000u);

    struct halves_result h = halves(0xabcd);
    CHECK(h.first == 0xcd && h.second == 0x1abcd);
    CHECK(same_bits(1, 0, 3, 3) == false && same_bits(1, 1, 3, 4) == true);
    CHECK(same_bits(0, 0, 3, 3) == true && same_bits(0, 1, 3, 4) == false);
    CHECK(six(1, 20, 300, 5000000000u, 4, 1000000000u) == 4000000325u);
    CHECK(count_down(3, 5) == UINT64_MAX - 1);
    struct taken_result t = taken(41, 7);
    CHECK(t.first == 7 && t.second == 42);

    const uint16_t from[4] = {1, 2, 65535, 4};
    uint16_t to[5] = {9, 9, 9, 9, 9};
    struct copied_result c = copied(from, 4, to, 5, 3);
    CHECK(c.items == to && c.length == 5);
    CHECK(to[0] == 1 && to[1] == 2 && to[2] == 65535 && to[3] == 9 && to[4] == 9);
    c = copied(NULL, 0, NULL, 0, 0);
    CHECK(c.items == NULL && c.length == 0);

    /* Tables of constants. */
    const uint16_t odds[5] = {1, 3, 5, 7, 65535};
    struct the_odds_result o = the_odds(0);
    CHECK(o.length == 5);
    for (uint64_t i = 0; i < 5; i++) {
        CHECK(odd(i) == odds[i] && o.items[i] == odds[i]);
        CHECK(odd_or(to, 5, true, i) == odds[i] && odd_or(to, 5, false, i) == to[i]);
    }
    return 0;
}
"#;

#[test]
fn the_header_fits_the_code() {
    let at = Place::new("shapes");
    at.write("shapes.hthr", &format!("{IMPORTS}{SHAPES}"));
    let exports = ["sort_of", "halves", "same_bits", "six", "count_down", "taken", "copied", "odd", "the_odds", "odd_or"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "shapes.hthr", "--obj", "shapes.o", "--header", "shapes.h"], &exports[..]].concat());
    let header = at.read("shapes.h");
    for part in ["1 is small, with a value; 2 is flagged", "The caller has to make sure of this, since C passes no proofs: room: n.toNat() <= len(to),",
        "Changes to, which must not overlap", "const uint16_t *from", "x is passed by value"] {
        assert!(header.contains(part), "{part}\n{header}");
    }
    at.write("caller.c", SHAPES_CALLER);
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "shapes.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
    // A header that C++ reads, too.
    at.write("caller.cc", "#include \"shapes.h\"\nint main() { return count_down(5, 5) != 0; }\n");
    at.run("c++", &["-Wall", "-Wextra", "-Werror", "caller.cc", "shapes.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// Two files have native code of the same name, and a file calls both.
const HELPER: &str = "
fn mix(a, b: u64) → u64 { (a * b) ⊕ (a + b) }
fn mix_native → Native(mix) { by read }
register native mix_native;
fn twice(a, b: u64) → u64 { let c = mix(a, b); mix(c, c - a) }
fn twice_native → Native(twice) { by read }
register native twice_native;
";
const OTHER: &str = "
fn stir(a, b: u64) → u64 { a - b }
fn mix_native → Native(stir) { by read }
register native mix_native;
";
const CALLS: &str = "import helper;
import other;
fn both(n: u64) → u64 { mix(stir(n, 3), 3) }
fn four(a, b: u64) → u64 { twice(mix(a, b), twice(b, a)) }
fn fibonacci(n: u64) → u64 decreases n.toNat() { if n < 2 { n } else { fibonacci(n - 1) + fibonacci(n - 2) } }
fn fibonacci_native → Native(fibonacci) { by read }
register native fibonacci_native;
fn far(n, m: u64) → u64 { mix(fibonacci(n), fibonacci(m)) }
";
const CALLS_CALLER: &str = r#"
#include "calls.h"
static uint64_t mix(uint64_t a, uint64_t b) { return (a * b) ^ (a + b); }
static uint64_t twice(uint64_t a, uint64_t b) { uint64_t c = mix(a, b); return mix(c, c - a); }
static uint64_t fib(uint64_t n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int main(void) {
    uint64_t x = 88172645463325252u;
    for (int i = 0; i < 20000; i++) {
        uint64_t a = x;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        if (four(a, x) != twice(mix(a, x), twice(x, a)) || both(x) != mix(x - 3, 3)) return 1;
    }
    for (uint64_t n = 0; n < 16; n++) for (uint64_t m = 0; m < 16; m++) if (far(n, m) != mix(fib(n), fib(m))) return 2;
    return fibonacci(24) != fib(24);
}
"#;

#[test]
fn functions_that_call_others_have_them_in_their_code() {
    let at = Place::new("calls");
    at.write("helper.hthr", &format!("{IMPORTS}{HELPER}"));
    at.write("other.hthr", &format!("{IMPORTS}{OTHER}"));
    at.write("calls.hthr", &format!("{IMPORTS}{CALLS}"));
    at.write("caller.c", CALLS_CALLER);
    let library = format!("{ROOT}/lib");
    let built = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["build", "calls.hthr", "--export", "both", "--export", "four", "--export", "fibonacci", "--export", "far", "--obj", "calls.o", "--header", "calls.h", "--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
        .env("HEATHER_LIB_DIR", library).current_dir(&at.0).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let header = at.read("calls.h");
    assert!(header.contains("Uses 48 bytes of stack") && header.contains("the stack that it uses depends on the arguments"), "{header}");
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "calls.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// More words of arguments than C has registers for. The others are on the
/// stack, from C, between our own functions, and in a loop.
const MANY: &str = r#"
fn eight(a: u8, b: u16, c: u32, d: u64, e: u8, f: u64, g: u16, h: Bool) → u64 { if h { d - f + a.resize(64) + b.resize(64) + c.resize(64) + e.resize(64) + g.resize(64) } else { g.resize(64) } }
fn eight_native → Native(eight) { by read }
register native eight_native;

// Its own arguments on the stack go to those of the function that it calls, in another order.
fn turned(a, b, c, d, e, f, g, h, i: u64) → u64 { let x := eight(i.resize(8), h.resize(16), g.resize(32), f, e.resize(8), d, c.resize(16), b < a); x + eight(1, 2, 3, i, 5, h, 7, true) * i + g }
fn turned_native → Native(turned) { by read }
register native turned_native;

// Four buffers, so the last length and more are on the stack.
fn four(a, b, c, d: List<u8>, i: u64, ha: i.toNat() < len(a), hb: i.toNat() < len(b), hc: i.toNat() < len(c), hd: i.toNat() < len(d)) → u8 { a[i] + b[i] * 2 + c[i] * 4 + d[i] * 8 }

fn sum_turned(n, a, b, c, d, e, f, g: u64) → u64 {
    let mut s: u64 = 0;
    for i in n {
        s := s + turned(i, a, b, c, d, e, f, g, s);
    }
    s + g
}
"#;
const MANY_CALLER: &str = r#"
#include "many.h"
static uint64_t plain_eight(uint8_t a, uint16_t b, uint32_t c, uint64_t d, uint8_t e, uint64_t f, uint16_t g, bool h) { return h ? d - f + a + b + c + e + g : g; }
static uint64_t plain_turned(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint64_t g, uint64_t h, uint64_t i) { return plain_eight(i, h, g, f, e, d, c, b < a) + plain_eight(1, 2, 3, i, 5, h, 7, 1) * i + g; }
static uint64_t x = 88172645463325252u;
static uint64_t next(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
int main(void) {
    for (int k = 0; k < 20000; k++) {
        uint64_t a[9]; for (int j = 0; j < 9; j++) a[j] = next();
        if (eight(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7] & 1) != plain_eight(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7] & 1)) return 1;
        if (turned(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]) != plain_turned(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8])) return 2;
        uint8_t p[3] = {a[0], a[1], a[2]}, q[4] = {a[3], a[4], a[5], 1}, s[5] = {a[6], a[7], a[8], 2, 3}, t[6] = {a[1], 7, a[2]};
        for (uint64_t i = 0; i < 3; i++) if (four(p, 3, q, 4, s, 5, t, 6, i) != (uint8_t)(p[i] + q[i] * 2 + s[i] * 4 + t[i] * 8)) return 3;
        uint64_t n = k % 7, want = 0;
        for (uint64_t i = 0; i < n; i++) want += plain_turned(i, a[0], a[1], a[2], a[3], a[4], a[5], a[6], want);
        if (sum_turned(n, a[0], a[1], a[2], a[3], a[4], a[5], a[6]) != want + a[6]) return 4;
    }
    return 0;
}
"#;

#[test]
fn arguments_on_the_stack_are_where_c_has_them() {
    let at = Place::new("many");
    at.write("many.hthr", &format!("{IMPORTS}import std::data::list::buffer;\n{MANY}"));
    at.write("caller.c", MANY_CALLER);
    let exports = ["eight", "turned", "four", "sum_turned"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "many.hthr", "--obj", "many.o", "--header", "many.h"], &exports[..]].concat());
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "many.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
}

/// Functions that have no object file, and what the message says. The first
/// ones reach the compiler, and the others stop at the reader.
const REFUSED: &[(&str, &str)] = &[
    ("fn small → List<u16> { [5, 6, 65535] }\nfn f(x: u16, i: u64, h: i.toNat() < 3) → u16 {\n    let mut ys = small();\n    ys[1] := x;\n    ys[i]\n}", "it writes to a table of constants"),
    ("fn small → List<u16> { [5, 6, 65535] }\nfn at(x: u16, i: u64, h: i.toNat() < 3) → u16 {\n    let mut ys = small();\n    ys[1] := x;\n    ys[i]\n}\nfn at_native → Native(at) { by read }\nregister native at_native;\nfn f(x: u64, h: x.toNat() < 3) → u16 { at(7, x, h) + 1 }", "it calls a function without machine code: it writes to a table of constants"),
    ("fn f(xs, ys: List<u8>, n: u64) → List<u8> { if n == 0 { ys } else { xs } }", "one of two buffers, depending on a test"),
    ("fn f(x: u64) → Option<Pair<u64, u64>> { Some(Pair::mk(x, x)) }", "and C can receive two words in all"),
    ("fn f(x: BitVec(24)) → BitVec(24) { x }", "no register or buffer holds it"),
    ("fn f(x, y: u64) → u64 { LONG }", "it is too long"),
];
const IMPORTS: &str = "import std::word;\nimport native::native;\nimport native::forms;\n";

#[test]
fn a_function_without_code_is_refused_with_the_reason() {
    let at = Place::new("refused");
    let long = (0..60).map(|i| format!("(x * {i} + y)")).collect::<Vec<_>>().join(" ⊕ ");
    std::thread::scope(|scope| for (i, (source, why)) in REFUSED.iter().enumerate() {
        let (at, long) = (&at, &long);
        scope.spawn(move || {
            let (file, object) = (format!("f{i}.hthr"), format!("f{i}.o"));
            at.write(&file, &format!("{IMPORTS}{}\n", source.replace("LONG", long)));
            let (good, said) = at.heather(&["build", &file, "--export", "f", "--obj", &object]);
            assert!(!good && said.starts_with(&format!("{file}: cannot compile f: ")) && said.contains(why), "{source}\n{said}");
            assert!(!at.0.join(object).exists());
        });
    });
}

/// The types of a function say which way it goes, and the output says which way
/// it went.
#[test]
fn c_is_used_only_for_nat_or_on_request() {
    let at = Place::new("ways");
    at.write("f.hthr", &format!("{IMPORTS}fn more(n: Nat) → Nat {{ Succ(n) }}\nfn inc(x: u8) → u8 {{ x + 1 }}\nfn double(x: u8) → u8 {{ x + x }}\nspec fn view(x: u8) → Nat {{ x.toNat() }}\nspec fn next(x: u8) → u8 {{ x + 1 }}\n"));
    let said = at.ok(&["build", "f.hthr", "--export", "more", "--obj", "more.o"]);
    assert!(said.contains("Nothing is proved about this object file: more works with Nat"), "{said}");
    for (args, why) in [
        (&["--export", "more", "--export", "inc"][..], "Build them into two files"),
        (&["--export", "more", "--proof", "p.hthr"], "more works with Nat, and goes through C, where nothing is proved"),
        (&["--export", "inc", "--emit-c", "f.c", "--proof", "p.hthr"], "--emit-c asks for C, and nothing proves"),
        (&["--export", "inc", "--opt", "2"], "takes and gives only Nat, Bool and List<Nat>"),
        (&["--export", "view"], "cannot compile view: it is a `spec fn`, which is only for proofs"),
        (&["--export", "next"], "cannot compile next: it is a `spec fn`, which is only for proofs"),
        (&["--export", "double"], "C has another meaning for this name"),
    ] {
        let (good, said) = at.heather(&[&["build", "f.hthr", "--obj", "f.o"], args].concat());
        assert!(!good && said.contains(why), "{args:?}\n{said}");
        assert!(!at.0.join("f.o").exists());
    }
}
