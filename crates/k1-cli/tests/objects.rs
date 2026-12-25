//! Object files with code from the compiler in Heather, linked into C programs.
//! What the code does is proved. These check what the proof assumes: that a
//! linker, a loader and a C compiler do what `lib/native/object` and the
//! convention say, and that the header fits. Programs that need no linker are here too.
use std::{fs, os::{fd::OwnedFd, unix::{net::UnixDatagram, process::CommandExt}}, path::PathBuf, process::{Command, Stdio}};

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
    /// What it prints as its answer. The first build of all says something on the other stream.
    fn answer(&self, args: &[&str]) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
            .current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{args:?}\n{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    }
    /// The same for files that import one another.
    fn beside(&self, args: &[&str]) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
            .env("HEATHER_LIB_DIR", format!("{ROOT}/lib")).current_dir(&self.0).output().unwrap();
        let said = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
        assert!(out.status.success(), "{args:?}\n{said}");
        said
    }
    fn write(&self, name: &str, text: &str) { fs::write(self.0.join(name), text).unwrap() }
    fn read(&self, name: &str) -> String { fs::read_to_string(self.0.join(name)).unwrap() }
    fn run(&self, program: &str, args: &[&str]) {
        let out = Command::new(program).args(args).current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}\n{}{}", out.status, String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.stderr.is_empty(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
    /// The names in an object file, sorted. `T` are those that other files can use.
    fn symbols(&self, file: &str) -> Vec<String> {
        let out = Command::new("nm").arg(file).current_dir(&self.0).output().unwrap();
        let mut names: Vec<_> = String::from_utf8(out.stdout).unwrap().lines().map(|l| l[17..].to_owned()).collect();
        names.sort();
        names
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
/* Nobody may call a C function while the direction flag is set. Ours are right all the same. */
static uint8_t careless(const uint8_t *xs, uint64_t n) {
    uint64_t total;
    __asm__ volatile("leaq -128(%%rsp), %%rsp\n\tstd\n\tcall *%[f]\n\tcld\n\tleaq 128(%%rsp), %%rsp"
        : "=a"(total), "+D"(xs), "+S"(n) : [f] "r"(sum)
        : "rcx", "rdx", "r8", "r9", "r10", "r11", "memory", "cc",
          "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
    return (uint8_t)total;
}

int main(void) {
    uint64_t n = 0;
    CHECK(sum(NULL, 0) == 0);
    CHECK(memchr(NULL, 0, 0, 7).way == memchr_None);
    CHECK(memcmp(NULL, 0, NULL, 0, 0) == memcmp_same);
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
        CHECK(careless(xs, n) == total);

        for (at = 0; at < count && xs[at] != c; at++) {}
        struct memchr_result found = memchr(xs, n, count, c), same = wide(xs, n, count, 0xabcdef0123456700u | c);
        CHECK(found.way == (at < count ? memchr_Some : memchr_None) && (found.way == memchr_None || found.value == at));
        CHECK(same.way == found.way && (same.way == memchr_None || same.value == at));

        CHECK(memcmp(xs, n, ys, n, n) == memcmp_same);
        if (n) {
            ys[next() % n] ^= (uint8_t)(1 + next() % 255);
            for (at = 0; at < count && xs[at] == ys[at]; at++) {}
            CHECK(memcmp(xs, n, ys, n, count) == (uint64_t)(at == count ? memcmp_same : xs[at] < ys[at] ? memcmp_less : memcmp_more));
        }

        w = round % 4 ? next() % (last + 2) : round % 8 ? 0 : UINT32_MAX;
        for (at = 0; at < count && ws[at] < w; at++) {}
        CHECK(lower_bound(ws, n, w, count) == at);
        munmap(xs + n - 4096, 8192); munmap(ys + n - 4096, 8192); munmap((uint8_t *)ws + 4 * n - 4096, 8192);
    }
    return 0;
}
"#;

/// `Pages::new`, `take` and `give` are larger than the other functions here. All three have many
/// sums with constants in the places of the table.
#[test]
fn the_heap_runs_in_c() {
    let place = Place::new("heap");
    let from = format!("{ROOT}/examples/compiler-sketch/heap_for_c");
    place.ok(&["build", &format!("{from}.hthr"), "--export", "empty_heap", "--export", "take", "--export", "give", "--obj", "heap.o", "--header", "heap.h"]);
    place.run("cc", &["-O2", "-I.", "-o", "heap", &format!("{from}.c"), "heap.o"]);
    place.run("./heap", &["check"]);
}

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
    let names = at.symbols("found.o");
    let (shared, inside): (Vec<_>, Vec<_>) = names.iter().partition(|name| name.starts_with('T'));
    assert_eq!(shared, ["T lower_bound", "T memchr", "T memcmp", "T sum"]);
    let known: Vec<_> = ["lower_bound", "memchr", "memcmp"].iter().flat_map(|f| ["", "::preconditions"].map(|part| format!("t native::examples::buffers::{f}{part}"))).collect();
    assert_eq!(inside, known.iter().collect::<Vec<_>>());

    // Anyone can check the proof again. It holds for these bytes only.
    assert!(at.ok(&["check", "--deny-axioms", "found.hthr"]).contains("found.hthr: checked "));
    let proof = at.read("found.hthr");
    let (start, end) = (proof.find("fn file").unwrap(), proof.find("theorem file_right").unwrap());
    let bytes: Vec<_> = proof[start..end].match_indices("\\x").map(|(i, _)| start + i + 2).collect();
    let object: Vec<_> = bytes.iter().map(|&i| u8::from_str_radix(&proof[i..i + 2], 16).unwrap()).collect();
    assert_eq!(object, fs::read(at.0.join("found.o")).unwrap());
    // `sum` is the first symbol for others, after `object[172]` rows, and would start one byte later.
    let byte = bytes[384 + 24 * usize::from(object[172]) + 8];
    let later = u8::from_str_radix(&proof[byte..byte + 2], 16).unwrap() + 1;
    at.write("wrong.hthr", &format!("{}{later:02x}{}", &proof[..byte], &proof[byte + 2..]));
    let (good, said) = at.heather(&["check", "wrong.hthr"]);
    assert!(!good && said.contains("theorem file_right: "), "{said}");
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
fn copied(from, to: List<u16>, n: u64, room: n.toNat() <= to.len(), fits: n.toNat() <= from.len()) → List<u16> {
    let mut out = Buffer::mk(to, room);
    for i in n {
        out[i] := from[i];
    }
    out.items
}
fn odds → List<u16> { [1, 3, 5, 7, 65535] }
fn odd(i: u64, small: i.toNat() < 5) → u16 { odds[i] }
fn the_odds(n: u64) → List<u16> { odds }
fn odd_or(xs: List<u16>, some: 5 <= xs.len(), b: Bool, i: u64, small: i.toNat() < 5) → u16 { if b { odds[i] } else { xs[i] } }
fn both_halves(x, y: u64) → Pair<u64, u64> { (x * y, Native::high_half(x, y)) }
// Each constant takes another way: a word as its factor, one of 65 bits, and a shift first.
fn tenth(x: u64) → u64 { x / 10 }
fn seventh(x: u64) → u64 { x / 7 }
fn fourteenth(x: u64) → u64 { x / 14 }
fn after_seconds(x: u64) → u64 { x % 1000000000 }
fn by_the_largest(x: u64) → u64 { x / 18446744073709551615 }
"#;
const SHAPES_CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "shapes.h"
#include <stdio.h>
#define CHECK(x) do { if (!(x)) { printf("%s\n", #x); return 1; } } while (0)

static bool divided(uint64_t x) {
    return tenth(x) == x / 10 && seventh(x) == x / 7 && fourteenth(x) == x / 14 && after_seconds(x) == x % 1000000000 && by_the_largest(x) == x / UINT64_MAX;
}

int main(void) {
    struct sort_of_result r = sort_of(0, 1);
    CHECK(r.way == sort_of_nothing);
    r = sort_of(200, 1);
    CHECK(r.way == sort_of_small && r.value.small == 200);
    r = sort_of(999, 1);
    CHECK(r.way == sort_of_flagged && r.value.flagged == true);
    r = sort_of(1000, 1);
    CHECK(r.way == sort_of_flagged && r.value.flagged == false);
    r = sort_of(4000000000u, 0);
    CHECK(r.way == sort_of_large && r.value.large == 4000000000u);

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

    uint64_t x = 88172645463325252u, y = 1;
    for (int i = 0; i < 20000; i++) {
        struct both_halves_result p = both_halves(x, y);
        __extension__ unsigned __int128 all = (unsigned __int128)x * y;
        CHECK(p.first == (uint64_t)all && p.second == (uint64_t)(all >> 64));
        /* Words of all lengths, and the neighbours of multiples: there a factor that is too small shows. */
        uint64_t z = x >> (i % 64);
        CHECK(divided(z) && divided(z / 10 * 10 - 1) && divided(z / 7 * 7) && divided(z / 7 * 7 - 1) && divided(z / 14 * 14 - 1));
        CHECK(divided(z / 1000000000 * 1000000000 - 1) && divided(~z));
        y = x;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    }
    return 0;
}
"#;

const FACTS: &str = "fn low(x, y: u64) → u64 { (x + y) & 255 }
fn sum_of(x, y: u64) → u64 { x + y }
fn mixed(n, k, x: u64) → u64 {
    let both = x + k;
    let mut s: u64 = 0;
    for i in n {
        s := (i * k) & 65535 ⊕ s;
    }
    s ⊕ (both & 255)
}
fn either(n, k: u64) → u64 {
    let mut s: u64 = 0;
    for i in n {
        s := s ⊕ ((i * k) & 65535);
    }
    for j in n {
        s := s + ((j * k) & 65535);
    }
    s
}
fn half(n: u64) → u64 {
    let mut lo: u64 = 0;
    let mut hi: u64 = n;
    while lo < hi {
        let m = (hi - lo) / 2;
        if m < 7 { lo := lo + m + 1; } else { hi := m; }
    }
    lo
}
";

/// What it says for each function is in `lib/native/examples/reported.hthr`, and `missing.hthr` beside it.
#[test]
fn the_report_has_three_forms() {
    let at = Place::new("facts");
    at.write("facts.hthr", &format!("{IMPORTS}{FACTS}"));
    let line = |part: &str| format!("facts.hthr:{}:", format!("{IMPORTS}{FACTS}").lines().position(|l| l.contains(part)).unwrap() + 1);
    let build = ["build", "facts.hthr", "--export", "low", "--export", "sum_of", "--export", "mixed", "--export", "either", "--export", "half", "--obj", "facts.o"];
    let all = |name: &str| at.answer(&[&build[..], &[&format!("--report={name}")]].concat()).split_once(&format!("\n\n{name}\n")).unwrap().1.to_owned();
    // With the place of the expression and the name of the rule, which is a theorem.
    let low = |value: &str, limit: u64| format!("`({value}) & {limit}` is `{value}` by the rule `Native::Optimize::Standard::and_low`, if this is known: `({value}) <= {limit}`");
    let said = all("low");
    assert!(said.ends_with(&format!("  did\n    nothing\n\n  is left\n    no load, store, division or test\n\n  would help\n    {}27: {}\n", line("fn low"), low("x + y", 255))), "{said}");
    assert!(all("sum_of").ends_with("  would help\n    no fact that a rule asks for is missing\n"));
    // With the names of the source, also for what changes in the loop.
    let half = all("half");
    assert!(half.contains(&format!("  did\n    {}17: `(hi - lo) / 2` is `(hi - lo) >> 1` by the rule `Native::Optimize::Standard::div_power`. That saves about 24 cycles in each round\n", line("(hi - lo) / 2"))), "{half}");
    assert!(half.contains(&format!("  is left in a round\n    {}11: `lo < hi` is tested\n", line("while lo < hi"))), "{half}");
    // The deepest loop first. An expression is written as in the source, and a name stands for its value.
    let mixed = all("mixed");
    let help: Vec<_> = mixed.split("would help\n").nth(1).unwrap().lines().take(2).collect();
    assert!(help[0].contains(&format!("{}14: ", line("(i * k)"))) && help[0].ends_with("(i * k) <= 65535`"), "{mixed}");
    assert_eq!(help[1], format!("    {}10: {}", line("(both & 255)"), low("x + k", 255).replacen("(x + k) & 255", "both & 255", 1)));
    // Two loops have such an expression, so it names neither.
    let either = all("either");
    assert!(either.split("would help\n").nth(1).unwrap().starts_with("    `("), "{either}");

    // One line for each function, and the largest gains.
    let short = at.answer(&[&build[..], &["--report"]].concat());
    let row = short.lines().find(|l| l.starts_with("half ")).unwrap();
    assert!(row.contains(&format!("`(hi - lo) / 2` is `(hi - lo) >> 1` (line {})", line("(hi - lo) / 2").split(':').nth(1).unwrap())) && row.ends_with("2 tests"), "{short}");
    assert!(short.contains("\nwould help most\n  ") && short.contains("\n    saves about 2 cycles in each round\n"), "{short}");

    // By what costs the compiler chooses.
    assert!(short.ends_with("costs of each thing: golden_cove, the usual profile. No choice rests on them yet\n"), "{short}");

    // Nothing but JSON, with the same lines.
    let json: serde_json::Value = serde_json::from_str(&at.answer(&[&build[..], &["--report", "--json"]].concat())).unwrap();
    let of = |name: &str| json.as_array().unwrap().iter().find(|f| f["function"].as_str().unwrap().ends_with(name)).unwrap();
    assert_eq!(json.as_array().unwrap().len(), 5);
    // Each has the steps that its proof takes, and none of these comes near the limit, so the short form is silent.
    assert!(json.as_array().unwrap().iter().all(|f| (1..75_000_000).contains(&f["steps"].as_u64().unwrap())) && !short.contains("million steps"), "{json}");
    let step = &of("half")["lines"][0];
    assert_eq!((step["kind"].as_str(), step["what"].as_str(), step["saves"].as_u64(), step["place"]["column"].as_u64()), (Some("step"), Some("(hi - lo) / 2"), Some(24), Some(17)));

    for (args, why) in [(&["--report=none"][..], "there is no such function here. The report is about low, sum_of, mixed, either, half"), (&["--json"], "it needs --report"), (&["--report=half", "--json"], "takes no name with it")] {
        let (good, said) = at.heather(&[&build[..], args].concat());
        assert!(!good && said.contains(why), "{args:?}\n{said}");
    }
    assert!(!at.ok(&build).contains("by the rule"));
}

/// With `native::vectors`, a loop that a round of lanes can't do stays as it is, and the report says why.
#[test]
fn the_report_says_why_a_loop_stays_plain() {
    let at = Place::new("one-by-one");
    at.write("sums.hthr", "import std::word;
import std::data::lanes;
import native::vectors;
fn total(xs: List<u32>) → u32 { let mut sum = 0; for x in xs { sum := sum + x; } sum }
fn thirds(xs: List<u32>) → u32 { let mut sum = 0; for x in xs { sum := sum + x / 3; } sum }
fn hash(xs: List<u32>) → u32 { let mut h = 0; for x in xs { h := (h ⊕ x) * 16777619; } h }
");
    let build = ["build", "sums.hthr", "--export", "total", "--export", "thirds", "--export", "hash", "--obj", "sums.o"];
    let why = |name: &str| at.answer(&[&build[..], &[&format!("--report={name}")]].concat()).split_once("  stays one by one\n").map(|said| said.1.to_owned());
    assert_eq!(why("total"), None);
    // Lanes that somebody wrote would be divided one by one. That is no gain for a loop that is plain in the source.
    let thirds = why("thirds").unwrap();
    assert!(thirds.starts_with("    `Native::count_in_lanes` could read `Loop::count(") && thirds.contains("`read` can't make code for `BitVec::udiv<32>`: no instruction does this with all lanes at once"), "{thirds}");
    let hash = why("hash").unwrap();
    assert!(hash.contains("but there is no instance of `Lanes::Round<u32>(8, arg1.len(), |n, x, h| (x ⊕ arg1[n]) * 16777619)`"), "{hash}");
    let json: serde_json::Value = serde_json::from_str(&at.answer(&[&build[..], &["--report", "--json"]].concat())).unwrap();
    let counts: Vec<_> = json.as_array().unwrap().iter().map(|f| f["one_by_one"].as_array().unwrap().len()).collect();
    assert_eq!(counts, [0, 1, 1]);
}

#[test]
fn the_header_fits_the_code() {
    let at = Place::new("shapes");
    at.write("shapes.hthr", &format!("{IMPORTS}{SHAPES}"));
    let exports = ["sort_of", "halves", "same_bits", "six", "count_down", "taken", "copied", "odd", "the_odds", "odd_or", "both_halves", "tenth", "seventh", "fourteenth", "after_seconds", "by_the_largest"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "shapes.hthr", "--obj", "shapes.o", "--header", "shapes.h"], &exports[..]].concat());
    let header = at.read("shapes.h");
    for part in ["enum { sort_of_nothing, sort_of_small, sort_of_flagged, sort_of_large };", " * Tested at the start. If one of these doesn't hold, the program stops there:\n *   - room: n.toNat() <= to.len()\n",
        " *   - to has no byte in common with from\n * Assumed", "  - to points to to_length items that can be read and written, or to_length is 0\n", "const uint16_t *from", "x is passed by value"] {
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

/// Preconditions that are tested: with all six registers in use, in a function that calls
/// itself, with a call of another function, and one after another. Buffers that change are
/// tested, too. The last two functions have something that isn't tested.
const TESTED: &str = "import std::data::list::buffer;
fn even(n: u64) → Bool { n % 2 == 0 }
fn even::native → Native(even) { by read }
register native even::native;
fn joined(xs: List<u8>, ys: List<u32>, i, j: u64, a: i.toNat() < xs.len(), b: j.toNat() < ys.len()) → u64 { xs[i].resize(64) * 1000 + ys[j].resize(64) }
fn halved(n: u64, h: even(n) == true) → u64 { if even(n / 2) { n / 2 } else { n / 2 + 1 } }
fn fibonacci(n, one: u64, h: one == 1) → u64 decreases n.toNat() { if n < 2 { n } else { fibonacci(n - 1, one, h) + fibonacci(n - 2, one, h) } }
fn filled(xs: List<u8>, n: u64, c: u8, room: n.toNat() <= xs.len()) → List<u8> {
    let mut out = Buffer::mk(xs, room);
    for i in n { out[i] := c; }
    out.items
}
fn widened(to: List<u32>, xs: List<u8>, ys: List<u16>, a: 3 <= to.len(), b: 3 <= xs.len(), c: 3 <= ys.len()) → List<u32> {
    let mut out = Buffer::mk(to, a);
    out[0] := xs[0].resize(32) + ys[0].resize(32);
    out[2] := xs[2].resize(32) + ys[2].resize(32);
    out.items
}
fn copied(to, from: List<u32>, n: u64, room: n.toNat() <= to.len(), fits: n.toNat() <= from.len()) → List<u32> {
    let mut out = Buffer::mk(to, room);
    for i in n { out[i] := from[i]; }
    out.items
}
fn doubled(to, from: List<u32>, n: u64, room: n.toNat() <= to.len(), fits: n.toNat() <= from.len()) → List<u32> {
    let mut out = Buffer::mk(to, room);
    for i in n { out[i] := from[i] + from[i]; }
    out.items
}
struct Digit { value: u64, small: value < 10 }
fn digit(d: Digit, low: d.value < 5) → u64 { d.value }
fn listed(xs: List<u8>, h: xs == [1, 2]) → u64 { 7 }
struct Rows<m: Nat, n: Nat, K> { items: List<K>, full: items.len() == m * n }
fn entry(R: Rows<2, 3, u32>, i: u64, inside: i.toNat() < R.items.len()) → u32 { R.items[i] }
struct Known { value: u64, small: value < 10, xs: List<u8>, all: xs == [1, 2] }
fn known(k: Known) → u64 { k.value }
";
const TESTED_CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "tested.h"
#include <signal.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("%s\n", #x); return 1; } } while (0)
/* The call ends the program, with an illegal instruction. */
#define STOPS(x) do { int how; pid_t p = fork(); if (!p) { (void)(x); _exit(0); } \
    CHECK(waitpid(p, &how, 0) == p); if (!(WIFSIGNALED(how) && WTERMSIG(how) == SIGILL)) { printf("%s goes on\n", #x); return 1; } } while (0)

int main(void) {
    const uint8_t xs[3] = {1, 2, 3};
    const uint32_t ys[2] = {40, 50};
    CHECK(joined(xs, 3, ys, 2, 2, 1) == 3050);
    STOPS(joined(xs, 3, ys, 2, 3, 1));
    STOPS(joined(xs, 3, ys, 2, 2, 2));
    STOPS(joined(NULL, 0, NULL, 0, 0, 0));
    CHECK(halved(8) == 4 && halved(10) == 6);
    STOPS(halved(9));
    /* A struct with a proof inside is made of words that any caller can pass. */
    CHECK(digit(4) == 4);
    STOPS(digit(5));
    STOPS(digit(12));
    const uint32_t rows[6] = {1, 2, 3, 4, 5, 6};
    CHECK(entry(rows, 6, 5) == 6);
    STOPS(entry(rows, 6, 6));
    STOPS(entry(rows, 5, 1));
    CHECK(fibonacci(20, 1) == 6765);
    STOPS(fibonacci(20, 2));
    /* Nothing is written before the test. */
    uint8_t *shared = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    CHECK(shared != MAP_FAILED);
    STOPS(filled(shared, 4, 5, 9));
    CHECK(shared[0] == 0 && shared[4] == 0);
    filled(shared, 4, 4, 9);
    CHECK(shared[0] == 9 && shared[3] == 9 && shared[4] == 0);

    /* A buffer that changes may touch another one, and have no byte in common with it. */
    uint32_t *a = (uint32_t *)(void *)shared + 16;
    for (uint32_t i = 0; i < 16; i++) a[i] = i;
    copied(a, 8, a + 8, 8, 8);
    CHECK(a[0] == 8 && a[7] == 15 && a[8] == 8);
    copied(a + 8, 8, a, 8, 7);
    STOPS(copied(a, 8, a, 8, 8));
    STOPS(copied(a, 8, a + 7, 8, 8));
    STOPS(copied(a + 7, 8, a, 8, 8));
    STOPS(copied(a, 8, (const uint32_t *)(const void *)((const char *)(a + 8) - 1), 7, 7));
    STOPS(copied(a, 16, a + 4, 1, 0));
    CHECK(a[0] == 8 && a[7] == 15 && a[8] == 8 && a[15] == 15);
    /* The same test is there for a function with the same buffers. */
    STOPS(doubled(a, 8, a + 7, 8, 8));
    doubled(a, 1, a + 8, 1, 1);
    CHECK(a[0] == 16);
    a[0] = 8;
    /* No bytes, so none in common, wherever the pointer goes. */
    copied(a, 16, a + 4, 0, 0);
    copied(a, 16, NULL, 0, 0);
    copied(NULL, 0, NULL, 0, 0);
    /* The two that are only read may be the same. */
    const uint8_t *bytes = (const uint8_t *)(a + 3);
    a[3] = 0x04030201;
    a[4] = 0x08070605;
    widened(a, 3, bytes, 3, (const uint16_t *)(const void *)bytes, 3);
    CHECK(a[0] == 0x202 && a[1] == 9 && a[2] == 0x608);
    STOPS(widened(a, 4, bytes, 3, (const uint16_t *)ys, 3));
    STOPS(widened(a, 3, xs, 3, (const uint16_t *)(const void *)(a + 2), 3));
    return 0;
}
"#;

#[test]
fn preconditions_are_tested_before_anything_else() {
    let at = Place::new("tested");
    at.write("tested.hthr", &format!("{IMPORTS}{TESTED}"));
    let exports = ["joined", "halved", "fibonacci", "filled", "widened", "copied", "doubled", "digit", "listed", "entry", "known"].map(|name| ["--export", name]).concat();
    let said = at.ok(&[&["build", "tested.hthr", "--obj", "tested.o", "--header", "tested.h"], &exports[..]].concat());
    for part in ["\n  joined: a: i.toNat() < xs.len(); b: j.toNat() < ys.len()\n", "\n  digit: what is passed for d is of type Digit; low: d.value < 5\n", "xs_length is 0; h: xs == [1, 2] (not tested: `read` can't make code for `xs`",
        "c: 3 <= ys.len(); to has no byte in common with xs or ys\n",
        "\n  entry: what is passed for R is of type Rows<2, 3, u32>; inside: i.toNat() < R.items.len()\n",
        // One proof of two isn't enough, and the output names the other.
        "; what is passed for k is of type Known (not tested: the field `all`: `read` can't make code for `k.2`"] {
        assert!(said.contains(part), "{part}\n{said}");
    }
    at.write("caller.c", TESTED_CALLER);
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "tested.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
    // An order on `Bool` is a second way to decide `b == true`, and the test must not get
    // lost by that (issues/import-takes-the-test-of-a-precondition.md).
    at.write("ordered.hthr", &format!("{IMPORTS}import std::finite::orders;\nfn yes(b: Bool, h: b == true) → u64 {{ 7 }}\n"));
    let said = at.ok(&["build", "ordered.hthr", "--obj", "ordered.o", "--header", "ordered.h", "--export", "yes"]);
    assert!(said.contains("doesn't hold:\n  yes: h: b == true\n"), "{said}");
}

/// Other ways to decide what the library decides. The first two have no code, since no
/// register holds the number. The last one has.
const DECIDED: &str = "import std::word;
import std::finite::compare;
fn rank(b: Bool) → Nat { if b { 1 } else { 0 } }
theorem high(b: Bool): 1 <= rank(b) ↔ b = true {
    match b { true => ⟨λ _ => Refl(), λ _ => le_refl(1)⟩, false => ⟨λ h => { by omega }, λ h => impossible_ft(h)⟩ }
}
fn slowly<P>(d: Decide<P>) → Decide<P> {
    Decide::along(⟨λ h => Condition::yes(d, (high(d.bit)).mp(h)), λ h => (high(d.bit)).mpr(decide_bit_of(d, h))⟩, Nat::le_decide(m = 1, n = rank(d.bit)))
}
inst fn slow_equal({ a, b: Bool }) → Decide<a = b> { slowly(Decide::eq_dec) }
inst fn slow_less({ n: Nat }, { a, b: BitVec(n) }) → Decide<a < b> { slowly(Nat::le_decide) }
inst fn twice_equal({ a, b: u64 }) → Decide<a = b> { Decide::along(⟨λ h => h.left, λ h => ⟨h, h⟩⟩, Decide::and_dec) }
";

#[test]
fn an_import_never_decides_what_is_tested() {
    let source = "fn halved(n: u64, h: even(n) == true) → u64 { n / 2 }
fn between(a, b, c: u64, h: a < b ∧ b < c) → u64 { b - a }
fn same(a, b: u64, h: a = b) → u64 { a }
fn odd(n: u64, h: ¬even(n) = true) → u64 { n / 2 }
fn below(n: u64, h: 1 <= rank(n < 5)) → u64 { n }
";
    let exports = ["halved", "between", "same", "odd"].map(|name| ["--export", name]).concat();
    let [plain, more] = [("plain", ""), ("more", "import decided;\n")].map(|(name, import)| {
        let at = Place::new(name);
        at.write("decided.hthr", DECIDED);
        // What a body tests is up to the instances of its own file.
        at.write("even.hthr", "import std::word;\nfn even(n: u64) → Bool { n % 2 == 0 }\n");
        let own = if import.is_empty() { &source[..source.find("fn below").unwrap()] } else { source };
        at.write("tested.hthr", &format!("import std::word;\nimport even;\n{import}{own}"));
        let said = at.beside(&[&["build", "tested.hthr", "--obj", "tested.o"], &exports[..]].concat());
        for part in ["halved: h: even(n) == true\n", "between: h: a < b ∧ b < c\n", "same: h: a = b\n", "odd: h: ¬even(n) = true\n"] { assert!(said.contains(part), "{part}\n{said}") }
        assert!(!said.contains("Assumed"), "{said}");
        at
    });
    assert!(fs::read(plain.0.join("tested.o")).unwrap() == fs::read(more.0.join("tested.o")).unwrap());

    // Here nothing else decides it, and the output names what is missing.
    let said = more.beside(&["build", "tested.hthr", "--obj", "below.o", "--export", "below", "--header", "below.h"]);
    for part in ["Assumed about the caller:\n  below: h: 1 <= rank(n < 5) (not tested: `read` can't make code for `rank(n < 5)`: no word holds this number", "(in `rank`))\n"] { assert!(said.contains(part), "{part}\n{said}") }
    assert!(fs::read_to_string(more.0.join("below.h")).unwrap().contains(" *   - h: 1 <= rank(n < 5)\n"));
}

/// Two files have native code of the same name, and a file calls both. Several functions
/// call the same ones, and one of those is exported, too. That one calls itself, so the build makes it a routine.
const HELPER: &str = "
fn mix(a, b: u64) → u64 { (a * b) ⊕ (a + b) }
fn mix::native → Native(mix) { by read }
register native mix::native;
fn twice(a, b: u64) → u64 { let c = mix(a, b); mix(c, c - a) }
fn twice::native → Native(twice) { by read }
register native twice::native;
";
const OTHER: &str = "
fn stir(a, b: u64) → u64 { a - b }
fn mix::native → Native(stir) { by read }
register native mix::native;
";
const CALLS: &str = "import helper;
import other;
fn both(n: u64) → u64 { mix(stir(n, 3), 3) }
fn four(a, b: u64) → u64 { twice(mix(a, b), twice(b, a)) }
fn fibonacci(n: u64) → u64 decreases n.toNat() { if n < 2 { n } else { fibonacci(n - 1) + fibonacci(n - 2) } }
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
fn a_file_has_each_function_once() {
    let at = Place::new("calls");
    at.write("helper.hthr", &format!("{IMPORTS}{HELPER}"));
    at.write("other.hthr", &format!("{IMPORTS}{OTHER}"));
    at.write("calls.hthr", &format!("{IMPORTS}{CALLS}"));
    at.write("caller.c", CALLS_CALLER);
    let library = format!("{ROOT}/lib");
    let built = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["build", "calls.hthr", "--export", "both", "--export", "four", "--export", "fibonacci", "--export", "far", "--obj", "calls.o", "--header", "calls.h", "--proof", "proof.hthr", "--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
        .env("HEATHER_LIB_DIR", library).current_dir(&at.0).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let proof = at.read("proof.hthr");
    let parts: Vec<_> = proof.split("Placed::mk(").skip(1).map(|rest| rest.split(", ").nth(1).unwrap()).collect();
    assert_eq!(parts, ["helper::mix::native", "other::mix::native", "both::native", "helper::twice::native", "four::native", "chosen_routines::calls::fibonacci::native", "far::native"].map(|n| format!("Native::part({n})")));
    // A debugger can name the others, too.
    assert_eq!(at.symbols("calls.o"), ["T both", "T far", "T fibonacci", "T four", "t helper::mix", "t helper::twice", "t other::stir"]);
    let header = at.read("calls.h");
    assert!(header.contains("Uses 40 bytes of stack") && header.contains("the stack that it uses depends on the arguments"), "{header}");
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "calls.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// A generic function that has to be a routine is one for each list of types that it's called with.
#[test]
fn a_generic_function_is_a_routine_for_each_of_its_types() {
    let at = Place::new("kinds");
    at.write("kinds.hthr", &format!("{IMPORTS}
fn total<A>(kept: A, n, sum: u64) → u64 decreases n.toNat() {{ if 0 < n {{ total(kept, n - 1, sum + n) }} else {{ sum }} }}
fn between<A>(kept: A, n: u64) → u64 {{ total(kept, n, 0) }}
fn kinds(a: u64, b: u8, n: u64) → u64 {{ between(a, n) * 1000 + between(b, n + 1) + between(a, 1) }}
"));
    at.beside(&["build", "kinds.hthr", "--export", "kinds", "--obj", "kinds.o", "--header", "kinds.h"]);
    assert_eq!(at.symbols("kinds.o"), ["T kinds", "t kinds::total<u64>", "t kinds::total<u8>"]);
    at.write("caller.c", "#include \"kinds.h\"\nint main(void) { return kinds(7, 8, 3) != 6011 || kinds(0, 0, 0) != 2; }\n");
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "caller.c", "kinds.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// A build notes which functions it made routines. The next one takes that, and a note that is wrong
/// or can't be read does no harm.
#[test]
fn what_the_last_build_found_out_can_be_wrong() {
    let at = Place::new("noted");
    at.write("noted.hthr", &format!("{IMPORTS}
fn halvings_of_noted(n: u64) → u64 decreases n.toNat() {{ if n < 2 {{ 0 }} else {{ halvings_of_noted(n / 2) + 1 }} }}
fn noted(n: u64) → u64 {{ halvings_of_noted(n) + n }}
"));
    let build = || {
        let said = at.ok(&["build", "noted.hthr", "--export", "noted", "--obj", "noted.o", "--report"]);
        assert!(said.contains("halvings_of_noted is a routine of its own, since it calls itself"), "{said}");
        fs::read(at.0.join("noted.o")).unwrap()
    };
    let first = build();
    let note = fs::read_dir(format!("{ROOT}/target/k1-cache/routines")).unwrap().map(|e| e.unwrap().path())
        .find(|path| fs::read_to_string(path).is_ok_and(|text| text.contains("halvings_of_noted"))).unwrap();
    let text = fs::read_to_string(&note).unwrap();
    let key = text.lines().next().unwrap();
    for wrong in [text.clone(), format!("{key}\n"), text.replace("halvings_of_noted", "nobody"), "?".into()] {
        fs::write(&note, wrong).unwrap();
        assert!(build() == first);
        assert_eq!(fs::read_to_string(&note).unwrap(), text);
    }
    fs::remove_file(note).unwrap();
}

/// The instructions on vector registers, against the same functions one word at a time. The buffers
/// end where a page ends that nobody may read.
const LANES_CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "lanes.h"
#include <stdio.h>
#include <stddef.h>
#include <string.h>
#include <sys/mman.h>
#define CHECK(x) do { if (!(x)) { printf("%s at n = %d\n", #x, (int)n); return 1; } } while (0)

static uint64_t next_word(void) { static uint64_t x = 88172645463325252u; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
static void *room(uint64_t bytes) {
    uint8_t *p = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || mprotect(p + 4096, 4096, PROT_NONE)) return NULL;
    for (uint64_t i = 0; i < bytes; i++) p[4096 - bytes + i] = (uint8_t)next_word();
    return p + 4096 - bytes;
}
static uint64_t lane(const uint64_t *xs, uint64_t n, uint64_t i, uint64_t k, uint64_t without) { return i <= n && 4 <= n - i ? xs[i + k] : without; }

int main(void) {
    for (uint64_t n = 0; n < 200; n++) {
        uint8_t *bytes = room(n), odd = 0;
        for (uint64_t i = 0; i < n; i++) odd ^= bytes[i];
        CHECK(parity(bytes, n) == odd);

        uint64_t count = n % 24, *longs = room(8 * count), i = next_word() % (count + 2), j = n % 7 ? next_word() % (count + 2) : ~(uint64_t)0 - n % 5;
        uint64_t sum = 0, common = ~(uint64_t)0;
        for (uint64_t k = 0; k < 4; k++) {
            uint64_t a = lane(longs, count, i, k, 7);
            sum += a;
            common &= a & lane(longs, count, j, k, a);
        }
        CHECK(common_bits(longs, count, i, j) == common + sum);

        uint32_t *xs = room(32), *ys = room(32), bits = 0, x = (uint32_t)next_word(), y = x * 69069 + 1, call = 0;
        for (uint64_t k = 0; k < 8; k++) bits |= (((xs[k] + ys[k] - 3) & 0x00ff00ff) ^ xs[k]) | ys[k];
        CHECK(mixed(xs, 8, ys, 8) == bits);
        for (uint64_t k = 0; k < 4; k++) call += (xs[k] ^ y) + xs[k];
        CHECK(over_a_call(xs, 4, x) == call);

        uint16_t *shorts = room(2 * (8 + count)), factor = (uint16_t)(next_word() | 1);
        uint32_t product = 1;
        for (uint64_t k = 0; k < 8; k++) { shorts[count + k] |= 1; product = (uint16_t)(product * (uint16_t)((uint32_t)shorts[count + k] * factor)); }
        CHECK(products(shorts, 8 + count, factor, count) == product);

        /* Longer words, where half of the lanes have the top bit. */
        uint8_t *left = room(16), *right = room(16), *signs = room(32);
        uint16_t *halves = room(48);
        uint64_t apart = 0, total = 0;
        uint32_t of_bytes = 0;
        for (uint64_t k = 0; k < 16; k++) apart ^= (uint64_t)left[k] - (uint64_t)right[k];
        CHECK(far_apart(left, 16, right, 16) == apart);
        for (uint64_t k = 0; k < 24; k++) total += (uint64_t)(int64_t)(int16_t)halves[k];
        for (uint64_t k = 0; k < 8; k++) total += (uint64_t)(int64_t)(int32_t)ys[k];
        CHECK(signed_total(halves, 24, ys, 8) == total);
        for (uint64_t k = 0; k < 32; k++) of_bytes += (uint32_t)(int32_t)(int8_t)signs[k];
        CHECK(signed_bytes(signs, 32) == of_bytes);

        /* Answers to tests, for close and equal values too, and for ones with the top bit. */
        uint8_t *text = room(32 + count);
        uint32_t *us = room(64), *vs = room(64), *few = room(16), letters = 0, less = 0;
        uint16_t *as = room(48), *bs = room(48), sum16 = 0;
        uint64_t sign = 0;
        for (uint64_t k = 0; k < 32; k++) { if (text[count + k] & 1) text[count + k] = (uint8_t)(94 + (text[count + k] >> 1) % 32); letters |= (uint32_t)(text[count + k] >= 97 && text[count + k] <= 122) << k; }
        CHECK(small_letters(text, 32 + count, count) == letters);
        for (uint64_t k = 0; k < 16; k++) { uint64_t r = next_word(); if (r & 1) vs[k] = us[k] + (uint32_t)(r >> 1) % 3 - 1; if (r % 5 == 0) vs[k] = 7; less |= (uint32_t)(us[k] < vs[k] || vs[k] == 7) << k; }
        CHECK(less_or_seven(us, 16, vs, 16) == less);
        for (uint64_t k = 0; k < 4; k++) { uint64_t r = next_word(); if (r % 3 == 0) few[k] = 0; if (r % 3 == 1) few[k] = x + (uint32_t)(r >> 8) % 3 - 1; sign |= (uint64_t)(((int32_t)x < (int32_t)few[k]) != (few[k] != 0)) << k; }
        CHECK(less_with_sign(few, 4, x) == sign);
        bool far = false;
        for (uint64_t k = 0; k < 24; k++) {
            bs[k] = (uint16_t)(as[k] + (n % 3 ? 0 : 990 + n / 3 % 20));
            if (k == n % 31) bs[k] = (uint16_t)next_word();
            if (n % 4 == 0) as[k] = 3;
            far |= as[k] != bs[k] && ((uint16_t)(as[k] + 100) < bs[k] || (uint16_t)(bs[k] - as[k]) > 1000) && as[k] != 3;
        }
        CHECK(any_far(as, 24, bs, 24) == far);
        for (uint64_t k = 0; k < 8; k++) sum16 += (uint16_t)(((uint32_t)as[k] * as[k] - 3) * (uint16_t)(factor + 1) + (uint16_t)~as[k]);
        CHECK(polynomial(as, 24, factor) == sum16);
        /* What no single instruction does. Close and equal words of 64 bits differ in one half, or not at all. */
        uint64_t *as64 = room(128), *bs64 = room(64), product64 = 0, away = 0, signs64 = 0;
        uint8_t product8 = 0, sum8 = 0, cut8 = 0, *sevens = room(16);
        uint32_t product32 = 0, answers = 0, turned = 0, classes = 0, cut32 = 0, single = 0, either = 0, seven = 0;
        uint16_t cut16 = 0, *cs = room(32);
        for (uint64_t k = 0; k < 8; k++) { uint64_t r = next_word(); if (r % 3) bs64[k] = as64[k] + (r % 3 == 1 ? r >> 8 & 1 : (r >> 8 & 3) - 1) * (r >> 16 & 1 ? 4294967296u : 1); }
        for (uint64_t k = 0; k < 16; k++) product8 ^= (uint8_t)(signs[k] * signs[16 + k]);
        for (uint64_t k = 0; k < 4; k++) product32 ^= us[k] * us[4 + k];
        for (uint64_t k = 0; k < 2; k++) product64 ^= as64[k] * as64[2 + k];
        CHECK(all_products(signs, 32, us, 8, as64, 4) == product8 + (uint64_t)product32 + product64);
        for (uint64_t k = 0; k < 8; k++) answers |= (uint32_t)(as64[k] < bs64[k]) << k | (uint32_t)((int64_t)as64[k] < (int64_t)bs64[k]) << (8 + k) | (uint32_t)(as64[k] == bs64[k]) << (16 + k);
        CHECK(long_answers(as64, 8, bs64, 8) == answers);
        for (uint64_t k = 0; k < 16; k++) sum8 += (uint8_t)((uint8_t)((uint8_t)(left[k] << 3) + (left[k] >> 2)) ^ (uint8_t)((int8_t)left[k] >> 4));
        CHECK(shifted_bytes(left, 16) == sum8);
        for (uint64_t k = 0; k < 8; k++) turned += (us[k] >> 7 | us[k] << 25) ^ (uint32_t)((int32_t)us[k] >> 18) ^ us[k] >> 3;
        CHECK(turned_words(us, 8) == turned);
        for (uint64_t k = 0; k < 4; k++) away += as64[k] < bs64[k] ? bs64[k] - as64[k] : as64[k] - bs64[k];
        CHECK(distances(as64, 4, bs64, 4) == away);
        for (uint64_t k = 0; k < 8; k++) {
            uint64_t r = next_word();
            us[k] = r % 5 == 0 ? 7 : r % 5 == 1 ? 200 : r % 5 == 2 ? us[k] : (uint32_t)(r >> 8) % 300;
            classes += us[k] < 100 ? 1 : us[k] < 200 ? 16 : 256;
            answers = k ? answers : 0;
            answers |= (uint32_t)(us[k] < 100 ? us[k] == 7 : us[k] != 200) << k;
        }
        CHECK(in_classes(us, 8) == classes + (answers << 16));
        for (uint64_t k = 0; k < 16; k++) {
            if (next_word() & 1) cs[k] = (uint16_t)(cs[k] % 512);
            cut32 += (uint32_t)as64[k];
            cut16 += (uint16_t)((uint16_t)(vs[k] >> 9) - cs[k]);
            cut8 ^= (uint8_t)((uint8_t)as64[k] + (cs[k] < 256 ? cs[k] : 255));
        }
        CHECK(cut_short(as64, 16, vs, 16, cs, 16) == cut32 + ((uint32_t)cut16 << 8) + cut8);
        for (uint64_t k = 0; k < 16; k++) {
            uint64_t r = next_word();
            if (r % 4) vs[k] = r % 4 == 1 ? 7 : (uint32_t)(r >> 8) % 5;
            if (r >> 16 & 1) sevens[k] = r >> 17 & 1 ? 7 : 9;
            seven |= (uint32_t)((vs[k] == 7 && sevens[k] == 7) || (vs[k] < 3 && sevens[k] != 9)) << k;
        }
        CHECK(both_seven(vs, 16, sevens, 16) == seven);
        for (uint64_t k = 0; k < 4; k++) { uint64_t r = next_word(); if (r & 1) bs64[k] = r & 2 ? 7 : (r >> 8) % 1010; either |= (uint32_t)(n & 1 ? bs64[k] == 7 : bs64[k] < 1000) << k; }
        CHECK(either_test(bs64, 4, n & 1) == either + (either ? 16 : 32));
        for (uint64_t k = 0; k < 4; k++) single += (uint32_t)__builtin_popcount(us[k]) + (n < 32 ? us[k] >> n : 0) + us[k] / 7;
        CHECK(one_by_one(us, 4, (uint32_t)n) == single);
        for (uint64_t k = 0; k < 4; k++) signs64 ^= (uint64_t)((int64_t)as64[k] >> 7);
        CHECK(far_signs(as64, 4) == signs64);
        uint64_t mixed_total = 0, squares = 0;
        for (uint64_t k = 0; k < 8; k++) { mixed_total += (uint64_t)halves[k] * us[k]; squares += (uint64_t)us[k] * us[k]; }
        CHECK(long_products(halves, 24, us, 8) == (mixed_total ^ squares));
        uint16_t least = 65535, most = factor;
        for (uint64_t k = 0; k < 24; k++) { if (halves[k] < least) least = halves[k]; if (halves[k] > most) most = halves[k]; }
        CHECK(least_and_most(halves, 24, factor) == (least ^ most));
        uint8_t *small = room(32), passing = 0;
        for (uint64_t k = 0; k < 32; k++) { if (n % 3 == 0 || (n % 3 == 1 && k != n % 32)) small[k] %= 100; if (n % 3 == 2) small[k] |= 128; passing += small[k] < 100; }
        CHECK(one_or_all(small, 32, n & 1) == (passing == 32 ? 1 : passing && (n & 1) ? 2 : 3));
        CHECK(back_and_forth(x, y) == (y - x) + (x - 5) * ((y - 6) ^ x));
        uint8_t upper[80], lower[80];
        for (uint64_t k = 0; k < 80; k++) upper[k] = lower[k] = (uint8_t)(next_word() % 2 ? 90 + next_word() % 40 : next_word());
        upper_case(upper, 80, n % 81);
        for (uint64_t k = 0; k < 80; k++) CHECK(upper[k] == (k < n % 81 / 16 * 16 && lower[k] >= 97 && lower[k] <= 122 ? lower[k] - 32 : lower[k]));
        /* What the stores leave, and nothing beyond it. */
        uint32_t cross[64], was[64];
        for (uint64_t k = 0; k < 64; k++) cross[k] = was[k] = (uint32_t)next_word();
        crossed(cross, 64, n % 65);
        for (uint64_t k = 0; k < 64; k++) CHECK(cross[k] == was[k < n % 65 / 8 * 8 ? k ^ 4 : k]);
        uint16_t over[40], old[40];
        for (uint64_t k = 0; k < 40; k++) over[k] = old[k] = (uint16_t)next_word();
        over_one_another(over, 40, bs, 24, n % 21);
        for (uint64_t k = 0; k < 16; k++) old[n % 21 + k] = bs[k];
        old[n % 21 + 5] = 7;
        for (uint64_t k = 0; k < 8; k++) old[n % 21 + 12 + k] = (uint16_t)(2 * (k == 1 ? 7 : bs[4 + k]));
        old[n % 21 + 12] = (uint16_t)(old[n % 21 + 13] + 1);
        CHECK(memcmp(over, old, sizeof over) == 0);
    }
    /* Two GiB that nobody writes to, but for the last page. */
    uint64_t n = 268435455, *far = mmap(NULL, 8 * (n + 513), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    CHECK(far != MAP_FAILED);
    for (uint64_t k = 0; k < 4; k++) far[n + k] = 5 + 100 * k;
    CHECK(two_gib_along(far, n + 4) == 620);
    return 0;
}
"#;

#[test]
fn lanes_give_what_c_gives_one_by_one() {
    let at = Place::new("lanes");
    let exports = ["mixed", "products", "parity", "common_bits", "over_a_call", "far_apart", "signed_total", "signed_bytes", "two_gib_along", "small_letters", "less_or_seven", "less_with_sign", "any_far", "polynomial", "all_products", "long_answers", "shifted_bytes", "turned_words", "upper_case", "distances", "in_classes", "cut_short", "both_seven", "either_test", "one_by_one", "far_signs", "long_products", "back_and_forth", "least_and_most", "one_or_all", "crossed", "over_one_another"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", &format!("{ROOT}/lib/native/examples/lanes.hthr"), "--obj", "lanes.o", "--header", "lanes.h"], &exports[..]].concat());
    at.write("caller.c", LANES_CALLER);
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "lanes.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// More words of arguments than C has registers for. The others are on the
/// stack, from C, between our own functions, and in a loop.
const MANY: &str = r#"
fn eight(a: u8, b: u16, c: u32, d: u64, e: u8, f: u64, g: u16, h: Bool) → u64 { if h { d - f + a.resize(64) + b.resize(64) + c.resize(64) + e.resize(64) + g.resize(64) } else { g.resize(64) } }
fn eight::native → Native(eight) { by read }
register native eight::native;

// Its own arguments on the stack go to those of the function that it calls, in another order.
fn turned(a, b, c, d, e, f, g, h, i: u64) → u64 { let x := eight(i.resize(8), h.resize(16), g.resize(32), f, e.resize(8), d, c.resize(16), b < a); x + eight(1, 2, 3, i, 5, h, 7, true) * i + g }
fn turned::native → Native(turned) { by read }
register native turned::native;

// Four buffers, so the last one and more are on the stack. The tests of the preconditions
// find them there.
fn four(a, b, c, d: List<u8>, i: u64, ha: i.toNat() < a.len(), hb: i.toNat() < b.len(), hc: i.toNat() < c.len(), hd: i.toNat() < d.len()) → u8 { a[i] + b[i] * 2 + c[i] * 4 + d[i] * 8 }

// A buffer on the stack that changes, a test of the others against it, and a number after it.
fn added(a, b, c, to: List<u16>, n: u64, room: n.toNat() <= to.len(), fa: n.toNat() <= a.len(), fb: n.toNat() <= b.len(), fc: n.toNat() <= c.len()) → List<u16> {
    let mut out = Buffer::mk(to, room);
    for i in n { out[i] := a[i] + b[i] + c[i]; }
    out.items
}

fn sum_turned(n, a, b, c, d, e, f, g: u64) → u64 {
    let mut s: u64 = 0;
    for i in n {
        s := s + turned(i, a, b, c, d, e, f, g, s);
    }
    s + g
}
"#;
const MANY_CALLER: &str = r#"
#define _DEFAULT_SOURCE
#include "many.h"
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define STOPS(x, code) do { int how; pid_t child = fork(); if (!child) { (void)(x); _exit(0); } \
    if (waitpid(child, &how, 0) != child || !WIFSIGNALED(how) || WTERMSIG(how) != SIGILL) return code; } while (0)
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
    uint8_t p[3] = {1, 2, 3}, q[4] = {4, 5, 6, 7};
    STOPS(four(p, 3, q, 4, q, 4, q, 4, 3), 5);
    STOPS(four(q, 4, q, 4, q, 4, p, 3, 3), 6);
    uint16_t *m = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    for (uint16_t i = 0; i < 40; i++) m[i] = i;
    added(m, 10, m + 5, 10, m, 10, m + 20, 10, 10);
    for (uint16_t i = 0; i < 40; i++) if (m[i] != (i >= 20 && i < 30 ? 3 * (i - 20) + 5 : i)) return 7;
    STOPS(added(m, 10, m + 5, 10, m, 10, m + 20, 10, 11), 8);
    STOPS(added(m, 10, m + 5, 10, m, 10, m + 9, 10, 10), 9);
    STOPS(added(m + 12, 10, m, 10, m, 10, m + 20, 10, 0), 10);
    STOPS(added(m, 10, m, 10, m + 29, 10, m + 20, 10, 10), 11);
    return m[9] != 9 || m[29] != 32;
}
"#;

#[test]
fn arguments_on_the_stack_are_where_c_has_them() {
    let at = Place::new("many");
    at.write("many.hthr", &format!("{IMPORTS}import std::data::list::buffer;\n{MANY}"));
    at.write("caller.c", MANY_CALLER);
    let exports = ["eight", "turned", "four", "sum_turned", "added"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "many.hthr", "--obj", "many.o", "--header", "many.h"], &exports[..]].concat());
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "many.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
}

/// More words of results than there are registers for. The others come back in the
/// caller's first slots, where the arguments on the stack were. C has no such results, so
/// it calls functions that use them.
const RESULTS: &str = r#"
struct Ten { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64, j: u64 }

fn spread(x, y: u64) → Ten { Ten::mk(x, y, x + y, x - y, x * y, x ⊕ y, x + 1, y + 1, x + x, y + y) }
fn spread::native → Native(spread) { by read }
register native spread::native;

fn gather(x, y: u64) → u64 { let t := spread(x, y); t.a + 2 * t.b + 3 * t.c + 4 * t.d + 5 * t.e + 6 * t.f + 7 * t.g + 8 * t.h + 9 * t.i + 10 * t.j }

// With two ways to return, register rax says which one it was.
inductive Parts { all(t: Ten, k: u64), one(x: u8), none }
fn parts(x, y: u64) → Parts { if x < y { Parts::all(spread(x, y), x) } else { if x == y { Parts::none } else { Parts::one(x.resize(8)) } } }
fn parts::native → Native(parts) { by read }
register native parts::native;
fn part(x, y: u64) → u64 { match parts(x, y) { all(t, k) => t.a - t.b + t.c * t.d + t.e - t.f + t.g * t.h - t.i + t.j * k, one(x) => x.resize(64), none => 7 } }

// Seven arguments and ten words of results: both are in the caller's first slots.
fn shifted(a, b, c, d, e, f, g: u64) → Ten { Ten::mk(g, a, b, c, d, e, f, a + g, b ⊕ f, c - e) }
fn shifted::native → Native(shifted) { by read }
register native shifted::native;
fn round_of(a, b, c, d, e, f, g: u64) → u64 { let t := shifted(a, b, c, d, e, f, g); let u := shifted(t.j, t.i, t.h, t.g, t.f, t.e, t.d); t.a + 3 * u.a - t.b * u.b + t.c * u.c - u.d + 5 * u.e + u.f * t.f - u.g + 7 * u.h + t.i * u.i - 11 * u.j }

// Five buffers come back, in another order.
struct Five { a: List<u8>, b: List<u8>, c: List<u8>, d: List<u8>, e: List<u8> }
fn moved(a, b, c, d, e: List<u8>) → Five { Five::mk(e, c, a, b, d) }
fn moved::native → Native(moved) { by read }
register native moved::native;
fn read_moved(a, b, c, d, e: List<u8>, i: u64, ha: i.toNat() < a.len(), hb: i.toNat() < b.len(), hc: i.toNat() < c.len(), hd: i.toNat() < d.len(), he: i.toNat() < e.len()) → u8 {
    let m := moved(a, b, c, d, e);
    let n := moved(m.a, m.b, m.c, m.d, m.e);
    n.a[i] + 2 * n.b[i] + 4 * n.c[i] + 8 * n.d[i] + 16 * n.e[i]
}
"#;
const RESULTS_CALLER: &str = r#"
#include "results.h"
static uint64_t plain_gather(uint64_t x, uint64_t y) { return x + 2 * y + 3 * (x + y) + 4 * (x - y) + 5 * (x * y) + 6 * (x ^ y) + 7 * (x + 1) + 8 * (y + 1) + 18 * x + 20 * y; }
static uint64_t plain_part(uint64_t x, uint64_t y) { return x > y ? (uint8_t)x : x == y ? 7 : x - y + (x + y) * (x - y) + x * y - (x ^ y) + (x + 1) * (y + 1) - 2 * x + 2 * y * x; }
static void plain_shifted(const uint64_t *a, uint64_t *t) { uint64_t r[10] = {a[6], a[0], a[1], a[2], a[3], a[4], a[5], a[0] + a[6], a[1] ^ a[5], a[2] - a[4]}; for (int i = 0; i < 10; i++) t[i] = r[i]; }
static uint64_t plain_round(const uint64_t *a) {
    uint64_t t[10], u[10]; plain_shifted(a, t);
    uint64_t b[7] = {t[9], t[8], t[7], t[6], t[5], t[4], t[3]}; plain_shifted(b, u);
    return t[0] + 3 * u[0] - t[1] * u[1] + t[2] * u[2] - u[3] + 5 * u[4] + u[5] * t[5] - u[6] + 7 * u[7] + t[8] * u[8] - 11 * u[9];
}
static uint64_t x = 88172645463325252u;
static uint64_t next(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
int main(void) {
    for (int k = 0; k < 20000; k++) {
        uint64_t a[7]; for (int j = 0; j < 7; j++) a[j] = next() >> (k % 3 * 28);
        if (gather(a[0], a[1]) != plain_gather(a[0], a[1])) return 1;
        if (part(a[0], a[1]) != plain_part(a[0], a[1]) || part(a[2], a[2]) != 7) return 2;
        if (round_of(a[0], a[1], a[2], a[3], a[4], a[5], a[6]) != plain_round(a)) return 3;
        uint8_t p[5][3]; for (int i = 0; i < 5; i++) for (int j = 0; j < 3; j++) p[i][j] = next();
        // Twice (a, b, c, d, e) to (e, c, a, b, d).
        for (uint64_t i = 0; i < 3; i++)
            if (read_moved(p[0], 3, p[1], 3, p[2], 3, p[3], 3, p[4], 3, i) != (uint8_t)(p[3][i] + 2 * p[0][i] + 4 * p[4][i] + 8 * p[2][i] + 16 * p[1][i])) return 4;
    }
    return 0;
}
"#;

#[test]
fn results_on_the_stack_come_back_to_the_caller() {
    let at = Place::new("results");
    at.write("results.hthr", &format!("{IMPORTS}{RESULTS}"));
    at.write("caller.c", RESULTS_CALLER);
    let exports = ["gather", "part", "round_of", "read_moved"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "results.hthr", "--obj", "results.o", "--header", "results.h"], &exports[..]].concat());
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "results.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
}

/// The library's `copy_over` is a routine that the compiler doesn't make. The file has it once, after
/// the tables. Lists of all lengths are copied, with other values around the call.
const COPIES: &str = "import std::word;
import std::data::list::copied;
fn over(to, from: List<u8>) → List<u8> { copy_over(to, from) }
fn small → List<u8> { [5, 6, 255] }
fn twice(to, from: List<u8>, a, b: u8) → List<u8> {
    let first := copy_over(to, small);
    let c := a * b;
    let mut out := copy_over(first, from);
    if h: 0 < out.len() { out[0] := out[0] + c + a; }
    out
}
";
const COPIES_CALLER: &str = r#"
#include <assert.h>
#include <string.h>
#include "copies.h"
int main(void) {
    static uint8_t from[300], to[300], want[300];
    for (int n = 0; n < 40; n++) for (int m = 0; m < 40; m++) for (int both = 0; both < 2; both++) {
        for (int i = 0; i < 300; i++) { from[i] = (uint8_t)(i * 7 + 1); to[i] = want[i] = (uint8_t)(i * 5 + 2); }
        if (both) memcpy(want + 100, "\5\6\377", (size_t)(n < 3 ? n : 3));
        memcpy(want + 100, from + 100, (size_t)(n < m ? n : m));
        if (both && n) want[100] = (uint8_t)(want[100] + 77 * m + 77);
        if (both) twice(to + 100, (uint64_t)n, from + 100, (uint64_t)m, 77, (uint8_t)m);
        else over(to + 100, (uint64_t)n, from + 100, (uint64_t)m);
        assert(!memcmp(to, want, 300));
        /* Nobody may call it while the direction flag is set. It copies upwards all the same. */
        uint8_t *into = to + 100;
        const uint8_t *of = from + 100;
        uint64_t rsi = (uint64_t)n, rcx = (uint64_t)m;
        from[100] ^= 1;
        if (n && m) want[100] = from[100];
        __asm__ volatile("leaq -128(%%rsp), %%rsp\n\tstd\n\tcall *%[f]\n\tcld\n\tleaq 128(%%rsp), %%rsp"
            : "+D"(into), "+S"(rsi), "+d"(of), "+c"(rcx) : [f] "r"(over)
            : "rax", "r8", "r9", "r10", "r11", "memory", "cc",
              "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
        assert(!memcmp(to, want, 300));
    }
    return 0;
}
"#;

#[test]
fn a_copy_is_one_instruction() {
    let at = Place::new("copies");
    at.write("copies.hthr", COPIES);
    at.write("caller.c", COPIES_CALLER);
    at.beside(&["build", "copies.hthr", "--export", "over", "--export", "twice", "--obj", "copies.o", "--header", "copies.h", "--proof", "proof.hthr"]);
    assert_eq!(at.symbols("copies.o").iter().filter(|name| *name == "t Native::Given::copy").count(), 1);
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "copies.o", "-o", "caller"]);
    at.run("./caller", &[]);
    at.beside(&["check", "proof.hthr"]);
}

/// What a function has is one of two buffers, or of a buffer and a table, or its own buffer
/// after a call of itself. Tables are used by functions, by one that they call, and by a test
/// of a precondition. The file has each table once.
const CHOSEN: &str = r#"
fn pick(xs, ys: List<u8>, n: u64) → List<u8> { if n == 0 { ys } else { xs } }
fn first_of(xs, ys: List<u8>, n: u64) → u8 {
    let zs := if n == 0 { ys } else { xs };
    if h: 0 < zs.len() { zs[0] } else { 0 }
}
fn down(xs: List<u64>, n: u64) → List<u64> decreases n.toNat() {
    if n == 0 { xs } else {
        let mut ys := xs;
        if h: 0 < ys.len() { ys[0] := ys[0] * 3 + n; }
        down(ys, n - 1)
    }
}
fn small → List<u8> { [5, 6, 255] }
fn or_small(xs: List<u8>, b: Bool) → List<u8> { if b { small } else { xs } }
fn at(i: u64) → u8 { if h: i.toNat() < 3 { small[i] } else { 0 } }
fn at::native → Native(at) { by read }
register native at::native;
fn odds → List<u16> { [1, 3, 5, 7, 65535] }
fn odd(i: u64, h: at(i) == 6) → u16 { if h: i.toNat() < 5 { odds[i] } else { 0 } }
"#;
const CHOSEN_CALLER: &str = r#"
#define _GNU_SOURCE
#include "chosen.h"
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void) {
    uint8_t p[3] = {1, 2, 3}, q[2] = {8, 9};
    struct pick_result a = pick(p, 3, q, 2, 0), b = pick(p, 3, q, 2, 5);
    if (a.items != q || a.length != 2 || b.items != p || b.length != 3) return 1;
    if (first_of(p, 3, q, 2, 0) != 8 || first_of(p, 3, q, 2, 1) != 1 || first_of(p, 3, q, 0, 0) != 0) return 2;
    uint64_t xs[2] = {7, 70}, want = 7;
    for (uint64_t n = 9; n > 0; n--) want = want * 3 + n;
    struct down_result d = down(xs, 2, 9);
    if (d.items != xs || d.length != 2 || xs[0] != want || xs[1] != 70) return 3;
    struct or_small_result s = or_small(p, 3, false), t = or_small(p, 3, true);
    if (s.items != p || t.length != 3 || t.items[0] != 5 || t.items[2] != 255) return 4;
    if (at(0) != 5 || at(2) != 255 || at(3) != 0 || odd(1) != 3) return 5;
    pid_t child = fork();
    if (child == 0) { odd(2); _exit(0); }
    int status;
    waitpid(child, &status, 0);
    return !(WIFSIGNALED(status) && WTERMSIG(status) == SIGILL);
}
"#;

/// The object file for `f` of this program. The names in it are the same for each `text`.
fn object_of(test: &str, text: &str) -> Vec<u8> {
    let at = Place::new(test);
    at.write("one.hthr", text);
    at.ok(&["build", "one.hthr", "--export", "f", "--obj", "one.o"]);
    fs::read(at.0.join("one.o")).unwrap()
}

/// `lower_bound` of std::cost is written for any kind of number, and for elements of any type that
/// can be compared. On words that must not cost anything: the object files are equal, byte for byte.
#[test]
fn a_program_for_any_kind_of_number_is_as_good_as_one_for_words() {
    let any = r#"
import std::word;
import std::finite::orders;
import std::cost::lower_bound;
fn f(xs: List<u32>, key: u32) → u64 { lower_bound(xs, key) }
"#;
    let words = r#"
import std::word;
fn f(xs: List<u32>, key: u32) → u64 {
    let n: u64 := BitVec::ofNat(xs.len());
    let mut lo := 0;
    let mut hi := n;
    while lo < hi && hi <= n {
        let m := lo + (hi - lo) / 2;
        if xs[m] < key { lo := m + 1; } else { hi := m; }
    }
    lo
}
"#;
    assert!(object_of("any-number", any) == object_of("words", words), "`lower_bound` at u64 has other code than the search written for u64");
}

/// The compiler has rules about `n < 2 ^ 64`, and has to see that `Fits<u64>(n)` is that.
#[test]
fn a_limit_is_tested_the_same_with_and_without_its_name() {
    let program = |list: &str, byte: &str| format!("import std::word;\nfn f(xs: List<u32>, x: u64, a: {list}, b: {byte}) → u64 {{ BitVec::ofNat(xs.len()) + x }}\n");
    let named = program("Fits<u64>(xs.len())", "Fits<u8>(x.toNat())");
    let written = program("xs.len() < 2 ^ 64", "x.toNat() < 2 ^ 8");
    assert!(object_of("named-limit", &named) == object_of("written-limit", &written), "`Fits` has another test than the limit written out");
}

#[test]
fn buffers_and_tables_that_are_chosen_when_the_program_runs() {
    let at = Place::new("chosen");
    at.write("chosen.hthr", &format!("{IMPORTS}import std::data::list::buffer;\n{CHOSEN}"));
    at.write("caller.c", CHOSEN_CALLER);
    let exports = ["pick", "first_of", "down", "or_small", "at", "odd"].map(|name| ["--export", name]).concat();
    at.ok(&[&["build", "chosen.hthr", "--obj", "chosen.o", "--header", "chosen.h"], &exports[..]].concat());
    // The table is there once, for all three functions. Zeros follow it, and not where an instruction has the same three bytes.
    let count = fs::read(at.0.join("chosen.o")).unwrap().windows(5).filter(|w| *w == [5, 6, 255, 0, 0]).count();
    assert_eq!(count, 1);
    // `odd` tests its precondition first, and its own code has another name.
    let names = at.symbols("chosen.o");
    assert!(["T odd", "t chosen::odd", "t chosen::odd::preconditions", "t tables"].iter().all(|name| names.iter().any(|n| n == name)), "{names:?}");
    for level in ["-O0", "-O2"] {
        at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", level, "caller.c", "chosen.o", "-o", "caller"]);
        at.run("./caller", &[]);
    }
}

/// Each routine is compiled by itself and sees only its own tables. `both` finds the short one at the start
/// of the long one, and in the file they are apart, since `first` has brought its own before.
const BEGINNINGS: &str = r#"
import std::word;
fn sixteen → List<u8> { b"0123456789abcdef" }
fn twenty → List<u8> { b"0123456789abcdefghij" }
fn first(i: u64, h: i.toNat() < 16) → u8 { let xs := sixteen; xs[i] }
fn both(i, j: u64, h: i.toNat() < 20, g: j.toNat() < 16) → u8 {
    let long := twenty;
    let short := sixteen;
    let a: u8 := long[i];
    let b: u8 := short[j];
    if a == b { 0 } else { a - b }
}
"#;

#[test]
fn a_table_can_begin_with_another() {
    let at = Place::new("beginnings");
    at.write("caller.c", r#"
#include "tables.h"
int main(void) {
    const char *all = "0123456789abcdefghij";
    for (int i = 0; i < 20; i++) for (int j = 0; j < 16; j++) if (both(i, j) != (uint8_t)(all[i] - all[j]) || first(j) != all[j]) return 1;
    return 0;
}
"#);
    at.write("tables.hthr", BEGINNINGS);
    at.ok(&["build", "tables.hthr", "--export", "first", "--export", "both", "--obj", "tables.o", "--header", "tables.h"]);
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "caller.c", "tables.o", "-o", "caller"]);
    at.run("./caller", &[]);
}

/// What the kernel has to work out for a build, by the names in the questions.
fn worked_out(at: &Place, args: &[&str]) -> Vec<String> {
    at.ok(&[args, &["--profile", "p.json"]].concat());
    let profile: serde_json::Value = serde_json::from_str(&at.read("p.json")).unwrap();
    profile["jobs"].as_array().unwrap().iter().filter(|job| job["kind"] == "work out").map(|job| job["name"].as_str().unwrap().to_owned()).collect()
}

/// An answer of the compiler is kept as long as the same is asked. A text that gets longer moves all
/// that comes after it, and is still no reason to compile the others.
#[test]
fn only_what_changed_is_compiled_again() {
    let at = Place::new("again");
    // Answers are kept from one run of the tests to the next, so each run has a number of its own that nobody has asked about.
    let own = 1_000_000 + std::time::UNIX_EPOCH.elapsed().unwrap().subsec_nanos();
    let (short, long) = (format!("agains {own}"), format!("a text that is longer than the other one {own}"));
    let program = |text: &str, factor: u32| format!("import std::word;\nfn text → List<u8> {{ b\"{text}\" }}\nfn letter(i: u64, h: i.toNat() < 5) → u8 {{ let xs := text; xs[i] }}\nfn times(x: u64) → u64 {{ x * {factor} + 990017 }}\nfn plus(x: u64) → u64 {{ x / 990013 }}\n");
    let build = ["build", "f.hthr", "--export", "letter", "--export", "times", "--export", "plus", "--obj", "f.o"];
    let routines = |all: Vec<String>| all.iter().filter(|name| name.contains("outcome_")).count();
    at.write("f.hthr", &program(&short, own));
    let first = worked_out(&at, &build);
    assert!(routines(first.clone()) >= 3, "{first:?}");
    let made = fs::read(at.0.join("f.o")).unwrap();
    assert_eq!(worked_out(&at, &build), [""; 0]);
    assert!(made == fs::read(at.0.join("f.o")).unwrap());
    at.write("f.hthr", &program(&long, own));
    // `letter`, and the routine that tests its precondition.
    assert_eq!(routines(worked_out(&at, &build)), 2);
    at.write("f.hthr", &program(&short, own + 1));
    assert_eq!(routines(worked_out(&at, &build)), 1);
    at.write("f.hthr", &program(&short, own));
    assert_eq!(worked_out(&at, &build), [""; 0]);
    assert!(made == fs::read(at.0.join("f.o")).unwrap());
}

/// Functions that have no object file, and what the message says. The first
/// ones reach the compiler, and the others stop at the reader.
const REFUSED: &[(&str, &str)] = &[
    ("fn small → List<u16> { [5, 6, 65535] }\nfn f(x: u16, i: u64, h: i.toNat() < 3) → u16 {\n    let mut ys = small;\n    ys[1] := x;\n    ys[i]\n}", "it writes to a table of constants"),
    ("fn small → List<u16> { [5, 6, 65535] }\nfn at(x: u16, i: u64, h: i.toNat() < 3) → u16 {\n    let mut ys = small;\n    ys[1] := x;\n    ys[i]\n}\nfn at::native → Native(at) { by read }\nregister native at::native;\nfn f(x: u64, h: x.toNat() < 3) → u16 { at(7, x, h) + 1 }", "it calls a function without machine code: it writes to a table of constants"),
    ("fn f(xs, ys: List<u8>, n: u64) → u8 {\n    let mut zs := if n == 0 { ys } else { xs };\n    if h: 0 < zs.len() { zs[0] := 7; }\n    let a := if h: 0 < xs.len() { xs[0] } else { 0 };\n    if h: 0 < zs.len() { a + zs[0] } else { a }\n}", "it needs a buffer as it was before it changed"),
    ("fn f(x: u64) → Option<Pair<u64, u64>> { Some(Pair::mk(x, x)) }", "and C can receive two words in all"),
    ("fn f(x: BitVec(24)) → BitVec(24) { x }", "no register or buffer holds it"),
    ("import std::memory::slots;\nimport native::slots;\nfn f(x: u64) → u64 {\n    let mut s := Slots::new<u64, 4>();\n    s[0] := x;\n    s.get(0, by ground())\n}", "it takes blocks of memory, as `Slots::new` does. A program with a `main` gets memory from Linux for them, and an object file has none"),
    ("fn f(x, y: u64) → u64 { LONG }", "more than the 100 million steps that one proof may take"),
];
const IMPORTS: &str = "import std::word;\nimport native::native;\nimport native::forms;\n";

#[test]
fn a_function_without_code_is_refused_with_the_reason() {
    let at = Place::new("refused");
    let long = (0..200).map(|i| format!("(x * {i} + y)")).collect::<Vec<_>>().join(" ⊕ ");
    std::thread::scope(|scope| for (i, (source, why)) in REFUSED.iter().enumerate() {
        let (at, long) = (&at, &long);
        scope.spawn(move || {
            let (file, object) = (format!("f{i}.hthr"), format!("f{i}.o"));
            at.write(&file, &format!("{IMPORTS}{}\n", source.replace("LONG", long)));
            let (good, said) = at.heather(&["build", &file, "--export", "f", "--obj", &object]);
            // The first of all builds says before this that it checks the compiler.
            assert!(!good && said.lines().any(|line| line.starts_with(&format!("{file}: cannot compile f: "))) && said.contains(why), "{source}\n{said}");
            assert!(!at.0.join(object).exists());
        });
    });
}

/// The types of a function say which way it goes, and the output says which way
/// it went.
const PRINTS: &str = r#"import std::std;
import std::world::output;

fn greet<F: Send>(out: &mut F, loud: Bool) { let _ := out.send(if loud { b"HELLO\n" } else { b"hello\n" }); }

fn dots(out: &mut Output) { for _ in b"abc" { let _ := out.send(b"."); } }

fn main(errors: &mut Errors, out: &mut Output) → u8 {
    dots(&mut out);
    greet(&mut out, true);
    greet(&mut errors, false);
    match out.send(b"end\n") {
        Answer::did(n) => if n == 4 { BitVec::resize(n + 196, 8) } else { 2 },
        Answer::interrupted => 1,
        Answer::failed(why) => BitVec::resize(why.number, 8),
    }
}
"#;

#[test]
fn a_main_becomes_a_program_without_a_linker() {
    let at = Place::new("program");
    at.write("prints.hthr", PRINTS);
    let said = at.beside(&["build", "prints.hthr", "--proof", "proof.hthr"]);
    // The first build after a change of the compiler also says that it checks the compiler.
    assert!(said.contains("Proved: when Linux starts the program, ") && said.contains("\nwrote prints, proof.hthr\n"), "{said}");
    let start = |to: Stdio| Command::new(at.0.join("prints")).env_clear().stdout(to).stderr(Stdio::piped()).output().unwrap();
    let out = start(Stdio::piped());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(200), &b"...HELLO\nend\n"[..], &b"hello\n"[..]));
    // The answer of Linux decides, and here it says that there is no room.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(start(full.into()).status.code(), Some(28));
    // The proof is about these bytes, from the first instruction to the exit status.
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("theorem made: whole.Made(main, file)"), "{proof}");
    at.write("wrong.hthr", &proof.replacen("\\x7f\\x45", "\\x7f\\x46", 1));
    let (good, said) = at.heather(&["check", "wrong.hthr"]);
    assert!(!good, "{said}");
}

/// Parts of a buffer, and `send_all`, which is two loops.
const SENDS: &str = r#"import std::std;
import std::world::linux;
import std::world::output;

fn main(out: &mut Output, errors: &mut Errors) → u8 {
    let t := b"Hello\n";
    let n := errors.call(t);
    let _ := errors.call(t.drop((n - 3).toNat()));
    let _ := errors.call(t.drop((n - 5).toNat()).take((n - 5).toNat()));
    let _ := errors.call(t.drop((n + 1).toNat()));
    let _ := errors.call(t.take((n + 1).toNat()));
    match File::send_all(&mut out, b"TEXT") {
        Ok(_) => 0,
        Err(why) => BitVec::resize(why.number, 8),
    }
}
"#;

#[test]
fn a_text_is_sent_to_its_end_or_the_program_knows_why() {
    let at = Place::new("sends");
    let text: String = (0..60).map(|i| format!("line {i:02} of a longer text\n")).collect();
    at.write("sends.hthr", &SENDS.replace("TEXT", &text.replace('\n', "\\n")));
    at.beside(&["build", "sends.hthr"]);
    let out = Command::new(at.0.join("sends")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), text.as_bytes(), &b"Hello\nlo\neHello\n"[..]));
    // The file may have one block of 512 or 1024 bytes. So Linux takes a part of the text. The program asks it to
    // take the rest, and the answer to that is the error 27.
    let cut = Command::new("sh").current_dir(&at.0).args(["-c", "trap '' XFSZ; ulimit -f 1; exec ./sends > cut 2> /dev/null"]).status().unwrap();
    let there = at.read("cut");
    assert!(cut.code() == Some(27) && [512, 1024].contains(&there.len()) && text.starts_with(&there), "{cut} {}", there.len());
}

/// A small `cat`, with the page of the input. It ends with the number of what went wrong.
const PASSES: &str = r#"import std::std;
import std::world::input;
import std::world::linux;
import std::world::output;
import std::world::read;

fn pass<R: Read>(input: &mut R, out: &mut Output) → Result<Unit, Error> {
    for piece in &mut input {
        out.write(piece?)?;
    }
    Ok(())
}

fn main(errors: &mut Errors, input: &mut Input<File<StandardInput>>, out: &mut Output) → u8 {
    match pass(&mut input, &mut out) {
        Ok(_) => 0,
        Err(why) => {
            let _ := errors.write(b"it stopped\n");
            BitVec::resize(why.number, 8)
        },
    }
}
"#;

#[test]
fn a_program_reads_its_input_to_the_end() {
    let at = Place::new("reads");
    at.write("passes.hthr", PASSES);
    at.beside(&["build", "passes.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let start = |program: &str, input: Stdio| Command::new(at.0.join(program)).stdin(input).output().unwrap();
    // One byte, exactly a page, one more, and several pages.
    for size in [0, 1, 4096, 4097, 50_000] {
        let text: Vec<u8> = (0..size).map(|i: u32| (i * i % 251) as u8).collect();
        fs::write(at.0.join("text"), &text).unwrap();
        let out = start("passes", fs::File::open(at.0.join("text")).unwrap().into());
        assert!(out.status.code() == Some(0) && out.stdout == text && out.stderr.is_empty(), "{size}: {}", out.status);
    }
    // Linux can't read a directory like a file. That is the error 21.
    let out = start("passes", fs::File::open(&at.0).unwrap().into());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(21), &b""[..], &b"it stopped\n"[..]));
    // Nor is there room on this device. That is the error 28, and the loop is left.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("passes")).stdin(fs::File::open(at.0.join("text")).unwrap()).stdout(full).output().unwrap();
    assert_eq!((out.status.code(), &*out.stderr), (Some(28), &b"it stopped\n"[..]));
    // Pieces come as they are written, and not when there is a whole page.
    let slow = Command::new("sh").current_dir(&at.0).args(["-c", "(printf one; sleep 0.2; printf two) | ./passes"]).output().unwrap();
    assert_eq!((slow.status.code(), &*slow.stdout), (Some(0), &b"onetwo"[..]));
    // Any `R: Read` will do, and nothing else is needed.
    at.write("lines.hthr", "import std::std;\nimport std::word;\nimport std::world::read;\n\nfn main<R: Read>(input: &mut R) → u8 {\n    let mut n: u64 := 0;\n    for piece in &mut input {\n        match piece {\n            Ok(t) => { for b in t { if b = 10 { n := n + 1; } } },\n            Err(_) => {},\n        }\n    }\n    BitVec::resize(n, 8)\n}\n");
    at.beside(&["build", "lines.hthr"]);
    fs::write(at.0.join("text"), "a line\n".repeat(1234)).unwrap();
    assert_eq!(start("lines", fs::File::open(at.0.join("text")).unwrap().into()).status.code(), Some(1234 % 256));
}

/// Keeps how long each argument is and then the numbers that it reads, and prints all of them backwards.
const KEEPS: &str = r#"import std::std;
import std::word;
import std::world::error;
import std::world::text;
import std::world::read;
import std::world::input;
import std::world::linux;
import std::world::output;
import std::world::tell;
import std::memory::memory;
import std::memory::memory::growing;
import std::memory::vec::at;
import std::memory::examples::backwards;
import native::growing;
import native::examples::primes::on_linux;

fn main(args: List<Text>, input: &mut Input<File<StandardInput>>, memory: &mut Growing, out: &mut Output, errors: &mut Errors) → Result<u8, Error> {
    let mut all := VecAt::none;
    let mut n: u64 := 0;
    let mut enough := true;
    for a in args {
        if enough { enough := all.push(&mut memory, BitVec::ofNat(a.len())); }
    }
    keep_all(&mut all, &mut n, &mut memory, &mut enough, &mut input)?;
    if enough {
        say_all(all, memory, &mut out);
        Ok(0)
    } else { Ok(errors.out_of_memory()) }
}
"#;

/// Nobody says how much memory it may have. It asks Linux, and if there is no more, it says so.
#[test]
fn a_program_gets_its_memory_from_linux() {
    let at = Place::new("memory");
    at.write("keeps.hthr", KEEPS);
    at.beside(&["build", "keeps.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.Made(main, file)"));
    let backwards = |count: u32| (1..=count).rev().chain([0, 2, 1]).map(|n| format!("{n}\n")).collect::<String>();
    let run = |count: u32, limit: &str| {
        at.write("in", &(1..=count).map(|n| format!("{n}\n")).collect::<String>());
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./keeps a bc '' < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    // It keeps all of them, and nothing says how many there are.
    for count in [0, 1, 5, 40_000] { assert!(run(count, "") == (Some(0), backwards(count), String::new()), "{count}") }
    // With less and less room Linux refuses at some point. Then it says so.
    let (mut enough, mut refused) = (0, 0);
    for size in [240, 400, 800, 1600, 3200, 6400] {
        match run(40_000, &format!("ulimit -v {size};")) {
            (Some(0), out, errors) => { enough += 1; assert!(out == backwards(40_000) && errors.is_empty(), "{size}") }
            (Some(71), out, errors) => { refused += 1; assert_eq!((out.as_str(), errors.as_str()), ("", "out of memory\n"), "{size}") }
            other => panic!("{size}: {other:?}"),
        }
    }
    assert!(enough > 0 && refused > 0, "{enough} {refused}");
    // An input that breaks off is another ending. Linux can't read a directory like a file.
    let out = Command::new(at.0.join("keeps")).arg0("keeps").args(["a", "bc"]).stdin(fs::File::open(&at.0).unwrap()).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(1), &b""[..], &b"keeps: is a directory\n"[..]));
}

/// Fills bytes that lie packed in memory from Linux, and goes over them with routines for a list of bytes.
const RUNS: &str = r#"import std::std;
import std::word;
import std::world::error;
import std::world::text;
import std::world::output;
import std::world::tell;
import std::memory::memory;
import std::memory::memory::growing;
import native::growing;
import native::examples::primes::on_linux;
import native::examples::packed_run;

fn say(memory: Growing, out: &mut Output, b, n: u64) { out.number(BitVec::resize(one_by_one(memory, b, n), 64)); }

fn main(memory: &mut Growing, out: &mut Output, errors: &mut Errors) → u8 {
    let mut enough := true;
    for n in (70: u64) {
        match memory.take((n >> 3) + 2) {
            None => { enough := false; },
            Some(b) => {
                fill_block(&mut memory, b, n + 8);
                out.number(BitVec::resize(checked_block(memory, b, n), 64));
                say(memory, &mut out, b, n);
                keyed_block(&mut memory, b, n, 77);
                say(memory, &mut out, b, n);
                say(memory, &mut out, b, n + 8);
            },
        }
    }
    if enough { 0 } else { errors.out_of_memory() }
}
"#;

/// A routine for a list of bytes runs on a part of that memory: with vector registers, and also one that writes there.
#[test]
fn a_routine_for_bytes_works_on_packed_memory() {
    let at = Place::new("runs");
    at.write("runs.hthr", RUNS);
    at.beside(&["build", "runs.hthr"]);
    let out = Command::new(at.0.join("runs")).output().unwrap();
    // The bytes are `i * i + i / 8`.
    let check = |n: u64, key: u8, end: u64| (0..end).fold(0, |c, i| c ^ (i * i + i / 8) as u8 ^ if i < n { key } else { 0 });
    let right: String = (0..70).flat_map(|n| [check(n, 0, n), check(n, 0, n), check(n, 77, n), check(n, 77, n + 8)]).map(|c| format!("{c}\n")).collect();
    assert_eq!((out.status.code(), std::str::from_utf8(&out.stdout).unwrap()), (Some(0), &*right));
}

/// A program with a vector says nothing about memory, and gets it from Linux all the same.
#[test]
fn a_program_with_a_vector_gets_memory_by_itself() {
    let at = Place::new("vector");
    at.ok(&["build", &format!("{ROOT}/lib/native/examples/last_first.hthr"), "--out", "last_first", "--proof", "proof.hthr", "--profile", "build.json"]);
    // Its routines are small enough. Another try would take longer than all that a better choice could save.
    // Since its output waits in a page, there are two (issues/start-with-a-page-is-one-large-proof.md).
    let profile: serde_json::Value = serde_json::from_str(&at.read("build.json")).unwrap();
    let tries: u64 = profile["jobs"].as_array().unwrap().iter().flat_map(|job| job["phases"].as_array().unwrap()).filter(|p| p[0] == "open the library").map(|p| p[2].as_u64().unwrap()).sum();
    assert!(tries <= 2, "{tries}");
    let proof = at.read("proof.hthr");
    // It does what the source says, or Linux refused.
    for part in ["Ends_on(there.ks, there.at_,", "theorem made: whole.MadeSo(promise, file)"] { assert!(proof.contains(part), "{part}") }
    let run = |input: &str, limit: &str| {
        at.write("in", input);
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./last_first < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let lines = |ns: &mut dyn Iterator<Item = u32>| ns.map(|n| format!("{n}\n")).collect::<String>();
    for count in [0, 1, 4, 5, 40_000] { assert!(run(&lines(&mut (1..=count)), "") == (Some(0), lines(&mut (1..=count).rev()), String::new()), "{count}") }
    // The last line hasn't ended, so its number isn't there yet.
    assert_eq!(run("7\n8\n9", ""), (Some(0), "8\n7\n".into(), String::new()));
    let (mut enough, mut refused) = (0, 0);
    for size in [240, 400, 800, 1600, 3200, 6400] {
        match run(&lines(&mut (1..=40_000)), &format!("ulimit -v {size};")) {
            (Some(0), out, errors) => { enough += 1; assert!(out == lines(&mut (1..=40_000).rev()) && errors.is_empty(), "{size}") }
            (Some(71), out, errors) => { refused += 1; assert_eq!((out.as_str(), errors.as_str()), ("", "out of memory\n"), "{size}") }
            other => panic!("{size}: {other:?}"),
        }
    }
    assert!(enough > 0 && refused > 0, "{enough} {refused}");
    let out = Command::new(at.0.join("last_first")).stdin(fs::File::open(&at.0).unwrap()).output().unwrap();
    assert!(out.status.code() == Some(1) && out.stdout.is_empty() && String::from_utf8(out.stderr).unwrap().ends_with("/last_first: is a directory\n"));
}

/// What the programs below begin with.
const WITH_VECTOR: &str = "import std::word;\nimport std::num;\nimport std::memory::vec::room;\nimport std::world::error;\nimport std::world::input;\nimport std::world::linux;\nimport std::world::output;\nimport std::world::read;\nimport std::world::tell;\n\n";

/// A function returns a vector and another one gets it. `main` says no status, and there is one if memory runs out.
#[test]
fn a_program_with_only_an_output_can_run_out_of_memory() {
    let at = Place::new("squares");
    at.write("squares.hthr", &format!("{WITH_VECTOR}{}", r#"fn squares(n: u64) → RoomVec<u64> {
    let mut all := RoomVec::new<u64>();
    for i in n { all.push(i * i); }
    all
}

fn say(all: RoomVec<u64>, out: &mut Output) {
    for i in all.len {
        let _ := write_number(&mut out, all[i]);
        let _ := out.write(b"\n");
    }
}

fn main(out: &mut Output) { say(squares(5), &mut out); }
"#));
    at.beside(&["build", "squares.hthr", "--proof", "proof.hthr"]);
    // Its proof has the promise in the words of the source.
    assert!(at.read("proof.hthr").contains("AllOrOutOfMemory("));
    let run = |limit: &str| {
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./squares")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    assert_eq!(run(""), (Some(0), "0\n1\n4\n9\n16\n".into(), String::new()));
    // With the least that Linux needs to start it, there is nothing left for the program. How much that is depends on its size.
    let least = (100..1000).step_by(4).map(|limit| run(&format!("ulimit -v {limit};"))).find(|out| out.0.is_some());
    assert_eq!(least.unwrap(), (Some(71), String::new(), "out of memory\n".into()));
}

/// Where the arguments lie could matter for whether the memory is enough, so the promise is about any place.
#[test]
fn a_program_with_a_vector_takes_arguments() {
    let at = Place::new("arguments-vector");
    at.write("bytes.hthr", &format!("{WITH_VECTOR}{}", r#"fn add(all: &mut RoomVec<u64>, a: List<u8>) {
    for b in a { all.push(BitVec::resize(b, 64)); }
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut all := RoomVec::new<u64>();
    for a in args { add(&mut all, a); }
    for i in all.len {
        write_number(&mut out, all[i])?;
        out.write(b" ")?;
    }
    Ok(())
}
"#));
    at.beside(&["build", "bytes.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.MadeSo(promise, file)"));
    let out = Command::new(at.0.join("bytes")).args(["ab", "", "c"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"97 98 99 "[..], &b""[..]));
}

/// A place in memory has one owner. Who changes a vector and the one from before gets two, each with its own items.
#[test]
fn a_vector_that_is_changed_twice_becomes_two() {
    let at = Place::new("owners");
    at.write("again.hthr", &format!("{WITH_VECTOR}{}", r#"fn last(v: RoomVec<u64>) → u64 { if some: 0 < v.len { v[v.len - 1] } else { 0 } }

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut all := RoomVec::new<u64>();
    for a in args { all.push(1); }
    let mut old := all;
    all.push(5);
    old.push(6);
    write_number(&mut out, last(all) * 10 + last(old))
}
"#));
    at.beside(&["build", "again.hthr"]);
    let out = Command::new(at.0.join("again")).args(["a", "b"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"56"[..], &b""[..]));
}

/// The blocks of each width have routines of their own in the memory, and a program gets those that it uses.
#[test]
fn vectors_of_bytes_and_other_small_words_get_memory() {
    let at = Place::new("small-items");
    at.write("small.hthr", &format!("{WITH_VECTOR}{}", r#"fn bytes(args: List<List<u8>>) → RoomVec<u8> {
    let mut all := RoomVec::new<u8>();
    for a in args {
        for b in a { all.push(b); }
    }
    all
}

// The last one first.
fn sums(all: RoomVec<u8>) → RoomVec<u16> {
    let mut sums := RoomVec::new<u16>();
    let mut sum: u16 := 0;
    for i in all.len {
        sum := sum * 7 + all[all.len - 1 - i].resize(16);
        sums.push(sum);
    }
    sums
}

fn twice(all: RoomVec<u16>) → RoomVec<u32> {
    let mut wide := RoomVec::new<u32>();
    for i in all.len { wide.push(all[i].resize(32) * 65537); }
    wide
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let wide := twice(sums(bytes(args)));
    for i in wide.len {
        write_number(&mut out, wide[i].resize(64))?;
        out.write(b" ")?;
    }
    Ok(())
}
"#));
    at.beside(&["build", "small.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("Uses { use8: true, use16: true, use32: true }"));
    let expected = |args: &[&str]| {
        let sums = args.concat().bytes().rev().scan(0u16, |sum, b| { *sum = sum.wrapping_mul(7).wrapping_add(b.into()); Some(*sum) }).collect::<Vec<_>>();
        sums.iter().map(|&s| format!("{} ", u32::from(s) * 65537)).collect::<String>()
    };
    let many = "0123456789".repeat(5000);
    for args in [&["abc", "", "de f"][..], &[], &[&many, &many]] {
        let out = Command::new(at.0.join("small")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), expected(args).as_bytes(), &b""[..]));
    }
}

/// The same with the vector of the library, whose items are a list. It is compiled as a `RawVec`, and the promise is about this
/// `main`. The proof says so by itself.
#[test]
fn a_program_with_vec_is_compiled_with_room() {
    let at = Place::new("vec");
    at.write("sorted.hthr", &format!("{}{}", WITH_VECTOR.replace("vec::room;", "vec;"), r#"// The even and the odd numbers of the lines, each in a vector of a struct.
struct Sorted { even: Vec<u64>, odd: Vec<u64>, sum: u64 }

fn Sorted::add(self: &mut Sorted, n: u64) {
    if n & 1 = 0 { self.even.push(n); } else { self.odd.push(n); }
    self.sum := self.sum + n;
}

fn all<W: Write>(v: Vec<u64>, out: &mut W) → Result<Unit, Error> {
    for i in v.len() {
        write_number(&mut out, v[i])?;
        out.write(b" ")?;
    }
    out.write(b"\n")
}

fn main(input: &mut Input<File<StandardInput>>, out: &mut Output) → Result<Unit, Error> {
    let mut s := Sorted { even: Vec::new<u64>(), odd: Vec::new<u64>(), sum: 0 };
    let mut now: u64 := 0;
    for piece in &mut input {
        for b in piece? {
            if b = 10 { s.add(now); now := 0; } else { now := now * 10 + (b - 48).resize(64); }
        }
    }
    all(s.even, &mut out)?;
    all(s.odd, &mut out)?;
    write_number(&mut out, s.sum)?;
    out.write(b"\n")
}
"#));
    at.beside(&["build", "sorted.hthr", "--proof", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    for part in ["namespace with_room {", "even: RawVec<u64>, odd: RawVec<u64>", "∨ Native::Owning::InHeap::Too_large(old, words, o)", "(by through: ", "theorem made: whole.MadeSo(promise, file)"] { assert!(proof.contains(part), "{part}") }
    assert!(!proof.contains("import with_room"));
    at.beside(&["check", "--deny-axioms", "proof.hthr"]);
    let run = |input: &str, limit: &str| {
        at.write("in", input);
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./sorted < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let expected = |count: u64| {
        let all = |rest: u64| (1..=count).filter(|n| n % 2 == rest).map(|n| format!("{n} ")).collect::<String>();
        format!("{}\n{}\n{}\n", all(0), all(1), count * (count + 1) / 2)
    };
    let lines = |count: u64| (1..=count).map(|n| format!("{n}\n")).collect::<String>();
    for count in [0, 1, 9, 40_000] { assert!(run(&lines(count), "") == (Some(0), expected(count), String::new()), "{count}") }
    assert_eq!(run(&lines(40_000), "ulimit -v 400;"), (Some(71), String::new(), "out of memory\n".into()));
}

/// Nothing is said about `RawVec` to someone who wrote `Vec`.
#[test]
fn what_is_wrong_with_a_vec_is_said_of_a_vec() {
    let at = Place::new("vec-refused");
    for (body, why) in [("BitVec::ofNat(v.itms.len())", "error: unknown field or method `itms` on `Vec`"), ("BitVec::ofNat(v.items.len())", "Its `items`, the list of what is in it, are for proofs")] {
        at.write("items.hthr", &format!("{}fn sum(v: Vec<u64>) → u64 {{ {body} }}\n\nfn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {{\n    let mut v := Vec::new<u64>();\n    for a in args {{ v.push(1); }}\n    write_number(&mut out, sum(v))\n}}\n", WITH_VECTOR.replace("vec::room;", "vec;")));
        let (good, said) = at.heather(&["build", "items.hthr"]);
        assert!(!good && said.contains(why) && !said.contains("RawVec"), "{said}");
    }
}

/// Importing vectors asks for nothing.
#[test]
fn a_program_that_imports_vectors_and_has_none_is_as_any_other() {
    let at = Place::new("no-vector");
    at.write("counts.hthr", &format!("{WITH_VECTOR}{}", r#"fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut n: u64 := 0;
    for _ in args { n := n + 1; }
    write_number(&mut out, n)
}
"#));
    at.beside(&["build", "counts.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.Made(main, file)"));
    let out = Command::new(at.0.join("counts")).args(["a", "b"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"2"[..], &b""[..]));
}

/// Three files by their names, of which one isn't there. The disk has one page, so one of them is open at a time.
const SHOWS: &str = r#"import std::std;
import std::world::disk;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;

fn print_file<R: Read, D: Files<R>>(disk: &mut D, name: Text, out: &mut Output) → Result<Unit, CopyError> {
    let mut file := disk.open(name).map_err(CopyError::reading)?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    copied
}

fn main(out: &mut Output, disk: &mut StandardDisk, errors: &mut Errors) → u8 {
    let mut status: u8 := 0;
    for i in (3: u64) {
        let name := if i = 0 { b"roses" } else { if i = 1 { b"lilies" } else { b"violets" } };
        match print_file(&mut disk, name, &mut out) {
            Ok(_) => {},
            Err(CopyError::reading(why)) => {
                let _ := errors.write(b"no ");
                let _ := errors.write(name);
                let _ := errors.write(b"\n");
                status := BitVec::resize(why.number, 8);
            },
            Err(CopyError::writing(_)) => {
                return 1;
            },
        }
    }
    status
}
"#;

#[test]
fn a_program_shows_files_by_their_names() {
    let at = Place::new("shows");
    at.write("shows.hthr", SHOWS);
    at.beside(&["build", "shows.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let roses: String = (0..2000).map(|i| format!("rose {i}\n")).collect();
    at.write("roses", &roses);
    at.write("violets", "Violets are blue.\n");
    let start = |to: Stdio| Command::new(at.0.join("shows")).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
    let out = start(Stdio::piped());
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stdout), &*out.stderr), (Some(2), format!("{roses}Violets are blue.\n").into(), &b"no lilies\n"[..]));
    // A directory can be opened, and not read.
    fs::create_dir(at.0.join("lilies")).unwrap();
    assert_eq!(start(Stdio::piped()).status.code(), Some(21));
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(start(full.into()).status.code(), Some(1));

    // One that isn't closed, and two at once.
    let start = &SHOWS[..SHOWS.find("fn print_file").unwrap()];
    for (second, closes) in [("0", ""), ("match disk.open(b\"roses\") { Ok(_) => 0, Err(_) => 7 }", "disk.close(file);")] {
        at.write("open.hthr", &format!("{start}fn main(out: &mut Output, disk: &mut StandardDisk) → u8 {{
    match disk.open(b\"violets\") {{
        Ok(opened) => {{
            let mut file := opened;
            let second: u8 := {second};
            let _ := copy(&mut file, &mut out);
            {closes}
            second
        }},
        Err(_) => 1,
    }}
}}\n"));
        let (good, said) = at.heather(&["build", "open.hthr"]);
        assert!(!good && said.contains("Are two files open at once, or is one not closed?"), "{said}");
    }
}

/// Prints each argument on a line of its own.
const SAYS: &str = r#"import std::std;
import std::world::error;
import std::world::output;
import std::world::text;

fn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {
    for a in args {
        out.write(a)?;
        out.write(b"\n")?;
    }
    Ok(())
}
"#;

#[test]
fn a_program_takes_its_arguments_apart() {
    let at = Place::new("apart");
    at.write("copies.hthr", "import std::std;
import std::world::error;
import std::world::output;
import std::world::text;

fn main(args: List<Text>, out: &mut Output) → Result<u8, Error> {
    match args {
        [from, to] => {
            out.write(from)?;
            out.write(b\" to \")?;
            out.write(to)?;
            Ok(0)
        },
        [name] => {
            out.write(name)?;
            Ok(1)
        },
        _ => Ok(2),
    }
}
");
    at.beside(&["build", "copies.hthr"]);
    for (args, status, said) in [(&["a", "bc"][..], 0, "a to bc"), (&["", ""], 0, " to "), (&["a"], 1, "a"), (&[], 2, ""), (&["a", "b", "c"], 2, "")] {
        let out = Command::new(at.0.join("copies")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(status), said), "{args:?}");
    }
    // The rest can be gone through, as a pattern names it or as `drop` gives it.
    at.write("rest.hthr", "import std::world;

fn main<O: Write>(args: List<Text>, out: &mut O) → Result<u8, Error> {
    match args {
        [word, ..names] => {
            for name in names {
                out.write(word)?;
                out.write(name)?;
            }
            for name in args.drop(2) { out.write(name)?; }
            Ok(0)
        },
        _ => Ok(2),
    }
}
");
    at.beside(&["build", "rest.hthr"]);
    for (args, status, said) in [(&["-", "a", "bc", ""][..], 0, "-a-bc-bc"), (&["-", "a"], 0, "-a"), (&["-"], 0, ""), (&[], 2, "")] {
        let out = Command::new(at.0.join("rest")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(status), said), "{args:?}");
    }
}

#[test]
fn a_program_gets_its_arguments() {
    let at = Place::new("arguments");
    at.write("says.hthr", SAYS);
    at.beside(&["build", "says.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let long = "x".repeat(100_000);
    let many: Vec<_> = (0..3000).map(|i| i.to_string()).collect();
    // The texts lie in any order for the program, and nobody says where the last one ends.
    let cases: [&[&str]; 5] = [&[], &["a", "bc", "", "three words", "\u{e4}\n", ""], &["", "", ""], &[&long, "short"], &many.iter().map(String::as_str).collect::<Vec<_>>()];
    for args in cases {
        for clear in [false, true] {
            let mut says = Command::new(at.0.join("says"));
            if clear { says.env_clear(); }
            let out = says.args(args).output().unwrap();
            assert!(out.status.success() && out.stdout == args.iter().map(|a| format!("{a}\n")).collect::<String>().into_bytes(), "{} arguments: {}", args.len(), out.status);
        }
    }
    // One line about a full disk, and not one for each argument: after the first trouble nothing more is written.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("says")).args(["a", "b"]).stdout(full).output().unwrap();
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(1), format!("{}: no space left\n", at.0.join("says").display()).into()));
    // With all else that a program can get, in another order, and for any types. Its own memory comes first in the call then.
    let imports = SAYS.split("fn main").next().unwrap().trim_end();
    at.write("all.hthr", &format!("{imports}
import std::world::read;
import std::world::copy;
import std::world::write;

fn main<R: Read, O: Write, E: Write>(errors: &mut E, input: &mut R, args: List<Text>, out: &mut O) → u8 {{
    for a in args {{ let _ := errors.write(a); }}
    let _ := copy(&mut input, &mut out);
    BitVec::ofNat(args.len())
}}
"));
    at.beside(&["build", "all.hthr"]);
    at.write("text", "from the input\n");
    let out = Command::new(at.0.join("all")).args(["one", "two"]).stdin(fs::File::open(at.0.join("text")).unwrap()).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(2), &b"from the input\n"[..], &b"onetwo"[..]));
}

/// An `Err` that `main` returns is a line on the errors, and the status 1.
#[test]
fn a_program_says_what_went_wrong() {
    let at = Place::new("fails");
    let imports = "import std::std;\nimport std::word;\nimport std::world::error;\nimport std::world::output;\nimport std::world::text;\n\n";
    at.write("says.hthr", &format!("{imports}fn main(out: &mut Output) → Result<Unit, Error> {{ out.write(b\"Hello!\\n\") }}\n"));
    at.beside(&["build", "says.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let says = |out: Stdio| Command::new(at.0.join("says")).stdout(out).output().unwrap();
    let out = says(Stdio::piped());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"Hello!\n"[..], &b""[..]));
    let out = says(fs::OpenOptions::new().write(true).open("/dev/full").unwrap().into());
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(1), format!("{}: no space left\n", at.0.join("says").display()).into()));
    // The number of an error can be any word, and it is written without zeros in front. Here `main` has a status and `errors` too.
    at.write("numbers.hthr", &format!("{imports}fn main(args: List<Text>, errors: &mut Errors) → Result<u8, Error> {{
    let mut n: u64 := 0;
    for a in args {{ n := n * 10 + (BitVec::ofNat(a.len()): u64); }}
    if n = 7 {{ Ok(7) }} else {{ Err(Error {{ number: n - 1 }}) }}
}}\n"));
    at.beside(&["build", "numbers.hthr"]);
    for (lengths, status, line) in [(&[7][..], 7, ""), (&[], 1, "error 18446744073709551615\n"), (&[1], 1, "impossible answer\n"), (&[3], 1, "no such file\n"), (&[8], 1, "error 7\n"), (&[1, 0, 0, 2], 1, "error 1001\n")] {
        let out = Command::new(at.0.join("numbers")).arg0("numbers").args(lengths.iter().map(|&n| "x".repeat(n))).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(status), &*(if line.is_empty() { String::new() } else { format!("numbers: {line}") })));
    }
}

#[test]
fn a_program_chooses_its_status_for_an_error() {
    let at = Place::new("failed");
    let says = "import std::std;\nimport std::word;\nimport std::world::error;\nimport std::world::output;\nimport std::world::text;\n
fn main(out: &mut Output) → Result<Unit, Error> { out.write(b\"Hello!\\n\") }\n\n";
    // What a program has under `main::` for itself is its own matter.
    at.write("says.hthr", &format!("{says}namespace main {{\n    fn failed() → u8 {{ 2 }}\n\n    fn twice(n: u8) → u8 {{ n + n }}\n\n    fn greeting() → Text {{ b\"Hello!\" }}\n}}\n"));
    at.beside(&["build", "says.hthr"]);
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("says")).arg0("says").stdout(full).output().unwrap();
    assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(2), "says: no space left\n"));
    for (more, why) in [
        ("fn main::fialed() → u8 { 2 }", "nothing asks for `main::fialed`\nThe exit status for an `Err` is 1, or what `fn main::failed() → u8` gives"),
        ("fn main::failed() → u64 { 2 }", "`main::failed` takes nothing and gives a `u8`"),
    ] {
        at.write("other.hthr", &format!("{says}{more}\n"));
        let (good, said) = at.heather(&["build", "other.hthr"]);
        assert!(!good && said.contains(why), "{said}");
    }
}

/// What a program writes waits in a page, and at the end the rest goes out. A socket for messages gets one for each call of
/// Linux.
#[test]
fn the_output_of_a_program_waits_in_a_page() {
    let at = Place::new("paged");
    at.write("marks.hthr", r#"import std::world;

// Each piece of the input with a mark behind it, then the arguments, and how many bytes there were.
fn main(args: List<Text>, input: &mut impl Read, out: &mut impl Write) → Result<Unit, Error> {
    let mut n: u64 := 0;
    for piece in &mut input {
        let t := piece?;
        n := n + BitVec::ofNat(t.len());
        out.write(t)?;
        out.write(b"|")?;
    }
    for a in args { out.write(f"{a}\n")?; }
    out.write(f"{n} bytes\n")
}
"#);
    at.write("hello.hthr", "import std::world;\n\nfn main<W: Write>(out: &mut W) { let _ := out.write(b\"Hello!\\n\"); }\n");
    at.beside(&["build", "marks.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    at.beside(&["build", "hello.hthr"]);
    // Here nothing comes from outside. The kernel could run it to see what it gives, and that would take too long.
    at.write("many.hthr", r#"import std::world;

fn main(out: &mut impl Write) → Result<Unit, Error> {
    let mut i: u64 := 0;
    while i < 3000 {
        out.write(b"Hello!\n")?;
        i := i + 1;
    }
    Ok(())
}
"#);
    at.beside(&["build", "many.hthr"]);
    let out = Command::new(at.0.join("many")).output().unwrap();
    assert_eq!((out.status.code(), out.stdout), (Some(0), b"Hello!\n".repeat(3000)));
    at.write("roses", &"a rose is a rose\n".repeat(9000));
    let marks = |to: Stdio| {
        let mut run = Command::new(at.0.join("marks"));
        run.arg0("marks").args(["one", "", "two"]).stdin(fs::File::open(at.0.join("roses")).unwrap()).stdout(to).stderr(Stdio::piped());
        run
    };
    let (here, there) = UnixDatagram::pair().unwrap();
    here.set_read_timeout(Some(std::time::Duration::from_secs(60))).unwrap();
    let mut child = marks(OwnedFd::from(there).into()).spawn().unwrap();
    let text = fs::read(at.0.join("roses")).unwrap();
    let whole = [text.chunks(1 << 16).flat_map(|piece| [piece, b"|"].concat()).collect(), b"one\n\ntwo\n153000 bytes\n".to_vec()].concat();
    let mut sent: Vec<Vec<u8>> = Vec::new();
    while sent.concat().len() < whole.len() {
        let mut message = vec![0; 2 * 4096];
        let size = here.recv(&mut message).unwrap();
        sent.push(message[..size].to_vec());
    }
    assert!(child.wait().unwrap().success());
    assert_eq!(sent, whole.chunks(4096).map(<[u8]>::to_vec).collect::<Vec<_>>());
    // Trouble with what waited is told, also if `main` doesn't look at it.
    let full = || fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    for mut run in [marks(full().into()), { let mut run = Command::new(at.0.join("hello")); run.arg0("marks").stdout(full()); run }] {
        let out = run.output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(1), "marks: no space left\n"));
    }
    let out = Command::new(at.0.join("hello")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout), (Some(0), &b"Hello!\n"[..]));
}

/// The example as it stands, with its theorems.
#[test]
fn a_program_finds_the_lines_with_a_word() {
    let at = Place::new("hgrep");
    at.write("hgrep.hthr", &fs::read_to_string(format!("{ROOT}/examples/world/hgrep.hthr")).unwrap());
    at.beside(&["build", "hgrep.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let hgrep = |args: &[&str], to: Stdio| {
        let out = Command::new(at.0.join("hgrep")).arg0("hgrep").args(args).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
        (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let found = |word: &str, text: &str| {
        at.write("text", text);
        hgrep(&[word, "text"], Stdio::piped())
    };
    // The lines of many pages. Their lengths go through all from 0 to 200, so that a page ends at each place of a line.
    let lines: Vec<String> = (0..5000).map(|i| format!("{}{}{}\n", "-".repeat(i * 7 % 201), if i % 3 == 0 { "rose" } else { "ros" }, i)).collect();
    let roses: String = lines.iter().filter(|l| l.contains("rose")).cloned().collect();
    assert_eq!(found("rose", &lines.concat()), (0, roses, String::new()));
    assert_eq!(found("rose1", "a rose\n"), (1, String::new(), String::new()));
    assert_eq!(found("rose", ""), (1, String::new(), String::new()));
    // The last line needs no newline and gets one, and each line has the empty word.
    assert_eq!(found("rose", "is\na rose"), (0, "a rose\n".into(), String::new()));
    assert_eq!(found("", "\n\nis"), (0, "\n\nis\n".into(), String::new()));
    // A line may have 16 MiB with its newline, and no more. It is read in many parts.
    let line = |size: usize| format!("rose\n{}rose\n", "-".repeat(size - 5));
    for size in [4096, 4097, (1 << 16) + 1, 1 << 24] {
        let (status, lines, said) = found("rose", &line(size));
        assert!(status == 0 && lines == line(size) && said.is_empty(), "{size}: {status} {said}");
    }
    assert_eq!(found("rose", &line((1 << 24) + 1)), (2, "rose\n".into(), "hgrep: text: line too long\n".into()));
    // Of several files each line says where it is from. One that isn't there doesn't stop it.
    at.write("one", "a rose\nis\n");
    at.write("two", "no rose");
    let several = |names: &[&str]| hgrep(&[&["rose"], names].concat(), Stdio::piped());
    assert_eq!(several(&["one", "two", "one"]), (0, "one:a rose\ntwo:no rose\none:a rose\n".into(), String::new()));
    assert_eq!(several(&["one", "lilies", "two"]), (2, "one:a rose\ntwo:no rose\n".into(), "hgrep: lilies: no such file\n".into()));
    assert_eq!(hgrep(&["rose", "lilies"], Stdio::piped()), (2, String::new(), "hgrep: lilies: no such file\n".into()));
    assert_eq!(hgrep(&["rose"], Stdio::piped()), (2, String::new(), "usage: hgrep WORD FILE...\n".into()));
    at.write("text", "a rose\n");
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(hgrep(&["rose", "text"], full.into()), (2, String::new(), "hgrep: no space left\n".into()));
}

/// `cat a b c`, with nothing in it about machine code, and for any disk and outputs.
const CAT: &str = r#"import std::std;
import std::world::disk;
import std::world::error;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;
import std::world::tell;
import std::world::text;
import std::world::write;

fn print_file<R: Read, D: Files<R>, O: Write>(disk: &mut D, name: Text, out: &mut O) → Result<Unit, CopyError> {
    let mut file := disk.open(name).map_err(CopyError::reading)?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    copied
}

fn complain<E: Write>(errors: &mut E, name: Text, why: Error) → Result<Unit, Error> {
    errors.write(b"cat: ")?;
    errors.write(name)?;
    errors.write(b": ")?;
    write_error(&mut errors, why)?;
    errors.write(b"\n")
}

fn main<R: Read, D: Files<R>, O: Write, E: Write>(args: List<Text>, out: &mut O, errors: &mut E, disk: &mut D) → Result<u8, Error> {
    let mut status: u8 := 0;
    for name in args {
        match print_file(&mut disk, name, &mut out) {
            Ok(_) => {},
            Err(CopyError::reading(why)) => {
                complain(&mut errors, name, why)?;
                status := 1;
            },
            Err(CopyError::writing(why)) => {
                return Err(why);
            },
        }
    }
    Ok(status)
}
"#;

#[test]
fn a_program_gets_arguments_and_opens_the_files_with_these_names() {
    let at = Place::new("cat");
    at.write("cat.hthr", CAT);
    at.beside(&["build", "cat.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let roses: String = (0..2000).map(|i| format!("rose {i}\n")).collect();
    at.write("roses", &roses);
    at.write("violets", "Violets are blue.\n");
    let cat = |names: &[&str], to: Stdio| {
        let out = Command::new(at.0.join("cat")).arg0("cat").args(names).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
        (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    assert_eq!(cat(&[], Stdio::piped()), (0, String::new(), String::new()));
    assert_eq!(cat(&["roses", "violets", "roses"], Stdio::piped()), (0, format!("{roses}Violets are blue.\n{roses}"), String::new()));
    // One that can't be read doesn't stop it.
    assert_eq!(cat(&["lilies", ".", "violets"], Stdio::piped()), (1, "Violets are blue.\n".into(), "cat: lilies: no such file\ncat: .: is a directory\n".into()));
    // If the output takes no more, there is no use in going on. It is seen when a page is full, or at the end.
    let full = || Stdio::from(fs::OpenOptions::new().write(true).open("/dev/full").unwrap());
    assert_eq!(cat(&["roses", "lilies"], full()), (1, String::new(), "cat: no space left\n".into()));
    assert_eq!(cat(&["violets", "lilies"], full()), (1, String::new(), "cat: lilies: no such file\ncat: no space left\n".into()));
}

/// A name that no `import` takes.
#[test]
fn a_file_can_be_called_like_a_word_of_the_language() {
    let at = Place::new("names");
    for name in ["by", "match", "two words"] {
        at.write(&format!("{name}.hthr"), "import std::word;\nfn main() → u8 { 7 }\n");
        at.beside(&["build", &format!("{name}.hthr")]);
        assert_eq!(Command::new(at.0.join(name)).status().unwrap().code(), Some(7));
    }
    let (good, said) = at.heather(&["build", "by.hthr", "--proof", "p.hthr"]);
    assert!(!good && said.contains("it needs a name that `import` takes"), "{said}");
}

#[test]
fn a_main_that_no_program_can_start_is_refused_with_the_reason() {
    let at = Place::new("mains");
    let again = "fn again(out: &mut Output, n: u64) → Unit decreases n.toNat() { if n = 0 { () } else { let _ := out.send(b\".\"); again(&mut out, n - 1) } }\nfn again::native → Native(again) { by read }\nregister native again::native;\n";
    for (before, main, args, why) in [
        ("", "fn main(n: u64) {}", &[][..], "a program has nothing to pass for `n: u64`. It has `args: List<Text>`, and it can lend `input: &mut Input<File<StandardInput>>`, `disk: &mut StandardDisk`, `out: &mut Output`, `errors: &mut Errors` and `memory: &mut Growing`"),
        ("", "fn main(a: &mut Output, b: &mut Output) { let _ := a.send(b\"a\"); }", &[], "it takes `&mut Output` twice"),
        ("import std::world::text;\n", "fn main(a: List<Text>, b: List<Text>) {}", &[], "it takes a `List<Text>` twice"),
        ("import std::world::read;\n", "fn main<R: Read>(a: &mut R, b: &mut R) { let _ := a.next(); }", &[], "it takes `&mut Input<File<StandardInput>>` twice"),
        ("", "fn main() → u64 { 42 }", &[], "it returns `u64`. A program can return its exit status, a `u8`, or a `Result<Unit, Error>` or `Result<u8, Error>`"),
        (again, "fn main(out: &mut Output) { again(&mut out, 5) }", &[], "it calls itself, or a function that it calls does. So no number says how much stack is enough"),
        ("", "fn other(n: u64) → u64 { n }", &[], "f.hthr has no `fn main`"),
        // Not that there is no `main`.
        ("", "fn main() → u8 { 42 as u8 }", &[], "expected"),
        ("", "fn main() {}", &["--obj", "f.o"], "--obj is for an object file, and no function is exported"),
        ("", "fn f(n: u64) → u64 { n }", &["--export", "f", "--out", "f"], "--out is for a program"),
        ("", "fn f(out: &mut Output) { let _ := out.send(b\"a\"); }", &["--export", "f", "--obj", "f.o"], "only a program can lend it `out: &mut Output`"),
        ("", "fn main() {}", &["--out", "f.hthr"], "overwrite"),
    ] {
        at.write("f.hthr", &format!("{IMPORTS}import std::std;\nimport std::world::output;\nimport native::native::{{ Native }};\nimport native::lent;\n{before}{main}\n"));
        let (good, said) = at.heather(&[&["build", "f.hthr"], args].concat());
        assert!(!good && said.contains(why), "{main}\n{said}");
    }
}

#[test]
fn wrong_requests_are_refused() {
    let at = Place::new("requests");
    let source = format!("{IMPORTS}fn more(n: Nat) → Nat {{ Succ(n) }}\nfn inc(x: u8) → u8 {{ x + 1 }}\nfn double(x: u8) → u8 {{ x + x }}\nspec fn next(x: u8) → u8 {{ x + 1 }}\nfn calls(x: u8) → u8 {{ next(x) }}\nfn unused(xs: List<Nat>, x: u8) → u8 {{ x }}\nfn assumes(x: u8, h: 1 < 2) → u8 {{ x }}\nfn small(x: u8, h: next(x) < 9) → u8 {{ x }}\n");
    at.write("axiom.hthr", &format!("{IMPORTS}axiom trusted: Nat;\nfn inc(x: u8) → u8 {{ x + 1 }}\n"));
    at.write("f.hthr", &source);
    at.write("f.o", "saved");
    for (args, why) in [
        (&["--export", "more", "--obj", "f.o"][..], "Use a word, such as `u64`"),
        (&["--export", "next", "--obj", "f.o"], "cannot compile next: `read` can't make code for `next`: it is a `spec fn`, which is only for proofs"),
        (&["--export", "calls", "--obj", "f.o"], "cannot compile calls: `read` can't make code for `next`: it is a `spec fn`, which is only for proofs"),
        (&["--export", "unused", "--obj", "f.o"], "a call can't pass `xs: List<Nat>`, and it says nothing about the other arguments"),
        (&["--export", "assumes", "--obj", "f.o"], "a call can't pass `h: 1 < 2`, and it says nothing about the other arguments"),
        (&["--export", "double", "--obj", "f.o"], "C has another meaning for this name"),
        (&["--export", "ince", "--obj", "f.o"], "Did you mean `inc`?"),
        (&["--export", "inc", "--obj", "f.o", "--header", "f.o"], "distinct"),
        (&["--export", "inc", "--obj", "f.hthr"], "overwrite"),
    ] {
        let (good, said) = at.heather(&[&["build", "f.hthr"], args].concat());
        assert!(!good && said.contains(why), "{args:?}\n{said}");
    }
    let (good, said) = at.heather(&["build", "axiom.hthr", "--export", "inc", "--obj", "f.o"]);
    assert!(!good && said.contains("axiom.hthr has the axiom `trusted`"), "{said}");
    // It shows every error, and counts no file that isn't there.
    at.write("wrong.hthr", &format!("{IMPORTS}fn inc(x: u8) → u8 {{ true }}\nfn dec(x: u8) → u8 {{ false }}\n"));
    let (good, said) = at.heather(&["build", "wrong.hthr", "--export", "inc", "--obj", "f.o"]);
    assert!(!good && said.matches(": error: ").count() == 2 && said.trim_end().ends_with("\n2 errors in 1 file"), "{said}");
    // A precondition may mention a `spec fn`.
    let (good, said) = at.heather(&["build", "f.hthr", "--export", "small", "--obj", "small.o"]);
    assert!(good, "{said}");
    // Whatever goes wrong, the files that are there stay.
    assert_eq!((at.read("f.hthr"), at.read("f.o")), (source, "saved".into()));
}
