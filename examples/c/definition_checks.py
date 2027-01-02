"""Check whole definitions, including refusals where the edit still parses."""

from definitions import EXTREMUM, IMPORTS, PREFIX, TYPING, certificate, certificate_pair, semantic
from field_checks import refuses
from k1 import check
from rapid import slice_proof


def exercise(tmp):
    original = b"static inline size_t f(size_t x, size_t y){ if (x < y) return x; else return y; }"
    edited = b"inline static size_t f(size_t x, size_t y) { return x < y ? x : y; }"
    pair, _ = certificate_pair(original, edited)
    samples = [
        (b"size_t count(const uint8_t *s, size_t n){size_t i=0; while(i<n && s[i]!=0) i++; return i;}", []),
        (b"unsigned sum(const unsigned *xs, size_t n){ unsigned s=0;for(size_t i=0;i<n;i++)s+=xs[i];return s;}", []),
        (b"T caller(void){T i=start(),j=step(i,i); return (T)j;}", [(b"T", 32)]),
        (b"static unsigned int f(){return 0;}", []),
        (b"unsigned f(unsigned n){for(unsigned i=0;i<n;i++) if(i==n) return i;return n;}", []),
        (b"unsigned f(unsigned n){if(n!=0) {if(n<2) return 1;} else return 2; return n;}", []),
        (b"size_t f(size_t n) {size_t k = 0; k = step(n, k); return k;}", []),
        (b"unsigned f(unsigned n){size_t i=0;while(i<n){xs[i]=i;i++;} return n;}", []),
    ]
    for attr in (b"default", b"hidden", b"internal", b"protected"):
        samples.append((b'unsigned __attribute__((visibility("' + attr + b'"))) f(void){return 0;}', []))
    minimum = b"uint32_t less(uint32_t a, uint32_t b) { if (a < b) return a; return b; }"
    swapped = b"static unsigned less(unsigned x, unsigned y) { return y >= x ? x : y; }"
    pair_result, _, root = semantic([minimum, swapped], [], "minimum", prefix="Result")
    pair_result = pair_result.removeprefix(IMPORTS + TYPING + EXTREMUM)
    pieces, roots = [TYPING + EXTREMUM + pair, pair_result], [f"{PREFIX}::Change::elaboration"]
    roots.append(f"{PREFIX}::{root}")
    guarded = b"uint32_t less(uint32_t a,uint32_t b){if(a==0 || b==0)return 0;return a<b?a:b;}"
    brief, _, root = semantic([guarded, minimum], [], "minimum", prefix="Guarded")
    pieces.append(brief.removeprefix(IMPORTS + TYPING + EXTREMUM))
    roots.append(f"{PREFIX}::{root}")
    for i, data in enumerate((
            b"size_t larger(size_t a,size_t b) { return a <= b ? b : a; }",
            b"static inline unsigned f(unsigned a,unsigned b) { if (a>b) {return a;} else {return b;} }",
            b"uint32_t f(uint32_t a,uint32_t b){ if (b<a) return a; return b; }",
            b"uint64_t f(uint64_t a,uint64_t b){ return a>=b ? a : b; }")):
        label = f"Maximum{i}"
        pieces.append(certificate(data, [], label, order="maximum")[0].removeprefix(IMPORTS + TYPING + EXTREMUM))
        roots.append(f"{PREFIX}::{label}::correct")
    for i, (data, types) in enumerate(samples):
        label = f"Definition{i}"
        infer = i in (0, 1, 3, 4, 5)
        pieces.append(certificate(data, types, label, typed=infer)[0].removeprefix(IMPORTS + (TYPING if infer else "")))
        roots.append(f"{PREFIX}::{label}::" + ("loaded" if infer else "parsed"))
        roots.extend(f"{PREFIX}::{label}::alias{n}" for n in range(len(types)))
    path = tmp / "definitions.hthr"
    wire = path.with_suffix(".k1")
    path.write_text("\n".join(pieces))
    check(path, wire=wire, seconds=300, arena_fuel=3_000_000_000)
    slice_proof(path, wire, roots, allow_partial=False, ref_fuel=40_000_000)

    a = b"unsigned f(unsigned n){return n;}"
    changes = [
        (b"return n", b"return n + 1", "the command trees differ"),
        (b"unsigned f", b"static unsigned f", "storage class or inline marker changed"),
        (b" f(", b' __attribute__((visibility("hidden"))) f(', "visibility changed"),
        (b" f(", b" h(", "function name changed"),
        (b"unsigned n", b"size_t n", "parameter names or types changed"),
        (b"unsigned f", b"size_t f", "return width changed"),
    ]
    for i, (old, new, reason) in enumerate(changes):
        bad, _ = certificate_pair(a, a.replace(old, new))
        refuses(tmp / f"change{i}.hthr", bad, "same", reason, marker="c_same_definition")

    for data in (b"", b"unsigned f(void){}", b"unsigned f(void){return 1}", a + a, a + b" unsigned x;",
                 b"size_t f(size_t x) {x++; return x++;}", b"unsigned f(int n){return n;}",
                 b"unsigned f(void) { for(;;) break; }", b"unsigned f(void) { unsigned x; return x; }",
                 b"unsigned f(unsigned n) { return n; } /* comment */", b"inline unsigned f(){return 0;}"):
        try:
            certificate(data)
        except (ValueError, RuntimeError):
            continue
        raise ValueError(f"unexpected proposal for {data!r}")
    wrong = [
        (minimum, "maximum"),
        (swapped.replace(b">=", b"<="), "minimum"),
        (minimum.replace(b"return b", b"return a"), "minimum"),
        (minimum.replace(b"a < b", b"(a >> 1) < b"), "minimum"),
        (guarded.replace(b"return 0", b"return 1"), "minimum"),
        (guarded.replace(b"a==0", b"a==1"), "minimum"),
        (guarded.replace(b"b==0", b"b!=0"), "minimum"),
    ]
    for i, (data, order) in enumerate(wrong):
        bad, _, _ = semantic([data], [], order)
        refuses(tmp / f"wrong{i}.hthr", bad, "correct", "C::Select::Returns", marker="c_extremum_paths")
    return len(changes) + len(wrong)
