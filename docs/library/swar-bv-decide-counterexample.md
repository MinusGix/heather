# Catching Mycroft's SWAR False Positive with `bv_decide`

While formally verifying Heather's 64-bit SWAR SwissTable
(`lib/std/data/swiss_swar.hthr` and `lib/std/data/swiss_table.hthr`), Heather's
bit-blasting tactic `bv_decide` immediately refuted the classic textbook SWAR
byte-matching formula with a concrete 64-bit counterexample — surfacing a
subtle cross-lane borrow quirk that real production SwissTable implementations
(Abseil, Rust's `hashbrown`, Go's `maps`) consciously work around in
`match_byte` and must strictly avoid everywhere else.

## The Classic Formula

To test all 8 bytes of a 64-bit control word `w` for equality with a 7-bit tag
`h2` in parallel, Alan Mycroft's classic zero-byte trick (1987) is:

```heather
let x: u64 = w.bxor(h2 * 0x0101010101010101);
let m: u64 = (x - 0x0101010101010101) & x.complement() & 0x8080808080808080;
```

Most informal summaries claim the `& x.complement() & 0x8080808080808080`
mask eliminates cross-lane borrow pollution so that bit `8*i + 7` of `m` is `1`
if and only if byte `i` of `w` equals `h2`.

## The Concrete Counterexample `bv_decide` Found

When we asked `bv_decide` to prove the exact per-lane equivalence:

```heather
bit(m, 8 * lane + 7) = (byte(w, lane) == h2)
```

it refuted the goal in milliseconds and returned a concrete 64-bit witness:

```text
w  = 0x0202030202020202   (bytes: [02, 02, 02, 02, 02, 03, 02, 02])
h2 = 0x02
```

Working through lanes 4 and 5 by hand shows why:

| Step | Lane 5 (byte `0x03`) | Lane 4 (byte `0x02`) |
|---|---|---|
| `x = w ^ 0x0202...` | `0x01` (non-match!) | `0x00` (match) |
| `x - 0x0101...` | `0x01 - 0x01 - 1 (borrow!) = 0xFF` | `0x00 - 0x01 = 0xFF` (borrows `1`) |
| `~x` | `0xFE` (MSB is `1`!) | `0xFF` |
| `(x - 0x0101...) & ~x & 0x8080...` | **`0x80` (FALSE POSITIVE!)** | `0x80` (true positive) |

Whenever a matching byte (`x_i = 0x00`) sits immediately below a byte with
`x_{i+1} = 0x01` (i.e. `byte[i] == h2` and `byte[i+1] == h2 ^ 1`), the borrow
from lane `i` drops lane `i+1` from `0x01` through `0x00` to `0xFF`. Because
`0x01` has MSB `0`, `~x` has MSB `1` — so lane `i+1`'s MSB survives `& ~x & 0x80`
and fires a **false positive**.

In short: Mycroft's formula is exact for the **lowest** matching lane (`ctz`,
as in `strlen` / first-occurrence `memchr`), and exact for **existence**
(`m != 0`), **not** for enumerating all matching lanes of a word.

## How Real Production Implementations Handle It

This exact formula is shipped in production across the major portable (non-SIMD)
SwissTable implementations:

- **Rust `hashbrown`** (`src/control/group/generic.rs`, `Group::match_byte`):
  ```rust
  let cmp = self.0 ^ repeat(byte);
  BitMask((cmp.wrapping_sub(repeat(0x01)) & !cmp & repeat(0x80)).to_le())
  ```
- **Google Abseil** (`absl/container/internal/raw_hash_set.h`,
  `GroupPortableImpl::Match`)
- **Go 1.24+ SwissTable maps** (`internal/runtime/maps/group.go`, `matchH2`)

All three **knowingly accept** the `0x01`-after-`0x00` false positive in
`match_byte` (documented in inline comments) because:

1. SwissTable always verifies candidate lanes against the full stored key, so a
   spurious bit only costs an extra key comparison (an extra probe whenever two
   adjacent slots hold tags `h2` and `h2 ^ 1`).
2. Special control bytes (`EMPTY = 0x80`, `DELETED = 0xFE`) have MSB `1`, so
   `~cmp` clears their MSB and they can never be false-positived when matching
   a 7-bit `h2 < 0x80`.
3. Crucially, those implementations **cannot** reuse Mycroft's formula for
   `match_empty` or `match_empty_or_deleted` (a false positive on `match_empty`
   would terminate probing early and silently lose keys!). Instead they use
   carry-free bitwise masks (`w & ~(w << 1) & 0x8080...` and `w & 0x8080...`).

Outside SwissTable's `match_byte`, however — e.g. reusing the same snippet for
a multi-match `memchr_all`, CSV/JSON delimiter scanning, or a naive exact
formal spec — the `0x01`-after-`0x00` borrow is a real silent bug.

## Heather's Carry-Free Exact Replacement

In `lib/std/data/swiss_swar.hthr` (`swar_match_tag`), we replaced Mycroft's
subtraction with the 5-op carry-free zero-byte detector:

```heather
fn swar_has_zero_byte(x: u64) → u64 {
    (((x & 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f) | x).complement() & 0x8080808080808080
}
```

Masking to 7 bits (`x & 0x7f7f...`) guarantees every lane's sum with `0x7f`
stays in `[0x7f, 0xfe]`: **no lane can ever carry out of bit 7 into the next
lane**. Each lane is completely independent:

- `x_i == 0x00` → `(0x00 + 0x7f) | 0x00 = 0x7f` → MSB `0` → complement `& 0x80` = **`0x80`**.
- `x_i ∈ [0x01, 0x7f]` → `(x_i + 0x7f) ∈ [0x80, 0xfe]` → MSB `1` → complement `& 0x80` = **`0x00`**.
- `x_i ∈ [0x80, 0xff]` → `| x_i` has MSB `1` → complement `& 0x80` = **`0x00`**.

`bv_decide` proves the exact `↔` equivalence across all 8 lanes (`swar_match_tag_bit_iff`
in `lib/std/data/swiss_swar.hthr`) with zero axioms and zero false positives —
meaning our compiled `owned fn` SwissTable both satisfies a cleaner per-lane
specification and avoids the spurious `h2 ^ 1` key probes present in portable
`hashbrown`/Abseil.
