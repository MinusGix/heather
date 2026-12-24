# base64: bytes cut into pieces, and four stores in a round

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The table of letters is refused. The second form borrows the letters, and there the test `i.toNat() + 2 < len(xs)` is a sum that can't be read.

Cycles for one byte: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 4,096 | 1.97 (2.73) | 1.96 (2.02) | 1.30 (1.41) |
| 131,072 | 1.96 (3.82) | 1.86 (3.15) | 1.67 (2.02) |
| 4,194,304 | 3.66 (4.16) | 2.34 (4.04) | 2.33 (4.11) |
| instructions | 12.35 | 12.35 | 9.04 |
| bytes of code | 161 | 161 | 178 |

The compiler refuses `base64`:

```
it has a table of constants
```

The compiler refuses `base64_lent`:

```
`read` can't make code for `match v8.snd.fst as (|n: Nat, _: BitVec(n)| Nat) { BNil => 0, BCons(_, bit, _) with (ih) => #1061(#1061(ih, ih), of_bit(bit)) }`: this is a match on a number, which no word holds. Test a word instead (in `?`, used by `Nat::le_decide`, used by `Loop::repeat`, used by `base64_lent::loop`, used by `base64_lent`)
```

## Heather

```heather
// Base64: three bytes become four letters. This is the part before the padding.
import std::word;
import std::data::bitvec::core;
import std::data::list::buffer;

fn alphabet → List<u8> { b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" }

fn letter(k: u8, low: k < 64) → u8 { alphabet()[k] }

fn base64(to, xs: List<u8>, n: u64, fits: n.toNat() * 3 <= len(xs), room: n.toNat() * 4 <= len(to)) → List<u8> {
    let mut out: Buffer(u8, n.toNat() * 4) = Buffer::mk(to, room);
    for i in n {
        let a = xs[i * 3];
        let b = xs[i * 3 + 1];
        let c = xs[i * 3 + 2];
        out[i * 4] := letter(a >> 2, by omega);
        out[i * 4 + 1] := letter(((a & 3) << 4 | b >> 4) & 63, by omega);
        out[i * 4 + 2] := letter(((b & 15) << 2 | c >> 6) & 63, by omega);
        out[i * 4 + 3] := letter(c & 63, by omega);
    }
    out.items
}

// The same with an alphabet that the caller has.
fn base64_lent(to, xs, letters: List<u8>, full: 64 <= len(letters), small: len(xs) + 2 < pow(2, 64), less: len(to) + 3 < pow(2, 64)) → List<u8> {
    let mut out = Buffer::mk(to, le_refl(len(to)));
    let mut i: u64 = 0;
    let mut o: u64 = 0;
    while i.toNat() + 2 < len(xs) && o.toNat() + 3 < len(to) {
        let a = xs[i];
        let b = xs[i + 1];
        let c = xs[i + 2];
        out[o] := letters[a >> 2];
        out[o + 1] := letters[((a & 3) << 4 | b >> 4) & 63];
        out[o + 2] := letters[((b & 15) << 2 | c >> 6) & 63];
        out[o + 3] := letters[c & 63];
        i := i + 3;
        o := o + 4;
    }
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

static const char letters[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/* 3 * n bytes become 4 * n letters. */
void base64(uint8_t *restrict to, const uint8_t *restrict xs, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t a = xs[3 * i], b = xs[3 * i + 1], c = xs[3 * i + 2];
        to[4 * i] = (uint8_t)letters[a >> 2];
        to[4 * i + 1] = (uint8_t)letters[(a & 3) << 4 | b >> 4];
        to[4 * i + 2] = (uint8_t)letters[(b & 15) << 2 | c >> 6];
        to[4 * i + 3] = (uint8_t)letters[c & 63];
    }
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  test rdx,rdx
       ·  je L2
       ·  lea rcx,[rdx+rdx*2]
       ·  add rcx,rsi
L1:
    0.33  movzx eax,BYTE PTR [rsi]
    0.33  movzx r8d,BYTE PTR [rsi+0x1]
    0.33  add rsi,0x3
    0.33  add rdi,0x4
    0.33  movzx r10d,BYTE PTR [rsi-0x1]
    0.33  mov r9d,eax
    0.33  mov edx,eax
    0.33  mov eax,r8d
    0.33  shl edx,0x4
    0.33  shr al,0x4
    0.33  lea r8d,[r8*4+0x0]
    0.33  movzx eax,al
    0.33  and edx,0x30
    0.33  and r8d,0x3c
    0.33  shr r9b,0x2
    0.33  or edx,eax
    0.33  mov eax,r10d
    0.33  and r10d,0x3f
    0.33  and r9d,0x3f
    0.33  shr al,0x6
    0.33  movsxd rdx,edx
    0.33  movzx eax,al
    0.33  movzx edx,BYTE PTR [rdx+0x494fc0]
    0.33  or r8d,eax
    0.33  movzx eax,BYTE PTR [r10+0x494fc0]
    0.33  movsxd r8,r8d
    0.33  movzx r8d,BYTE PTR [r8+0x494fc0]
    0.33  shl eax,0x8
    0.33  or eax,r8d
    0.33  shl eax,0x8
    0.33  or eax,edx
    0.33  movzx edx,BYTE PTR [r9+0x494fc0]
    0.33  shl eax,0x8
    0.33  or eax,edx
    0.33  mov DWORD PTR [rdi-0x4],eax
    0.33  cmp rsi,rcx
    0.33  jne L1
L2:
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```
