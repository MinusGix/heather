# add_big: a carry from one word to the next

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The compiler needs the buffer and the carry from one loop, and makes two. The reader's branch has repaired this, and then C can't take the three words that come back. The second form has a store right after a loop.

Cycles for one word: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 1,024 | 3.66 (3.82) | 3.66 (3.82) | 3.40 (3.52) |
| 65,536 | 3.51 (3.92) | 3.61 (3.92) | 3.12 (3.37) |
| 1,048,576 | 3.59 (4.00) | 3.46 (3.99) | 3.42 (3.69) |
| instructions | 12.02 | 12.02 | 5.05 |
| bytes of code | 67 | 67 | 91 |

The compiler refuses `add_big`:

```
a loop needs a buffer as it was before it changed, or no plan for the registers passed its test
```

The compiler refuses `add_big_to`:

```
`read` can't make code for `Loop::run(Loop::mk(|x: …| …, |x: …| …), (Buffer::mk(arg1, arg5), (…, …))).fst.items`: this is not there at run time (in `Buffer::set`, used by `add_big_to`)
```

## Heather

```heather
// Add a large number to another in its place. The carry out is the answer.
import std::word;
import std::data::list::buffer;

fn bit(b: Bool) → u64 { if b { 1 } else { 0 } }

fn add_big(xs, ys: List<u64>, n: u64, p: n.toNat() <= len(xs), q: n.toNat() <= len(ys)) → Pair<u64, List<u64>> {
    let mut a = Buffer::mk(xs, p);
    let mut carry = 0;
    for i in n {
        let s = a[i] + ys[i];
        let t = s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        a[i] := t;
    }
    (carry, a.items)
}

// The same with the sum in a third buffer, and its last word as the carry.
fn add_big_to(to, xs, ys: List<u64>, same_: len(xs) <= len(ys), room: len(xs) < len(to), small: len(to) < pow(2, 64)) → List<u64> {
    let mut out: Buffer(u64, Succ(len(xs))) = Buffer::mk(to, room);
    let mut carry = 0;
    let mut i: u64 = 0;
    while i.toNat() < len(xs) {
        let s = xs[i] + ys[i];
        let t = s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        out[i] := t;
        i := i + 1;
    }
    if i.toNat() <= len(xs) {
        out[i] := carry;
    }
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t add_big(uint64_t *restrict xs, const uint64_t *restrict ys, size_t n) {
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t s = xs[i] + ys[i], t = s + carry;
        carry = (s < ys[i]) | (t < s);
        xs[i] = t;
    }
    return carry;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  test rdx,rdx
       ·  je L2
       ·  xor r8d,r8d
       ·  xor eax,eax
       ·  nop WORD PTR [rax+rax*1+0x0]
L1:
    1.00  mov rcx,QWORD PTR [rsi+r8*8]
    1.00  xor r9d,r9d
    1.00  add rcx,QWORD PTR [rdi+r8*8]
    1.00  setb r9b
    1.00  add rcx,rax
    1.00  setb al
    1.00  mov QWORD PTR [rdi+r8*8],rcx
    1.00  add r8,0x1
    1.00  movzx eax,al
    1.00  or rax,r9
    1.00  cmp rdx,r8
    1.00  jne L1
       ·  ret
          nop DWORD PTR [rax+0x0]
L2:
          xor eax,eax
          ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```
