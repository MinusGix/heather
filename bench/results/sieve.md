# sieve: stores with a stride, in a loop inside a loop

2026-12-24 01:58 UTC, commit 3f2aa1b62  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

A store right after the inner loop can't be read.

Cycles for one byte: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 16,384 | 1.67 (1.80) | 1.58 (1.68) | 3.19 (3.50) |
| 524,288 | 3.21 (3.67) | 3.20 (3.30) | 4.53 (4.84) |
| 16,777,216 | 9.51 (10.25) | 9.58 (11.34) | 10.83 (11.84) |
| instructions | 5.90 | 5.93 | 8.93 |
| bytes of code | 78 | 152 | 159 |

The compiler refuses `sieve`:

```
`read` can't make code for `Loop::run(Loop::mk(|x: …| …, |x: …| …), (v5.fst, BitVec::mul(…, …))).fst.items`: this is not there at run time (in `Buffer::set`, used by `Pass::when_bit`, used by `Loop::repeat`, used by `sieve::loop`, used by `sieve`)
```

## Heather

```heather
// The sieve of Eratosthenes: a byte is 1 if its place is composite.
import std::word;
import std::data::list::buffer;

fn sieve(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)) → List<u8> {
    let mut a = Buffer::mk(xs, fits);
    let mut i = 2;
    while 1 < i && i < n && i * i < n {
        if a[i] == 0 {
            let mut j = i * i;
            while j < n && i < n - j {
                a[j] := 1;
                j := j + i;
            }
            if j < n {
                a[j] := 1;
            }
        }
        i := i + 1;
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void sieve(uint8_t *xs, size_t n) {
    for (size_t i = 2; i * i < n; i++) {
        if (xs[i]) continue;
        for (size_t j = i * i; j < n; j += i) xs[j] = 1;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  cmp rsi,0x4
       ·  jbe L3
       ·  mov edx,0x2
       ·  mov eax,0x4
       ·  jmp L2
          nop WORD PTR [rax+rax*1+0x0]
L1:
    0.01  add rdx,0x1
    0.01  mov rax,rdx
    0.01  imul rax,rdx
    0.01  cmp rax,rsi
    0.01  jae L3
L2:
    0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.03  je L5
    0.02  add rdx,0x1
    0.02  mov rax,rdx
    0.02  imul rax,rdx
    0.02  cmp rax,rsi
    0.02  jb L2
L3:
       ·  ret
          nop
L4:
    1.42  mov BYTE PTR [rdi+rax*1],0x1
    1.42  add rax,rdx
L5:
    1.43  cmp rax,rsi
    1.43  jb L4
    0.01  jmp L1
          xchg ax,ax
```
