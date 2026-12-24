# fnv1a: a chain in which each round waits for the last

2026-12-24 16:25 UTC, commit f5219e863 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each byte waits for the multiplication before it, so there is nothing to win but the loop. The number to multiply with is written again in each round, which costs an instruction and no time.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 3.76 (3.90) | 3.81 (3.92) | 3.87 (3.92) | 3.78 (3.89) |
| 524,288 | 3.84 (3.98) | 3.83 (3.89) | 3.72 (3.92) | 3.85 (3.90) |
| 16,777,216 | 4.18 (4.55) | 4.14 (4.27) | 4.19 (4.40) | 4.19 (4.38) |
| instructions | 7.03 | 6.03 | 6.03 | 3.80 |
| bytes of code | 68 | 52 | 51 | 167 |

## Heather

```heather
// The FNV-1a hash: each byte goes through a multiplication, and the next waits for it.
import std::word;

fn fnv1a(xs: List<u8>) → u64 {
    let mut h = 0xcbf29ce484222325;
    for x in xs {
        h := (h ⊕ x.resize(64)) * 0x100000001b3;
    }
    h
}

// One byte goes into the hash.
fn mix(h: u64, x: u8) → u64 { (h ⊕ x.resize(64)) * 0x100000001b3 }

// The hash mixes in the bytes from left to right.
theorem fnv1a_folds(xs: List<u8>): fnv1a(xs) == foldl(xs, mix, 0xcbf29ce484222325) { Loop::each_rule(fnv1a::loop, Refl(), λ rest h => foldl(rest, mix, h) == foldl(xs, mix, 0xcbf29ce484222325), λ x rest h same => same, xs, _, Refl()) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t fnv1a(const uint8_t *xs, size_t n) {
    uint64_t h = 0xcbf29ce484222325;
    for (size_t i = 0; i < n; i++) h = (h ^ xs[i]) * 0x100000001b3;
    return h;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  movabs rax,0xcbf29ce484222325
       ·  mov eax,0x0                               ·  test rsi,rsi
       ·  movabs rcx,0xcbf29ce484222325             ·  je L2
       ·  cmp rax,rsi                               ·  movabs rcx,0x100000001b3
       ·  jae L3                                    ·  add rsi,rdi
L2:                                                 ·  nop DWORD PTR [rax+0x0]
    1.00  movzx edx,BYTE PTR [rdi+rax*1]     L1:
    1.00  add rax,0x1                            1.00  movzx edx,BYTE PTR [rdi]
    1.00  xor rcx,rdx                            1.00  add rdi,0x1
    1.00  movabs rdx,0x100000001b3               1.00  xor rax,rdx
    1.00  imul rcx,rdx                           1.00  imul rax,rcx
    1.00  cmp rax,rsi                            1.00  cmp rsi,rdi
    1.00  jb L2                                  1.00  jne L1
L3:                                          L2:
       ·  mov rax,rcx                               ·  ret
       ·  ret                                          cs nop WORD PTR [rax+rax*1+0x0]
a call starts here:                                    xchg ax,ax
       ·  cld
       ·  jmp L1
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 7.03 for this machine code.
