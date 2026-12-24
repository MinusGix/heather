# fnv1a: a chain in which each round waits for the last

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice. Otherwise each byte waits for the multiplication before it, and there is nothing to win but the loop. **This was written for older machine code.**

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 3.30 (3.85) | 3.24 (3.92) | 3.85 (3.92) | 3.90 (3.92) |
| 524,288 | 3.77 (4.19) | 3.53 (3.89) | 3.86 (3.92) | 3.90 (3.93) |
| 16,777,216 | 4.15 (4.58) | 4.03 (4.19) | 4.10 (4.16) | 4.11 (4.18) |
| instructions | 11.02 | 6.03 | 6.03 | 3.80 |
| bytes of code | 69 | 52 | 51 | 167 |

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
       ·  mov rax,0x0                               ·  movabs rax,0xcbf29ce484222325
       ·  movabs rcx,0xcbf29ce484222325             ·  test rsi,rsi
L1:                                                 ·  je L2
    1.00  cmp rax,rsi                               ·  movabs rcx,0x100000001b3
    1.00  jae L2                                    ·  add rsi,rdi
    1.00  mov rdx,rax                               ·  nop DWORD PTR [rax+0x0]
    1.00  add rdx,0x1                        L1:
    1.00  movzx eax,BYTE PTR [rdi+rax*1]         1.00  movzx edx,BYTE PTR [rdi]
    1.00  movzx eax,al                           1.00  add rdi,0x1
    1.00  xor rcx,rax                            1.00  xor rax,rdx
    1.00  movabs rax,0x100000001b3               1.00  imul rax,rcx
    1.00  imul rcx,rax                           1.00  cmp rsi,rdi
    1.00  mov rax,rdx                            1.00  jne L1
    1.00  jmp L1                             L2:
L2:                                                 ·  ret
       ·  mov rax,rcx                                  cs nop WORD PTR [rax+rax*1+0x0]
       ·  ret                                          xchg ax,ax
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`code` in bench/programs.toml is `3158d4fb8412e686` for this machine code.
