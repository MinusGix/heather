# copy: the library's own copy

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One `rep movsb`, as in the C library, which gcc and rustc call.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.02 (0.02–0.02) | 0.02 (0.02–0.02) | 0.02 (0.02–0.02) | 0.02 (0.02–0.02) |
| 524,288 | 0.07 (0.07–0.07) | 0.07 (0.07–0.07) | 0.07 (0.06–0.07) | 0.07 (0.07–0.07) |
| 16,777,216 | 0.25 (0.25–0.26) | 0.25 (0.24–0.27) | 0.25 (0.25–0.26) | 0.25 (0.24–0.25) |
| instructions | 1.11 | 0.09 | 0.09 | 0.09 |
| bytes of code | 127 | 5 | 5 | 12 |

## Heather

```heather
// The library's copy of one list of bytes over another.
import std::word;
import std::data::list::copied;

fn copy(to, from: List<u8>) → List<u8> { copy_over(to, from) }

// What both have comes from `from`, and what is past its end stays as it was.
theorem copy_copies(to, from: List<u8>, k: Nat, there: k < len(to), some: k < len(from)): nth(copy(to, from), k) == nth(from, k) { copied_at(to, from, k, there, some) }

theorem copy_keeps(to, from: List<u8>, k: Nat, past: len(from) <= k): nth(copy(to, from), k) == nth(to, k) { copied_past(to, from, k, past) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>
#include <string.h>

void copy(uint8_t *restrict to, const uint8_t *restrict from, size_t n) { memcpy(to, from, n); }
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                                   gcc -O2
L1:                                                              ·  jmp <_init+0x38>
       ·  mov rax,rdi                                               cs nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rcx,rdx                                               nop
       ·  cmova rcx,rdx                                          ·  in .plt
       ·  cld                                                 0.08  in __memcpy_avx512_unaligned_erms
    1.00  rep movs BYTE PTR es:[rdi],BYTE PTR ds:[rsi]
       ·  ret
L2:
       ·  mov rax,rdx
       ·  mov rdx,rsi
       ·  mov rsi,rax
       ·  call L1
       ·  ret
L3:
       ·  call L2
       ·  ret
L4:
       ·  cmp rsi,0x0
       ·  je L6
       ·  cmp rcx,0x0
       ·  je L6
       ·  mov rax,rdx
       ·  sub rax,rdi
       ·  cmp rsi,rax
       ·  ja L5
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  jbe L6
          mov eax,0x0
          jmp L7
L5:
          mov eax,0x0
          jmp L7
L6:
       ·  mov eax,0x1
L7:
       ·  ret
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L3
          ud2
          nop
```

`instructions` in bench/programs.toml is 1.11 for this machine code.
