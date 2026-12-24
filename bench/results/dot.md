# dot: two lists in step, and a multiplication

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice, and each round copies the index and clears two words that are clear already. With both repaired it takes 1.07 cycles.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 3.52 (3.76) | 0.90 (1.00) | 0.49 (0.50) | 0.65 (0.70) |
| 65,536 | 3.57 (3.74) | 0.90 (0.98) | 0.45 (0.48) | 0.62 (0.66) |
| 2,097,152 | 3.97 (4.12) | 1.12 (1.33) | 0.68 (0.76) | 0.76 (0.91) |
| instructions | 24.04 | 7.03 | 1.97 | 3.82 |
| bytes of code | 118 | 55 | 373 | 159 |

## Heather

```heather
// The dot product of two lists of words.
import std::word;

fn dot(xs, ys: List<u32>, n: u64, p: n.toNat() <= len(xs), q: n.toNat() <= len(ys)) → u64 {
    let mut total = 0;
    for i in n {
        total := total + xs[i].resize(64) * ys[i].resize(64);
    }
    total
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t dot(const uint32_t *xs, const uint32_t *ys, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += (uint64_t)xs[i] * ys[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
       ·  mov rax,0x0                               ·  test rdx,rdx
       ·  mov rcx,0x0                               ·  je L2
L1:                                                 ·  xor eax,eax
    1.00  cmp rax,r8                                ·  xor r8d,r8d
    1.00  jae L2                                    ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  mov rsi,rax                        L1:
    1.00  add rsi,0x1                            1.00  mov ecx,DWORD PTR [rdi+rax*4]
    1.00  mov r9d,DWORD PTR [rdi+rax*4]          1.00  mov r9d,DWORD PTR [rsi+rax*4]
    1.00  mov r9d,r9d                            1.00  add rax,0x1
    1.00  mov eax,DWORD PTR [rdx+rax*4]          1.00  imul rcx,r9
    1.00  mov eax,eax                            1.00  add r8,rcx
    1.00  imul r9,rax                            1.00  cmp rdx,rax
    1.00  add rcx,r9                             1.00  jne L1
    1.00  mov rax,rsi                               ·  mov rax,r8
    1.00  jmp L1                                    ·  ret
L2:                                                    nop DWORD PTR [rax+rax*1+0x0]
       ·  mov rax,0x0                        L2:
       ·  mov rcx,0x0                                  xor r8d,r8d
L3:                                                    mov rax,r8
    1.00  cmp rax,r8                                   ret
    1.00  jae L4                                       nop WORD PTR [rax+rax*1+0x0]
    1.00  mov rsi,rax
    1.00  add rsi,0x1
    1.00  mov r9d,DWORD PTR [rdi+rax*4]
    1.00  mov r9d,r9d
    1.00  mov eax,DWORD PTR [rdx+rax*4]
    1.00  mov eax,eax
    1.00  imul r9,rax
    1.00  add rcx,r9
    1.00  mov rax,rsi
    1.00  jmp L3
L4:
       ·  mov rax,rcx
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `127720a3e21138b9` for this machine code.
