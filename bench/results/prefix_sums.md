# prefix_sums: a total that is also stored in each round

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each round copies the index twice, and has its test at the top and a jump at the bottom. The rest is what gcc does.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.22 (1.27) | 0.94 (1.00) | 0.95 (1.00) | 1.00 (1.00) |
| 131,072 | 1.27 (1.30) | 0.90 (0.98) | 0.98 (1.01) | 0.97 (0.98) |
| 4,194,304 | 4.17 (5.20) | 1.22 (1.26) | 1.16 (1.45) | 1.15 (1.40) |
| instructions | 9.05 | 5.02 | 5.02 | 2.44 |
| bytes of code | 85 | 31 | 31 | 127 |

## Heather

```heather
// Replace each word by the sum of all up to it.
import std::word;
import std::data::list::buffer;

fn prefix_sums(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    let mut total = 0;
    for i in n {
        total := total + a[i];
        a[i] := total;
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void prefix_sums(uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) {
        total += xs[i];
        xs[i] = total;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  test rsi,rsi
       ·  mov rax,0x0                               ·  je L2
       ·  mov rcx,0x0                               ·  lea rdx,[rdi+rsi*4]
L2:                                                 ·  xor eax,eax
    1.00  cmp rax,rdx                               ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  jae L3                             L1:
    1.00  mov r8,rax                             1.00  add eax,DWORD PTR [rdi]
    1.00  add r8,0x1                             1.00  add rdi,0x4
    1.00  mov r9d,DWORD PTR [rdi+rax*4]          1.00  mov DWORD PTR [rdi-0x4],eax
    1.00  add ecx,r9d                            1.00  cmp rdi,rdx
    1.00  mov DWORD PTR [rdi+rax*4],ecx          1.00  jne L1
    1.00  mov rax,r8                         L2:
    1.00  jmp L2                                    ·  ret
L3:                                                    nop
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
L4:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`code` in bench/programs.toml is `933591d114647e53` for this machine code.
