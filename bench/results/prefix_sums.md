# prefix_sums: a total that is also stored in each round

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc -O2, with one loop for the buffer and the total. The load is an instruction of its own, and gcc adds the word straight from memory.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.00 (0.97–1.02) | 0.98 (0.96–1.02) | 0.98 (0.97–1.02) | 0.97 (0.94–0.99) |
| 131,072 | 1.00 (0.99–1.00) | 1.00 (0.96–1.00) | 1.00 (0.99–1.00) | 0.95 (0.95–1.00) |
| 4,194,304 | 1.11 (1.09–3.10) | 1.12 (1.06–2.62) | 1.14 (1.06–2.10) | 2.41 (1.11–3.67) |
| instructions | 6.05 | 5.02 | 5.02 | 2.44 |
| bytes of code | 77 | 31 | 31 | 127 |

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
Heather                                    gcc -O2
L1:                                               ·  test rsi,rsi
       ·  mov eax,0x0                             ·  je L2
       ·  mov ecx,0x0                             ·  lea rdx,[rdi+rsi*4]
       ·  cmp rax,rdx                             ·  xor eax,eax
       ·  jae L3                                  ·  nop DWORD PTR [rax+rax*1+0x0]
L2:                                        L1:
    1.00  mov r8d,DWORD PTR [rdi+rax*4]        1.00  add eax,DWORD PTR [rdi]
    1.00  add ecx,r8d                          1.00  add rdi,0x4
    1.00  mov DWORD PTR [rdi+rax*4],ecx        1.00  mov DWORD PTR [rdi-0x4],eax
    1.00  add rax,0x1                          1.00  cmp rdi,rdx
    1.00  cmp rax,rdx                          1.00  jne L1
    1.00  jb L2                            L2:
L3:                                               ·  ret
       ·  mov rax,rdi                                nop
       ·  mov rdx,rsi
       ·  ret
L4:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 6.05 for this machine code.
