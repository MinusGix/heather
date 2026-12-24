# reverse: two places that move towards each other

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers. Vectors make it 2.4 to 6.5 times as fast.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.00 (0.94–1.01) | 1.00 (0.99–1.01) | 0.15 (0.15–0.15) | 1.00 (0.95–1.01) |
| 131,072 | 1.03 (0.99–1.06) | 1.06 (1.04–1.06) | 0.24 (0.24–0.24) | 1.06 (1.02–1.13) |
| 4,194,304 | 1.16 (1.16–1.17) | 1.14 (1.10–1.17) | 0.52 (0.52–0.53) | 1.19 (1.16–1.21) |
| instructions | 4.56 | 4.03 | 0.68 | 5.03 |
| bytes of code | 94 | 48 | 414 | 76 |

## Heather

```heather
// Turn a buffer around in its place.
import std::word;
import std::data::list::buffer;

fn reverse(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n / 2 {
        let x = a[i];
        let y = a[n - 1 - i];
        a[i] := y;
        a[n - 1 - i] := x;
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void reverse(uint32_t *xs, size_t n) {
    for (size_t i = 0; i < n / 2; i++) {
        uint32_t x = xs[i];
        xs[i] = xs[n - 1 - i];
        xs[n - 1 - i] = x;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
L1:                                                ·  mov rdx,rsi
       ·  mov rax,rdx                              ·  shr rdx,1
       ·  shr rax,1                                ·  je L2
       ·  sub rdx,0x1                              ·  lea rax,[rdi+rsi*4-0x4]
       ·  mov ecx,0x0                              ·  lea rsi,[rdi+rdx*4]
       ·  cmp rcx,rax                              ·  nop DWORD PTR [rax+0x0]
       ·  jae L3                            L1:
L2:                                             0.50  mov ecx,DWORD PTR [rax]
    0.50  mov r8d,DWORD PTR [rdi+rcx*4]         0.50  mov edx,DWORD PTR [rdi]
    0.50  mov r9,rdx                            0.50  add rdi,0x4
    0.50  sub r9,rcx                            0.50  sub rax,0x4
    0.50  mov r10d,DWORD PTR [rdi+r9*4]         0.50  mov DWORD PTR [rdi-0x4],ecx
    0.50  mov DWORD PTR [rdi+rcx*4],r10d        0.50  mov DWORD PTR [rax+0x4],edx
    0.50  mov DWORD PTR [rdi+r9*4],r8d          0.50  cmp rdi,rsi
    0.50  add rcx,0x1                           0.50  jne L1
    0.50  cmp rcx,rax                       L2:
    0.50  jb L2                                    ·  ret
L3:
       ·  mov rax,rdi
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
          xchg ax,ax
```

`instructions` in bench/programs.toml is 4.56 for this machine code.
