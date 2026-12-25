# sieve: stores with a stride, in a loop inside a loop

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same inner loop as gcc's, with four instructions. The source tests `i < n - j`, since `j + i` could wrap, and the optimizer computes `n - i` once, before the loop. It took 1.4 cycles when the loops for 2 and 3 were written out, [since `x + 2` is free here and `x + y` isn't](../../issues/optimizer-infers-from-a-processor-model.md#findings-from-the-race-for-the-optimizer).

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.80 (1.73–1.83) | 1.79 (1.65–1.82) | 1.81 (1.80–1.82) | 1.83 (1.74–1.86) |
| 524,288 | 3.51 (3.49–3.55) | 3.52 (3.31–3.55) | 3.54 (3.54–3.54) | 3.55 (3.55–3.55) |
| 16,777,216 | 14.09 (13.27–15.32) | 13.81 (13.26–15.78) | 15.33 (14.45–15.70) | 13.41 (13.13–13.90) |
| instructions | 5.98 | 5.90 | 5.93 | 8.93 |
| bytes of code | 166 | 78 | 152 | 159 |

## Heather

```heather
// The sieve of Eratosthenes: a byte is 1 if its place is composite.
import std::word;
import std::data::list::buffer;

fn sieve(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()) → List<u8> {
    let mut a := Buffer::mk(xs, fits);
    let mut i := 2;
    while i < n && i * i < n {
        if a[i] == 0 {
            let mut j := i * i;
            while i < n - j {
                a[j] := 1;
                j := j + i;
            }
            a[j] := 1;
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
Heather                                      gcc -O2
          int3                                      ·  cmp rsi,0x4
          int3                                      ·  jbe L3
          int3                                      ·  mov edx,0x2
          int3                                      ·  mov eax,0x4
L1:                                                 ·  jmp L2
       ·  mov eax,0x2                                  nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rax,rdx                        L1:
       ·  jae L7                                 0.01  add rdx,0x1
L2:                                              0.01  mov rax,rdx
    0.03  mov rcx,rax                            0.01  imul rax,rdx
    0.03  imul rcx,rax                           0.01  cmp rax,rsi
    0.03  cmp rcx,rdx                            0.01  jae L3
    0.03  jae L6                             L2:
    0.03  movzx r8d,BYTE PTR [rdi+rax*1]         0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.03  cmp r8b,0x0                            0.03  je L5
    0.03  jne L5                                 0.02  add rdx,0x1
    0.01  mov r8,rdx                             0.02  mov rax,rdx
    0.01  sub r8,rax                             0.02  imul rax,rdx
    0.01  cmp rcx,r8                             0.02  cmp rax,rsi
    0.01  jae L4                                 0.02  jb L2
L3:                                          L3:
    1.40  mov BYTE PTR [rdi+rcx*1],0x1              ·  ret
    1.40  add rcx,rax                                  nop
    1.40  cmp rcx,r8                         L4:
    1.40  jb L3                                  1.42  mov BYTE PTR [rdi+rax*1],0x1
L4:                                              1.42  add rax,rdx
    0.01  mov BYTE PTR [rdi+rcx*1],0x1       L5:
    0.01  add rax,0x1                            1.43  cmp rax,rsi
    0.01  cmp rax,rdx                            1.43  jb L4
    0.01  jb L2                                  0.01  jmp L1
          jmp L7                                       xchg ax,ax
L5:
    0.02  add rax,0x1
    0.02  cmp rax,rdx
    0.02  jb L2
          jmp L7
L6:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  jmp L8
L7:
          mov rax,rdi
          mov rdx,rsi
L8:
       ·  ret
L9:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 5.98 for this machine code.
