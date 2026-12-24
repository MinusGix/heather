# sieve: stores with a stride, in a loop inside a loop

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

A store right after the inner loop can't be read. **This was written for older machine code.**

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 4.19 (4.41) | 1.69 (1.78) | 1.76 (1.79) | 1.82 (1.84) |
| 524,288 | 5.61 (9.09) | 3.46 (3.75) | 3.48 (3.86) | 3.49 (3.99) |
| 16,777,216 | 15.75 (17.89) | 15.19 (17.47) | 14.12 (14.37) | 14.79 (17.27) |
| instructions | 21.86 | 5.90 | 5.93 | 8.93 |
| bytes of code | 195 | 78 | 152 | 159 |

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
Heather                                      gcc -O2
       ·  mov rax,0x2                               ·  cmp rsi,0x4
L1:                                                 ·  jbe L3
    0.03  mov rcx,0x1                               ·  mov edx,0x2
    0.03  mov r8,0x0                                ·  mov eax,0x4
    0.03  cmp rcx,rax                               ·  jmp L2
    0.03  setb r8b                                     nop WORD PTR [rax+rax*1+0x0]
    0.03  mov rcx,0x0                        L1:
    0.03  cmp rax,rdx                            0.01  add rdx,0x1
    0.03  setb cl                                0.01  mov rax,rdx
    0.03  and r8d,ecx                            0.01  imul rax,rdx
    0.03  mov rcx,rax                            0.01  cmp rax,rsi
    0.03  imul rcx,rax                           0.01  jae L3
    0.03  mov r9,0x0                         L2:
    0.03  cmp rcx,rdx                            0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.03  setb r9b                               0.03  je L5
    0.03  and r8d,r9d                            0.02  add rdx,0x1
    0.03  cmp r8b,0x0                            0.02  mov rax,rdx
    0.03  je L5                                  0.02  imul rax,rdx
    0.03  movzx r8d,BYTE PTR [rdi+rax*1]         0.02  cmp rax,rsi
    0.03  cmp r8b,0x0                            0.02  jb L2
    0.03  jne L4                             L3:
L2:                                                 ·  ret
    1.42  mov r8,rdx                                   nop
    1.42  sub r8,rcx                         L4:
    1.42  mov r9,0x0                             1.42  mov BYTE PTR [rdi+rax*1],0x1
    1.42  cmp rcx,rdx                            1.42  add rax,rdx
    1.42  setb r9b                           L5:
    1.42  mov r10,0x0                            1.43  cmp rax,rsi
    1.42  cmp rax,r8                             1.43  jb L4
    1.42  setb r10b                              0.01  jmp L1
    1.42  and r9d,r10d                                 xchg ax,ax
    1.42  cmp r9b,0x0
    1.42  je L3
    1.40  mov r8,0x1
    1.40  mov BYTE PTR [rdi+rcx*1],r8b
    1.40  add rcx,rax
    1.40  jmp L2
L3:
    0.01  cmp rcx,rdx
    0.01  jae L4
    0.01  mov r8,0x1
    0.01  mov BYTE PTR [rdi+rcx*1],r8b
L4:
    0.03  add rax,0x1
    0.03  jmp L1
L5:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `a285237c2a631768` for this machine code.
