# sieve: stores with a stride, in a loop inside a loop

2026-12-24 04:34 UTC, commit 6d037cb67  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test of the inner loop is made with 0s and 1s, and the 1 that it stores is put into a register in each round.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 3.94 (5.57) | 1.65 (1.78) | 1.67 (1.78) | 1.77 (1.90) |
| 524,288 | 5.63 (10.17) | 3.30 (3.72) | 3.39 (3.47) | 3.23 (3.97) |
| 16,777,216 | 15.21 (23.39) | 12.99 (15.36) | 13.46 (18.61) | 13.14 (15.01) |
| instructions | 21.87 | 5.90 | 5.93 | 8.93 |
| bytes of code | 225 | 78 | 152 | 159 |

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
       ·  call 402193 <sieve+0xd3>                  ·  cmp rsi,0x4
       ·  cmp eax,0x0                               ·  jbe L3
       ·  jne L1                                    ·  mov edx,0x2
          ud2                                       ·  mov eax,0x4
L1:                                                 ·  jmp L2
       ·  mov rax,0x2                                  nop WORD PTR [rax+rax*1+0x0]
L2:                                          L1:
    0.03  mov rcx,0x1                            0.01  add rdx,0x1
    0.03  mov r8,0x0                             0.01  mov rax,rdx
    0.03  cmp rcx,rax                            0.01  imul rax,rdx
    0.03  setb r8b                               0.01  cmp rax,rsi
    0.03  mov rcx,0x0                            0.01  jae L3
    0.03  cmp rax,rdx                        L2:
    0.03  setb cl                                0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.03  and r8d,ecx                            0.03  je L5
    0.03  mov rcx,rax                            0.02  add rdx,0x1
    0.03  imul rcx,rax                           0.02  mov rax,rdx
    0.03  mov r9,0x0                             0.02  imul rax,rdx
    0.03  cmp rcx,rdx                            0.02  cmp rax,rsi
    0.03  setb r9b                               0.02  jb L2
    0.03  and r8d,r9d                        L3:
    0.03  cmp r8b,0x0                               ·  ret
    0.03  je L6                                        nop
    0.03  movzx r8d,BYTE PTR [rdi+rax*1]     L4:
    0.03  cmp r8b,0x0                            1.42  mov BYTE PTR [rdi+rax*1],0x1
    0.03  jne L5                                 1.42  add rax,rdx
L3:                                          L5:
    1.42  mov r8,rdx                             1.43  cmp rax,rsi
    1.42  sub r8,rcx                             1.43  jb L4
    1.42  mov r9,0x0                             0.01  jmp L1
    1.42  cmp rcx,rdx                                  xchg ax,ax
    1.42  setb r9b
    1.42  mov r10,0x0
    1.42  cmp rax,r8
    1.42  setb r10b
    1.42  and r9d,r10d
    1.42  cmp r9b,0x0
    1.42  je L4
    1.40  mov r8,0x1
    1.40  mov BYTE PTR [rdi+rcx*1],r8b
    1.40  add rcx,rax
    1.40  jmp L3
L4:
    0.01  cmp rcx,rdx
    0.01  jae L5
    0.01  mov r8,0x1
    0.01  mov BYTE PTR [rdi+rcx*1],r8b
L5:
    0.03  add rax,0x1
    0.03  jmp L2
L6:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `8371a5eb96b110a7` for this machine code.
