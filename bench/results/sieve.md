# sieve: stores with a stride, in a loop inside a loop

2026-12-24 12:44 UTC, commit 0c63c1adf with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round. The source tests the step in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap. The optimizer computes `n - i` once, before the loop. The loops for 2 and 3 are there a second time, where the optimizer wrote out known rounds.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.53 (1.53) | 1.71 (1.79) | 1.77 (1.77) | 1.79 (1.84) |
| 524,288 | 3.12 (3.21) | 3.33 (3.47) | 3.47 (3.47) | 3.38 (3.47) |
| 16,777,216 | 11.78 (11.88) | 12.02 (12.20) | 12.10 (17.49) | 11.87 (12.47) |
| instructions | 7.48 | 5.90 | 5.93 | 8.93 |
| bytes of code | 391 | 78 | 152 | 159 |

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
Heather                                     gcc -O2
L1:                                                ·  cmp rsi,0x4
       ·  mov eax,0x2                              ·  jbe L3
       ·  cmp rax,rdx                              ·  mov edx,0x2
       ·  jae L18                                  ·  mov eax,0x4
       ·  mov eax,0x4                              ·  jmp L2
       ·  cmp rax,rdx                                 nop WORD PTR [rax+rax*1+0x0]
       ·  jae L17                           L1:
       ·  movzx eax,BYTE PTR [rdi+0x2]          0.01  add rdx,0x1
       ·  cmp al,0x0                            0.01  mov rax,rdx
       ·  jne L4                                0.01  imul rax,rdx
       ·  lea rax,[rdx-0x2]                     0.01  cmp rax,rsi
       ·  mov ecx,0x4                           0.01  jae L3
       ·  cmp rcx,rax                       L2:
       ·  jae L3                                0.03  cmp BYTE PTR [rdi+rdx*1],0x0
L2:                                             0.03  je L5
    0.50  mov r8d,0x1                           0.02  add rdx,0x1
    0.50  mov BYTE PTR [rdi+rcx*1],r8b          0.02  mov rax,rdx
    0.50  add rcx,0x2                           0.02  imul rax,rdx
    0.50  cmp rcx,rax                           0.02  cmp rax,rsi
    0.50  jb L2                                 0.02  jb L2
L3:                                         L3:
       ·  mov eax,0x1                              ·  ret
       ·  mov BYTE PTR [rdi+rcx*1],al                 nop
       ·  mov rax,rdi                       L4:
       ·  mov rcx,rsi                           1.42  mov BYTE PTR [rdi+rax*1],0x1
       ·  jmp L5                                1.42  add rax,rdx
L4:                                         L5:
          mov rax,rdi                           1.43  cmp rax,rsi
          mov rcx,rsi                           1.43  jb L4
L5:                                             0.01  jmp L1
       ·  mov esi,0x9                                 xchg ax,ax
       ·  cmp rsi,rdx
       ·  jae L16
       ·  movzx esi,BYTE PTR [rax+0x3]
       ·  cmp sil,0x0
       ·  jne L8
       ·  lea rsi,[rdx-0x3]
       ·  mov edi,0x9
       ·  cmp rdi,rsi
       ·  jae L7
L6:
    0.33  mov r8d,0x1
    0.33  mov BYTE PTR [rax+rdi*1],r8b
    0.33  add rdi,0x3
    0.33  cmp rdi,rsi
    0.33  jb L6
L7:
       ·  mov esi,0x1
       ·  mov BYTE PTR [rax+rdi*1],sil
L8:
       ·  mov esi,0x4
       ·  mov edi,0x1
       ·  cmp rdi,rsi
       ·  jae L15
L9:
    0.03  cmp rsi,rdx
    0.03  jae L14
    0.03  mov rdi,rsi
    0.03  imul rdi,rsi
    0.03  cmp rdi,rdx
    0.03  jae L13
    0.03  movzx r8d,BYTE PTR [rax+rsi*1]
    0.03  cmp r8b,0x0
    0.03  jne L12
    0.01  mov r8,rdx
    0.01  sub r8,rsi
    0.01  cmp rdi,r8
    0.01  jae L11
L10:
    0.58  mov r9d,0x1
    0.58  mov BYTE PTR [rax+rdi*1],r9b
    0.58  add rdi,rsi
    0.58  cmp rdi,r8
    0.58  jb L10
L11:
    0.01  mov r8d,0x1
    0.01  mov BYTE PTR [rax+rdi*1],r8b
L12:
    0.03  add rsi,0x1
    0.03  mov edi,0x1
    0.03  cmp rdi,rsi
    0.03  jb L9
          jmp L15
L13:
       ·  mov rdx,rcx
       ·  jmp L19
L14:
          mov rdx,rcx
          jmp L19
L15:
          mov rdx,rcx
          jmp L19
L16:
          mov rdx,rcx
          jmp L19
L17:
          mov rax,rdi
          mov rdx,rsi
          jmp L19
L18:
          mov rax,rdi
          mov rdx,rsi
L19:
       ·  ret
L20:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L20
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 7.48 for this machine code.
