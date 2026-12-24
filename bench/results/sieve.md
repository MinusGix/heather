# sieve: stores with a stride, in a loop inside a loop

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The step of the inner loop is tested in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap. The number to store is written anew in each round. The loops for 2 and 3 are there a second time, where the optimizer wrote out known rounds.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 2.60 (2.81) | 1.78 (1.78) | 1.65 (1.77) | 1.81 (1.84) |
| 524,288 | 4.07 (4.92) | 3.43 (3.47) | 3.43 (3.47) | 3.43 (3.47) |
| 16,777,216 | 12.73 (13.00) | 12.21 (13.00) | 12.07 (12.66) | 12.01 (12.24) |
| instructions | 13.95 | 5.90 | 5.93 | 8.93 |
| bytes of code | 457 | 78 | 152 | 159 |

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
       ·  jae L19                                  ·  mov eax,0x4
       ·  mov eax,0x4                              ·  jmp L2
       ·  cmp rax,rdx                                 nop WORD PTR [rax+rax*1+0x0]
       ·  jae L18                           L1:
       ·  movzx eax,BYTE PTR [rdi+0x2]          0.01  add rdx,0x1
       ·  cmp al,0x0                            0.01  mov rax,rdx
       ·  jne L5                                0.01  imul rax,rdx
       ·  mov eax,0x4                           0.01  cmp rax,rsi
       ·  cmp rax,rdx                           0.01  jae L3
       ·  jae L4                            L2:
L2:                                             0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.50  mov rcx,rdx                           0.03  je L5
    0.50  sub rcx,rax                           0.02  add rdx,0x1
    0.50  mov r8d,0x2                           0.02  mov rax,rdx
    0.50  cmp r8,rcx                            0.02  imul rax,rdx
    0.50  jae L3                                0.02  cmp rax,rsi
    0.50  mov ecx,0x1                           0.02  jb L2
    0.50  mov BYTE PTR [rdi+rax*1],cl       L3:
    0.50  add rax,0x2                              ·  ret
    0.50  cmp rax,rdx                                 nop
    0.50  jb L2                             L4:
          jmp L4                                1.42  mov BYTE PTR [rdi+rax*1],0x1
L3:                                             1.42  add rax,rdx
       ·  mov ecx,0x1                       L5:
       ·  mov BYTE PTR [rdi+rax*1],cl           1.43  cmp rax,rsi
       ·  mov rax,rdi                           1.43  jb L4
       ·  mov rcx,rsi                           0.01  jmp L1
       ·  jmp L6                                      xchg ax,ax
L4:
          mov rax,rdi
          mov rcx,rsi
          jmp L6
L5:
          mov rax,rdi
          mov rcx,rsi
L6:
       ·  mov esi,0x9
       ·  cmp rsi,rdx
       ·  jae L17
       ·  movzx esi,BYTE PTR [rax+0x3]
       ·  cmp sil,0x0
       ·  jne L9
       ·  mov esi,0x9
       ·  cmp rsi,rdx
       ·  jae L9
L7:
    0.33  mov rdi,rdx
    0.33  sub rdi,rsi
    0.33  mov r8d,0x3
    0.33  cmp r8,rdi
    0.33  jae L8
    0.33  mov edi,0x1
    0.33  mov BYTE PTR [rax+rsi*1],dil
    0.33  add rsi,0x3
    0.33  cmp rsi,rdx
    0.33  jb L7
          jmp L9
L8:
       ·  mov edi,0x1
       ·  mov BYTE PTR [rax+rsi*1],dil
L9:
       ·  mov esi,0x4
       ·  mov edi,0x1
       ·  cmp rdi,rsi
       ·  jae L16
L10:
    0.03  cmp rsi,rdx
    0.03  jae L15
    0.03  mov rdi,rsi
    0.03  imul rdi,rsi
    0.03  cmp rdi,rdx
    0.03  jae L14
    0.03  movzx r8d,BYTE PTR [rax+rsi*1]
    0.03  cmp r8b,0x0
    0.03  jne L13
    0.01  cmp rdi,rdx
    0.01  jae L13
L11:
    0.59  mov r8,rdx
    0.59  sub r8,rdi
    0.59  cmp rsi,r8
    0.59  jae L12
    0.58  mov r8d,0x1
    0.58  mov BYTE PTR [rax+rdi*1],r8b
    0.58  add rdi,rsi
    0.58  cmp rdi,rdx
    0.58  jb L11
          jmp L13
L12:
    0.01  mov r8d,0x1
    0.01  mov BYTE PTR [rax+rdi*1],r8b
L13:
    0.03  add rsi,0x1
    0.03  mov edi,0x1
    0.03  cmp rdi,rsi
    0.03  jb L10
          jmp L16
L14:
       ·  mov rdx,rcx
       ·  jmp L20
L15:
          mov rdx,rcx
          jmp L20
L16:
          mov rdx,rcx
          jmp L20
L17:
          mov rdx,rcx
          jmp L20
L18:
          mov rax,rdi
          mov rdx,rsi
          jmp L20
L19:
          mov rax,rdi
          mov rdx,rsi
L20:
       ·  ret
L21:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L21
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 13.95 for this machine code.
