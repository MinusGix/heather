# sieve: stores with a stride, in a loop inside a loop

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The step of the inner loop is tested in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap. The loops for 2 and 3 are there a second time, where the optimizer wrote out known rounds.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 2.21 (2.40) | 1.71 (1.79) | 1.66 (1.77) | 1.84 (1.92) |
| 524,288 | 3.81 (3.98) | 3.47 (3.72) | 3.34 (10.09) | 3.47 (4.16) |
| 16,777,216 | 15.39 (17.97) | 15.89 (17.39) | 14.70 (16.94) | 13.71 (14.56) |
| instructions | 15.38 | 5.90 | 5.93 | 8.93 |
| bytes of code | 444 | 78 | 152 | 159 |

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
       ·  mov rax,0x2                              ·  jbe L3
       ·  cmp rax,rdx                              ·  mov edx,0x2
       ·  jae L19                                  ·  mov eax,0x4
       ·  mov rax,0x4                              ·  jmp L2
       ·  cmp rax,rdx                                 nop WORD PTR [rax+rax*1+0x0]
       ·  jae L18                           L1:
       ·  movzx eax,BYTE PTR [rdi+0x2]          0.01  add rdx,0x1
       ·  cmp al,0x0                            0.01  mov rax,rdx
       ·  jne L5                                0.01  imul rax,rdx
       ·  mov rax,0x4                           0.01  cmp rax,rsi
L2:                                             0.01  jae L3
    0.50  cmp rax,rdx                       L2:
    0.50  jae L4                                0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.50  mov rcx,rdx                           0.03  je L5
    0.50  sub rcx,rax                           0.02  add rdx,0x1
    0.50  mov r8,0x2                            0.02  mov rax,rdx
    0.50  cmp r8,rcx                            0.02  imul rax,rdx
    0.50  jae L3                                0.02  cmp rax,rsi
    0.50  mov rcx,0x1                           0.02  jb L2
    0.50  mov BYTE PTR [rdi+rax*1],cl       L3:
    0.50  add rax,0x2                              ·  ret
    0.50  jmp L2                                      nop
L3:                                         L4:
       ·  mov rcx,0x1                           1.42  mov BYTE PTR [rdi+rax*1],0x1
       ·  mov BYTE PTR [rdi+rax*1],cl           1.42  add rax,rdx
       ·  mov rax,rdi                       L5:
       ·  mov rcx,rsi                           1.43  cmp rax,rsi
       ·  jmp L6                                1.43  jb L4
L4:                                             0.01  jmp L1
          mov rax,rdi                                 xchg ax,ax
          mov rcx,rsi
          jmp L6
L5:
          mov rax,rdi
          mov rcx,rsi
L6:
       ·  mov rsi,0x9
       ·  cmp rsi,rdx
       ·  jae L17
       ·  movzx esi,BYTE PTR [rax+0x3]
       ·  cmp sil,0x0
       ·  jne L9
       ·  mov rsi,0x9
L7:
    0.33  cmp rsi,rdx
    0.33  jae L9
    0.33  mov rdi,rdx
    0.33  sub rdi,rsi
    0.33  mov r8,0x3
    0.33  cmp r8,rdi
    0.33  jae L8
    0.33  mov rdi,0x1
    0.33  mov BYTE PTR [rax+rsi*1],dil
    0.33  add rsi,0x3
    0.33  jmp L7
L8:
       ·  mov rdi,0x1
       ·  mov BYTE PTR [rax+rsi*1],dil
L9:
       ·  mov rsi,0x4
L10:
    0.03  mov rdi,0x1
    0.03  cmp rdi,rsi
    0.03  jae L16
    0.03  cmp rsi,rdx
    0.03  jae L15
    0.03  mov rdi,rsi
    0.03  imul rdi,rsi
    0.03  cmp rdi,rdx
    0.03  jae L14
    0.03  movzx r8d,BYTE PTR [rax+rsi*1]
    0.03  cmp r8b,0x0
    0.03  jne L13
L11:
    0.59  cmp rdi,rdx
    0.59  jae L13
    0.59  mov r8,rdx
    0.59  sub r8,rdi
    0.59  cmp rsi,r8
    0.59  jae L12
    0.58  mov r8,0x1
    0.58  mov BYTE PTR [rax+rdi*1],r8b
    0.58  add rdi,rsi
    0.58  jmp L11
L12:
    0.01  mov r8,0x1
    0.01  mov BYTE PTR [rax+rdi*1],r8b
L13:
    0.03  add rsi,0x1
    0.03  jmp L10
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
       ·  mov rax,0x0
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

`code` in bench/programs.toml is `635c08cba927cb78` for this machine code.
