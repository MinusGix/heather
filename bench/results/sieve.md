# sieve: stores with a stride, in a loop inside a loop

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round. The source tests the step in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap. The optimizer computes `n - i` once, before the loop. The loops for 2 and 3 are there a second time, where the optimizer wrote out known rounds. **This was written for older machine code, with 7.48 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.42 (1.42–1.44) | 1.82 (1.74–1.82) | 1.81 (1.76–1.82) | 1.86 (1.86–1.88) |
| 524,288 | 3.13 (3.02–3.17) | 3.55 (3.55–3.55) | 3.55 (3.54–3.55) | 3.55 (3.54–3.55) |
| 16,777,216 | 14.33 (12.94–15.21) | 14.19 (13.63–14.96) | 13.53 (13.33–15.68) | 13.74 (13.41–15.41) |
| instructions | 6.03 | 5.90 | 5.93 | 8.93 |
| bytes of code | 338 | 78 | 152 | 159 |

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
L1:                                                 ·  cmp rsi,0x4
       ·  cmp rdx,0x2                               ·  jbe L3
       ·  jbe L18                                   ·  mov edx,0x2
       ·  cmp rdx,0x4                               ·  mov eax,0x4
       ·  jbe L17                                   ·  jmp L2
       ·  movzx eax,BYTE PTR [rdi+0x2]                 nop WORD PTR [rax+rax*1+0x0]
       ·  cmp al,0x0                         L1:
       ·  jne L4                                 0.01  add rdx,0x1
       ·  lea rax,[rdx-0x2]                      0.01  mov rax,rdx
       ·  mov ecx,0x4                            0.01  imul rax,rdx
       ·  cmp rcx,rax                            0.01  cmp rax,rsi
       ·  jae L3                                 0.01  jae L3
L2:                                          L2:
    0.50  mov BYTE PTR [rdi+rcx*1],0x1           0.03  cmp BYTE PTR [rdi+rdx*1],0x0
    0.50  add rcx,0x2                            0.03  je L5
    0.50  cmp rcx,rax                            0.02  add rdx,0x1
    0.50  jb L2                                  0.02  mov rax,rdx
L3:                                              0.02  imul rax,rdx
       ·  mov BYTE PTR [rdi+rcx*1],0x1           0.02  cmp rax,rsi
       ·  mov rax,rdi                            0.02  jb L2
       ·  mov rcx,rsi                        L3:
       ·  jmp L5                                    ·  ret
L4:                                                    nop
          mov rax,rdi                        L4:
          mov rcx,rsi                            1.42  mov BYTE PTR [rdi+rax*1],0x1
L5:                                              1.42  add rax,rdx
       ·  cmp rdx,0x9                        L5:
       ·  jbe L16                                1.43  cmp rax,rsi
       ·  movzx esi,BYTE PTR [rax+0x3]           1.43  jb L4
       ·  cmp sil,0x0                            0.01  jmp L1
       ·  jne L8                                       xchg ax,ax
       ·  lea rsi,[rdx-0x3]
       ·  mov edi,0x9
       ·  cmp rdi,rsi
       ·  jae L7
L6:
    0.33  mov BYTE PTR [rax+rdi*1],0x1
    0.33  add rdi,0x3
    0.33  cmp rdi,rsi
    0.33  jb L6
L7:
       ·  mov BYTE PTR [rax+rdi*1],0x1
L8:
       ·  mov esi,0x4
       ·  cmp rsi,0x1
       ·  jbe L15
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
    0.58  mov BYTE PTR [rax+rdi*1],0x1
    0.58  add rdi,rsi
    0.58  cmp rdi,r8
    0.58  jb L10
L11:
    0.01  mov BYTE PTR [rax+rdi*1],0x1
L12:
    0.03  add rsi,0x1
    0.03  cmp rsi,0x1
    0.03  ja L9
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
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 6.03 for this machine code.
