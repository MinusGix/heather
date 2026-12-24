# parse_decimal: short inputs, and an answer with two shapes

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice. In each round the digit is loaded three or four times, and the test, which has five parts joined with `&&` and `||`, passes from one part to the next as a 0 or a 1. **This was written for older machine code.**

Cycles for one number: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 600 | 91.54 (114.53) | 32.91 (34.61) | 31.36 (32.29) | 23.85 (32.41) |
| 20,000 | 144.35 (168.06) | 57.72 (69.92) | 52.08 (57.51) | 52.05 (67.10) |
| 600,000 | 155.99 (173.53) | 65.47 (97.97) | 63.56 (64.69) | 57.51 (76.42) |
| instructions | 432.81 | 176.17 | 176.17 | 141.14 |
| bytes of code | 272 | 113 | 113 | 78 |

## Heather

```heather
// Read a decimal number: digits up to the end, and nothing else. `None` if
// there is something else, or if the number doesn't fit.
import std::word;

fn parse_decimal(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)) → Option<u64> {
    let mut i = 0;
    let mut total: u64 = 0;
    while i < n && xs[i] - 48 < 10 && (total < 1844674407370955161 || total == 1844674407370955161 && xs[i] - 48 < 6) {
        total := total * 10 + (xs[i] - 48).resize(64);
        i := i + 1;
    }
    if 0 < n && i == n { Some(total) } else { None }
}
```

## C

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* False if there is something else than digits, or the number doesn't fit. */
bool parse_decimal(const uint8_t *xs, size_t n, uint64_t *out) {
    uint64_t total = 0;
    if (n == 0) return false;
    for (size_t i = 0; i < n; i++) {
        uint8_t digit = (uint8_t)(xs[i] - '0');
        if (digit >= 10) return false;
        if (total > UINT64_MAX / 10 || (total == UINT64_MAX / 10 && digit > UINT64_MAX % 10)) return false;
        total = total * 10 + digit;
    }
    *out = total;
    return true;
}
```

## Machine code

In front of each instruction is how often it runs for one number. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
    1.00  mov rax,0x0                           1.00  xor eax,eax
    1.00  mov rcx,0x0                           1.00  test rsi,rsi
L1:                                             1.00  je L2
   11.75  cmp rax,rdx                           1.00  movzx ecx,BYTE PTR [rdi]
   11.75  jae L2                                1.00  sub ecx,0x30
   10.77  movzx esi,BYTE PTR [rdi+rax*1]        1.00  cmp cl,0x9
   10.77  sub esi,0x30                          1.00  ja L2
   10.77  mov r8,0x0                            1.00  movabs r10,0x1999999999999999
   10.77  cmp sil,0xa                           1.00  lea r8,[rdi+0x1]
   10.77  setb r8b                              1.00  add rdi,rsi
   10.77  mov rsi,r8                            1.00  xor esi,esi
   10.77  jmp L3                                1.00  nop DWORD PTR [rax]
L2:                                         L1:
    0.98  mov rsi,0x0                          10.75  lea rax,[rsi+rsi*4]
L3:                                            10.75  movzx ecx,cl
   11.75  cmp sil,0x0                          10.75  lea rsi,[rcx+rax*2]
   11.75  je L4                                10.75  cmp rdi,r8
   10.77  movzx esi,BYTE PTR [rdi+rax*1]       10.75  je L4
   10.77  sub esi,0x30                          9.77  movzx eax,BYTE PTR [r8]
   10.77  movabs r8,0x1999999999999999          9.77  cmp r10,rsi
   10.77  mov r9,0x0                            9.77  lea ecx,[rax-0x30]
   10.77  cmp rcx,r8                            9.77  setb al
   10.77  sete r9b                              9.77  cmp cl,0x9
   10.77  mov r8,0x0                            9.77  seta r9b
   10.77  cmp sil,0x6                           9.77  or al,r9b
   10.77  setb r8b                              9.77  jne L3
   10.77  and r9d,r8d                           9.77  add r8,0x1
   10.77  movabs rsi,0x1999999999999999         9.77  cmp rsi,r10
   10.77  mov r8,0x0                            9.77  jne L1
   10.77  cmp rcx,rsi                           0.02  cmp cl,0x5
   10.77  setb r8b                              0.02  jbe L1
   10.77  or r8d,r9d                        L2:
   10.77  mov rsi,r8                            0.02  ret
   10.77  jmp L5                            L3:
L4:                                                   xor eax,eax
    0.98  mov rsi,0x0                                 ret
L5:                                                   nop DWORD PTR [rax+rax*1+0x0]
   11.75  cmp sil,0x0                       L4:
   11.75  je L6                                 0.98  mov QWORD PTR [rdx],rsi
   10.75  mov rsi,0xa                           0.98  mov eax,0x1
   10.75  imul rcx,rsi                          0.98  ret
   10.75  movzx esi,BYTE PTR [rdi+rax*1]              cs nop WORD PTR [rax+rax*1+0x0]
   10.75  sub esi,0x30                                nop DWORD PTR [rax+rax*1+0x0]
   10.75  movzx esi,sil
   10.75  add rcx,rsi
   10.75  add rax,0x1
   10.75  jmp L1
L6:
    1.00  mov rsi,0x0
    1.00  mov rdi,0x0
    1.00  cmp rsi,rdx
    1.00  setb dil
    1.00  mov rsi,0x0
    1.00  cmp rax,rdx
    1.00  sete sil
    1.00  and edi,esi
    1.00  cmp dil,0x0
    1.00  je L7
    0.98  mov rdx,rcx
    0.98  jmp L8
L7:
    0.02  mov eax,0x0
    0.02  ret
L8:
    0.98  mov eax,0x1
    0.98  ret
```

`code` in bench/programs.toml is `7a05f2fdad7c423a` for this machine code.
