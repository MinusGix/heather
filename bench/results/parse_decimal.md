# parse_decimal: short inputs, and an answer with two shapes

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load. The test for a number that is too large is made of 0s and 1s, which takes 15 of the 26 instructions for a digit.

Cycles for one number: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 600 | 43.55 (45.27) | 32.27 (35.55) | 33.07 (37.31) | 24.12 (31.73) |
| 20,000 | 70.80 (99.78) | 58.43 (79.72) | 57.71 (83.15) | 51.78 (65.77) |
| 600,000 | 71.65 (107.26) | 64.79 (117.64) | 64.91 (96.80) | 59.71 (72.83) |
| instructions | 309.52 | 176.17 | 176.17 | 141.14 |
| bytes of code | 215 | 113 | 113 | 78 |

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
L1:                                             1.00  xor eax,eax
    1.00  mov rax,0x0                           1.00  test rsi,rsi
    1.00  mov rcx,0x0                           1.00  je L2
L2:                                             1.00  movzx ecx,BYTE PTR [rdi]
   11.75  cmp rax,rdx                           1.00  sub ecx,0x30
   11.75  jae L3                                1.00  cmp cl,0x9
   10.77  movzx esi,BYTE PTR [rdi+rax*1]        1.00  ja L2
   10.77  sub esi,0x30                          1.00  movabs r10,0x1999999999999999
   10.77  cmp sil,0xa                           1.00  lea r8,[rdi+0x1]
   10.77  jae L3                                1.00  add rdi,rsi
   10.77  movabs r8,0x1999999999999999          1.00  xor esi,esi
   10.77  mov r9,0x0                            1.00  nop DWORD PTR [rax]
   10.77  cmp rcx,r8                        L1:
   10.77  sete r9b                             10.75  lea rax,[rsi+rsi*4]
   10.77  mov r8,0x0                           10.75  movzx ecx,cl
   10.77  cmp sil,0x6                          10.75  lea rsi,[rcx+rax*2]
   10.77  setb r8b                             10.75  cmp rdi,r8
   10.77  and r9d,r8d                          10.75  je L4
   10.77  movabs r8,0x1999999999999999          9.77  movzx eax,BYTE PTR [r8]
   10.77  mov r10,0x0                           9.77  cmp r10,rsi
   10.77  cmp rcx,r8                            9.77  lea ecx,[rax-0x30]
   10.77  setb r10b                             9.77  setb al
   10.77  or r10d,r9d                           9.77  cmp cl,0x9
   10.77  cmp r10b,0x0                          9.77  seta r9b
   10.77  je L3                                 9.77  or al,r9b
   10.75  add rax,0x1                           9.77  jne L3
   10.75  mov r8,0xa                            9.77  add r8,0x1
   10.75  imul rcx,r8                           9.77  cmp rsi,r10
   10.75  movzx esi,sil                         9.77  jne L1
   10.75  add rcx,rsi                           0.02  cmp cl,0x5
   10.75  jmp L2                                0.02  jbe L1
L3:                                         L2:
    1.00  cmp rdx,0x0                           0.02  ret
    1.00  je L4                             L3:
    1.00  cmp rax,rdx                                 xor eax,eax
    1.00  jne L4                                      ret
    0.98  mov rdx,rcx                                 nop DWORD PTR [rax+rax*1+0x0]
    0.98  jmp L5                            L4:
L4:                                             0.98  mov QWORD PTR [rdx],rsi
    0.02  mov eax,0x0                           0.98  mov eax,0x1
    0.02  ret                                   0.98  ret
L5:                                                   cs nop WORD PTR [rax+rax*1+0x0]
    0.98  mov eax,0x1                                 nop DWORD PTR [rax+rax*1+0x0]
    0.98  ret
L6:
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  call L6
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `4b4909cdc17858d0` for this machine code.
