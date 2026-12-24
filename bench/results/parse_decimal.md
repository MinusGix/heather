# parse_decimal: short inputs, and an answer with two shapes

2026-12-24 04:34 UTC, commit 6d037cb67  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

In each round the digit is loaded three times, and the test, which has five parts joined with `&&` and `||`, passes from one part to the next as a 0 or a 1.

Cycles for one number: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 600 | 79.89 (122.20) | 32.06 (37.18) | 32.29 (35.62) | 23.02 (34.11) |
| 20,000 | 95.25 (156.91) | 65.86 (95.08) | 57.36 (85.41) | 51.67 (61.73) |
| 600,000 | 111.25 (160.45) | 63.72 (91.31) | 64.54 (92.87) | 59.39 (74.42) |
| instructions | 439.81 | 176.17 | 176.17 | 141.14 |
| bytes of code | 302 | 113 | 113 | 78 |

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
Heather                                        gcc -O2
    1.00  call 4023a0 <parse_decimal+0x120>        1.00  xor eax,eax
    1.00  cmp eax,0x0                              1.00  test rsi,rsi
    1.00  jne L1                                   1.00  je L2
          ud2                                      1.00  movzx ecx,BYTE PTR [rdi]
L1:                                                1.00  sub ecx,0x30
    1.00  mov rax,0x0                              1.00  cmp cl,0x9
    1.00  mov rcx,0x0                              1.00  ja L2
L2:                                                1.00  movabs r10,0x1999999999999999
   11.75  cmp rax,rdx                              1.00  lea r8,[rdi+0x1]
   11.75  jae L3                                   1.00  add rdi,rsi
   10.77  movzx esi,BYTE PTR [rdi+rax*1]           1.00  xor esi,esi
   10.77  sub esi,0x30                             1.00  nop DWORD PTR [rax]
   10.77  mov r8,0x0                           L1:
   10.77  cmp sil,0xa                             10.75  lea rax,[rsi+rsi*4]
   10.77  setb r8b                                10.75  movzx ecx,cl
   10.77  mov rsi,r8                              10.75  lea rsi,[rcx+rax*2]
   10.77  jmp L4                                  10.75  cmp rdi,r8
L3:                                               10.75  je L4
    0.98  mov rsi,0x0                              9.77  movzx eax,BYTE PTR [r8]
L4:                                                9.77  cmp r10,rsi
   11.75  cmp sil,0x0                              9.77  lea ecx,[rax-0x30]
   11.75  je L5                                    9.77  setb al
   10.77  movzx esi,BYTE PTR [rdi+rax*1]           9.77  cmp cl,0x9
   10.77  sub esi,0x30                             9.77  seta r9b
   10.77  movabs r8,0x1999999999999999             9.77  or al,r9b
   10.77  mov r9,0x0                               9.77  jne L3
   10.77  cmp rcx,r8                               9.77  add r8,0x1
   10.77  sete r9b                                 9.77  cmp rsi,r10
   10.77  mov r8,0x0                               9.77  jne L1
   10.77  cmp sil,0x6                              0.02  cmp cl,0x5
   10.77  setb r8b                                 0.02  jbe L1
   10.77  and r9d,r8d                          L2:
   10.77  movabs rsi,0x1999999999999999            0.02  ret
   10.77  mov r8,0x0                           L3:
   10.77  cmp rcx,rsi                                    xor eax,eax
   10.77  setb r8b                                       ret
   10.77  or r8d,r9d                                     nop DWORD PTR [rax+rax*1+0x0]
   10.77  mov rsi,r8                           L4:
   10.77  jmp L6                                   0.98  mov QWORD PTR [rdx],rsi
L5:                                                0.98  mov eax,0x1
    0.98  mov rsi,0x0                              0.98  ret
L6:                                                      cs nop WORD PTR [rax+rax*1+0x0]
   11.75  cmp sil,0x0                                    nop DWORD PTR [rax+rax*1+0x0]
   11.75  je L7
   10.75  mov rsi,0xa
   10.75  imul rcx,rsi
   10.75  movzx esi,BYTE PTR [rdi+rax*1]
   10.75  sub esi,0x30
   10.75  movzx esi,sil
   10.75  add rcx,rsi
   10.75  add rax,0x1
   10.75  jmp L2
L7:
    1.00  mov rsi,0x0
    1.00  mov rdi,0x0
    1.00  cmp rsi,rdx
    1.00  setb dil
    1.00  mov rsi,0x0
    1.00  cmp rax,rdx
    1.00  sete sil
    1.00  and edi,esi
    1.00  cmp dil,0x0
    1.00  je L8
    0.98  mov rdx,rcx
    0.98  jmp L9
L8:
    0.02  mov eax,0x0
    0.02  ret
L9:
    0.98  mov eax,0x1
    0.98  ret
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
          xchg ax,ax
```

`code` in bench/programs.toml is `1b42b01f67e87207` for this machine code.
