# parse_decimal: short inputs, and an answer with two shapes

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice. In each round the digit is loaded three or four times, and the test, which has five parts joined with `&&` and `||`, passes from one part to the next as a 0 or a 1.

Cycles for one number: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 600 | 183.34 (188.87) | 28.92 (30.59) | 28.77 (31.85) | 21.39 (23.30) |
| 20,000 | 207.96 (258.26) | 50.80 (53.87) | 50.98 (54.51) | 47.20 (49.74) |
| 600,000 | 239.46 (247.26) | 60.39 (61.79) | 60.87 (62.83) | 56.80 (57.46) |
| instructions | 1222.62 | 176.17 | 176.17 | 141.14 |
| bytes of code | 662 | 113 | 113 | 78 |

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
Heather                                      gcc -O2
    1.00  mov rax,0x0                            1.00  xor eax,eax
    1.00  mov rcx,0x0                            1.00  test rsi,rsi
L1:                                              1.00  je L2
   11.75  cmp rax,rdx                            1.00  movzx ecx,BYTE PTR [rdi]
   11.75  jae L2                                 1.00  sub ecx,0x30
   10.77  movzx esi,BYTE PTR [rdi+rax*1]         1.00  cmp cl,0x9
   10.77  sub esi,0x30                           1.00  ja L2
   10.77  mov r8,0x0                             1.00  movabs r10,0x1999999999999999
   10.77  cmp sil,0xa                            1.00  lea r8,[rdi+0x1]
   10.77  setb r8b                               1.00  add rdi,rsi
   10.77  mov rsi,r8                             1.00  xor esi,esi
   10.77  jmp L3                                 1.00  nop DWORD PTR [rax]
L2:                                          L1:
    0.98  mov rsi,0x0                           10.75  lea rax,[rsi+rsi*4]
L3:                                             10.75  movzx ecx,cl
   11.75  cmp sil,0x0                           10.75  lea rsi,[rcx+rax*2]
   11.75  je L4                                 10.75  cmp rdi,r8
   10.77  movzx r8d,BYTE PTR [rdi+rax*1]        10.75  je L4
   10.77  sub r8d,0x30                           9.77  movzx eax,BYTE PTR [r8]
   10.77  movabs r9,0x1999999999999999           9.77  cmp r10,rsi
   10.77  mov r10,0x0                            9.77  lea ecx,[rax-0x30]
   10.77  cmp rcx,r9                             9.77  setb al
   10.77  sete r10b                              9.77  cmp cl,0x9
   10.77  mov r9,0x0                             9.77  seta r9b
   10.77  cmp r8b,0x6                            9.77  or al,r9b
   10.77  setb r9b                               9.77  jne L3
   10.77  and r10d,r9d                           9.77  add r8,0x1
   10.77  movabs r8,0x1999999999999999           9.77  cmp rsi,r10
   10.77  mov r9,0x0                             9.77  jne L1
   10.77  cmp rcx,r8                             0.02  cmp cl,0x5
   10.77  setb r9b                               0.02  jbe L1
   10.77  or r9d,r10d                        L2:
L4:                                              0.02  ret
   11.75  cmp sil,0x0                        L3:
   11.75  je L5                                        xor eax,eax
   10.77  movzx esi,BYTE PTR [rdi+rax*1]               ret
   10.77  sub esi,0x30                                 nop DWORD PTR [rax+rax*1+0x0]
   10.77  movabs r8,0x1999999999999999       L4:
   10.77  mov r9,0x0                             0.98  mov QWORD PTR [rdx],rsi
   10.77  cmp rcx,r8                             0.98  mov eax,0x1
   10.77  sete r9b                               0.98  ret
   10.77  mov r8,0x0                                   cs nop WORD PTR [rax+rax*1+0x0]
   10.77  cmp sil,0x6                                  nop DWORD PTR [rax+rax*1+0x0]
   10.77  setb r8b
   10.77  and r9d,r8d
   10.77  movabs rsi,0x1999999999999999
   10.77  mov r8,0x0
   10.77  cmp rcx,rsi
   10.77  setb r8b
   10.77  or r8d,r9d
   10.77  mov rsi,r8
   10.77  jmp L6
L5:
    0.98  mov rsi,0x0
L6:
   11.75  cmp sil,0x0
   11.75  je L7
   10.75  mov rsi,0xa
   10.75  imul rcx,rsi
   10.75  movzx esi,BYTE PTR [rdi+rax*1]
   10.75  sub esi,0x30
   10.75  movzx esi,sil
   10.75  add rcx,rsi
   10.75  add rax,0x1
   10.75  jmp L1
L7:
    1.00  mov rcx,0x0
    1.00  mov rsi,0x0
L8:
   11.75  cmp rcx,rdx
   11.75  jae L9
   10.77  movzx r8d,BYTE PTR [rdi+rcx*1]
   10.77  sub r8d,0x30
   10.77  mov r9,0x0
   10.77  cmp r8b,0xa
   10.77  setb r9b
   10.77  mov r8,r9
   10.77  jmp L10
L9:
    0.98  mov r8,0x0
L10:
   11.75  cmp r8b,0x0
   11.75  je L11
   10.77  movzx r9d,BYTE PTR [rdi+rcx*1]
   10.77  sub r9d,0x30
   10.77  movabs r10,0x1999999999999999
   10.77  mov r11,0x0
   10.77  cmp rsi,r10
   10.77  sete r11b
   10.77  mov r10,0x0
   10.77  cmp r9b,0x6
   10.77  setb r10b
   10.77  and r11d,r10d
   10.77  movabs r9,0x1999999999999999
   10.77  mov r10,0x0
   10.77  cmp rsi,r9
   10.77  setb r10b
   10.77  or r10d,r11d
L11:
   11.75  cmp r8b,0x0
   11.75  je L12
   10.77  movzx r8d,BYTE PTR [rdi+rcx*1]
   10.77  sub r8d,0x30
   10.77  movabs r9,0x1999999999999999
   10.77  mov r10,0x0
   10.77  cmp rsi,r9
   10.77  sete r10b
   10.77  mov r9,0x0
   10.77  cmp r8b,0x6
   10.77  setb r9b
   10.77  and r10d,r9d
   10.77  movabs r8,0x1999999999999999
   10.77  mov r9,0x0
   10.77  cmp rsi,r8
   10.77  setb r9b
   10.77  or r9d,r10d
   10.77  mov r8,r9
   10.77  jmp L13
L12:
    0.98  mov r8,0x0
L13:
   11.75  cmp r8b,0x0
   11.75  je L14
   10.75  mov r8,0xa
   10.75  imul rsi,r8
   10.75  movzx r8d,BYTE PTR [rdi+rcx*1]
   10.75  sub r8d,0x30
   10.75  movzx r8d,r8b
   10.75  add rsi,r8
   10.75  add rcx,0x1
   10.75  jmp L8
L14:
    1.00  mov rcx,rsi
    1.00  mov rsi,0x0
    1.00  mov rdi,0x0
    1.00  cmp rsi,rdx
    1.00  setb dil
    1.00  mov rsi,0x0
    1.00  cmp rax,rdx
    1.00  sete sil
    1.00  and edi,esi
    1.00  cmp dil,0x0
    1.00  je L15
    0.98  mov rdx,rcx
    0.98  jmp L16
L15:
    0.02  mov eax,0x0
    0.02  ret
L16:
    0.98  mov eax,0x1
    0.98  ret
          cs nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `396c71c70895e2ef` for this machine code.
