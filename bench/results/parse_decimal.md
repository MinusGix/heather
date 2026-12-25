# parse_decimal: short inputs, and an answer with two shapes

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load, and 13 instructions for a digit, where gcc has 16. In the first cache the same code takes [31 to 49 cycles, depending on where it starts](../../issues/native-loop-placement.md). The second part of the test for a number that is too large is behind a jump of its own, since only the largest numbers need it. That puts two jumps in the way of each digit, and gcc's code has one. With more than 300 numbers, the processor can't remember all of them any more, and [ours gets slow first](../../issues/optimizer-infers-from-a-processor-model.md#two-findings-from-the-race-for-the-optimizer). **This was written for older machine code, with 159.83 instructions.**

Cycles for one number: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 600 | 33.38 (30.38–61.44) | 33.05 (32.91–33.20) | 33.15 (32.84–33.34) | 24.84 (24.19–25.48) |
| 20,000 | 61.56 (56.67–67.29) | 56.86 (55.76–58.10) | 56.63 (56.12–56.69) | 50.37 (49.22–52.31) |
| 600,000 | 68.57 (65.55–77.12) | 62.46 (60.97–64.10) | 63.19 (61.70–64.41) | 57.02 (55.30–61.21) |
| instructions | 149.06 | 176.17 | 176.17 | 141.14 |
| bytes of code | 167 | 113 | 113 | 78 |

## Heather

```heather
// Read a decimal number: digits up to the end, and nothing else. `None` if
// there is something else, or if the number doesn't fit.
import std::word;

fn parse_decimal(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()) → Option<u64> {
    let mut i := 0;
    let mut total: u64 := 0;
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
    1.00  movabs rax,0x1999999999999999         1.00  test rsi,rsi
    1.00  mov ecx,0x0                           1.00  je L2
    1.00  mov esi,0x0                           1.00  movzx ecx,BYTE PTR [rdi]
    1.00  cmp rcx,rdx                           1.00  sub ecx,0x30
    1.00  jae L4                                1.00  cmp cl,0x9
L2:                                             1.00  ja L2
   10.77  movzx r8d,BYTE PTR [rdi+rcx*1]        1.00  movabs r10,0x1999999999999999
   10.77  sub r8d,0x30                          1.00  lea r8,[rdi+0x1]
   10.77  cmp r8b,0xa                           1.00  add rdi,rsi
   10.77  jae L5                                1.00  xor esi,esi
   10.77  cmp rsi,rax                           1.00  nop DWORD PTR [rax]
   10.77  jb L3                             L1:
    0.02  cmp rsi,rax                          10.75  lea rax,[rsi+rsi*4]
    0.02  jne L5                               10.75  movzx ecx,cl
    0.02  cmp r8b,0x6                          10.75  lea rsi,[rcx+rax*2]
    0.02  jae L5                               10.75  cmp rdi,r8
L3:                                            10.75  je L4
   10.75  add rcx,0x1                           9.77  movzx eax,BYTE PTR [r8]
   10.75  imul rsi,rsi,0xa                      9.77  cmp r10,rsi
   10.75  movzx r8d,r8b                         9.77  lea ecx,[rax-0x30]
   10.75  add rsi,r8                            9.77  setb al
   10.75  cmp rcx,rdx                           9.77  cmp cl,0x9
   10.75  jb L2                                 9.77  seta r9b
L4:                                             9.77  or al,r9b
    0.98  cmp rdx,0x0                           9.77  jne L3
    0.98  je L5                                 9.77  add r8,0x1
    0.98  cmp rcx,rdx                           9.77  cmp rsi,r10
    0.98  jne L5                                9.77  jne L1
    0.98  mov rdx,rsi                           0.02  cmp cl,0x5
    0.98  jmp L6                                0.02  jbe L1
L5:                                         L2:
    0.02  mov eax,0x0                           0.02  ret
    0.02  ret                               L3:
L6:                                                   xor eax,eax
    0.98  mov eax,0x1                                 ret
    0.98  ret                                         nop DWORD PTR [rax+rax*1+0x0]
L7:                                         L4:
    1.00  mov eax,0x0                           0.98  mov QWORD PTR [rdx],rsi
    1.00  cmp rdx,rsi                           0.98  mov eax,0x1
    1.00  setbe al                              0.98  ret
    1.00  ret                                         cs nop WORD PTR [rax+rax*1+0x0]
a call starts here:                                   nop DWORD PTR [rax+rax*1+0x0]
    1.00  call L7
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 149.06 for this machine code.
