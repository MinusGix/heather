# automaton: the inner loop of a regular expression, where each load says where the next one is

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written. We have two instructions more, and they cost nothing.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 7.25 (7.08–7.30) | 7.13 (6.93–7.13) | 7.04 (7.03–7.13) | 8.78 (8.63–8.93) |
| 524,288 | 7.40 (7.39–7.40) | 7.22 (7.03–7.23) | 7.13 (7.11–7.15) | 9.02 (8.77–9.03) |
| 16,777,216 | 7.45 (7.40–7.49) | 7.30 (7.21–7.31) | 7.24 (7.11–7.30) | 9.12 (8.97–9.15) |
| instructions | 13.03 | 11.01 | 11.01 | 16.01 |
| bytes of code | 219 | 78 | 78 | 108 |

## Heather

```heather
// The longest match of a regular expression at the start of a text. The automaton is a table: 256 next
// states for each state. State 0 is the end without a match, and those from `accepts` on are matches.
import std::word;

fn automaton(
    table: List<u8>,
    xs: List<u8>,
    n, states, accepts: u64,
    fits: n.toNat() <= xs.len(),
    full: states.toNat() * 256 <= table.len(),
) → u64 {
    let mut state: u64 := 1;
    let mut i: u64 := 0;
    let mut longest: u64 := 0;
    while i < n && state != 0 && state < states {
        state := table[state * 256 + xs[i].resize(64)].resize(64);
        i := i + 1;
        if accepts <= state {
            longest := i;
        }
    }
    longest
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

size_t automaton(const uint8_t (*table)[256], const uint8_t *xs, size_t n, size_t states, size_t accepts) {
    (void)states;  /* Only versions that test each place need to know. */
    size_t state = 1, longest = 0;
    for (size_t i = 0; i < n && state; ) {
        state = table[state][xs[i++]];
        if (state >= accepts) longest = i;
    }
    return longest;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
          int3                                      ·  mov r10,rdi
          int3                                      ·  test rdx,rdx
          int3                                      ·  je L3
          int3                                      ·  xor ecx,ecx
          int3                                      ·  xor edi,edi
          int3                                      ·  mov eax,0x1
          int3                                      ·  nop DWORD PTR [rax+0x0]
          int3                               L1:
          int3                                   1.00  add rcx,0x1
          int3                                   1.00  shl rax,0x8
          int3                                   1.00  movzx r9d,BYTE PTR [rsi+rcx*1-0x1]
          int3                                   1.00  add rax,r10
          int3                                   1.00  movzx eax,BYTE PTR [rax+r9*1]
          int3                                   1.00  cmp rax,r8
          int3                                   1.00  cmovae rdi,rcx
          int3                                   1.00  test rax,rax
          int3                                   1.00  je L2
          int3                                   1.00  cmp rcx,rdx
          int3                                   1.00  jb L1
          int3                               L2:
          int3                                      ·  mov rax,rdi
          int3                                      ·  ret
          int3                                         nop DWORD PTR [rax+rax*1+0x0]
          int3                               L3:
          int3                                         xor edi,edi
          int3                                         mov rax,rdi
          int3                                         ret
          int3                                         xchg ax,ax
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L1:
       ·  mov eax,0x1
       ·  mov ecx,0x0
       ·  mov esi,0x0
       ·  mov r10,QWORD PTR [rsp+0x8]
       ·  cmp rcx,r8
       ·  jae L5
L2:
    1.00  cmp rax,0x0
    1.00  je L3
    1.00  cmp rax,r9
    1.00  jae L4
    1.00  movzx r11d,BYTE PTR [rdx+rcx*1]
    1.00  shl rax,0x8
    1.00  add rax,r11
    1.00  movzx eax,BYTE PTR [rdi+rax*1]
    1.00  add rcx,0x1
    1.00  cmp r10,rax
    1.00  cmovbe rsi,rcx
    1.00  cmp rcx,r8
    1.00  jb L2
       ·  jmp L5
L3:
          mov rax,rsi
          jmp L6
L4:
          mov rax,rsi
          jmp L6
L5:
       ·  mov rax,rsi
L6:
       ·  ret
L7:
       ·  movabs rax,0xffffffffffffff
       ·  mov r10,r9
       ·  shl r10,0x8
       ·  mov r11d,0x0
       ·  cmp r9,rax
       ·  setbe r11b
       ·  mov eax,0x0
       ·  cmp r10,rsi
       ·  setbe al
       ·  and r11d,eax
       ·  mov eax,0x0
       ·  cmp r8,rcx
       ·  setbe al
       ·  and eax,r11d
       ·  ret
a call starts here:
       ·  call L7
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 13.03 for this machine code.
