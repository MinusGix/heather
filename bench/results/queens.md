# queens: a function that calls itself in a loop

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The second call is a loop with a sum in our code, as in gcc's. Before the first call, the words that it gets are moved into the registers for its arguments one by one, where gcc computes them there. **This was written for older machine code, with 57.98 instructions.**

Cycles for one queen: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 8 | 8.95 (8.79–9.03) | 7.49 (6.58–7.53) | 4.44 (4.26–4.49) | 7.58 (7.34–7.66) |
| 10 | 22.00 (21.30–22.39) | 21.01 (20.92–21.19) | 16.06 (15.60–16.73) | 21.08 (19.93–21.67) |
| 12 | 24.64 (23.23–25.20) | 23.95 (23.58–24.15) | 19.95 (19.56–20.20) | 24.80 (24.53–25.43) |
| instructions | 57.01 | 48.57 | 28.93 | 48.82 |
| bytes of code | 283 | 27 | 114 | 26 |

## Heather

```heather
// In how many ways can `n` queens stand on a board of `n` rows, so that none attacks another?
// Each row is a word with a bit for each place.
import std::word;

// workaround: [[loop-around-a-call-of-the-function-itself]]. The second call is the loop over the free places.
// All ways to fill the rows from here on. `down`, `left` and `right` are the places that the queens above attack, and
// `free` are those of this row that are still to be tried.
fn place(all, down, left, right, free, rows: u32) → u64 decreases rows.toNat() * 2 ^ 32 + free.toNat() {
    if some: free != 0 {
        let queen := free & (0 - free);
        let here: u64 := if more: 1 < rows {
            let down := down | queen;
            let left := (left | queen) << 1;
            let right := (right | queen) >> 1;
            place(all, down, left, right, all & (down | left | right).complement(), rows - 1)
        } else {
            1
        };
        here + place(all, down, left, right, free & (free - 1), rows)
    } else {
        0
    }
}

fn queens(n: u32) → u64 {
    let all: u32 := (1 << n) - 1;
    place(all, 0, 0, 0, all, n)
}
```

## C

```c
#include <stdint.h>

static uint64_t place(uint32_t all, uint32_t down, uint32_t left, uint32_t right, uint32_t rows) {
    uint64_t count = 0;
    for (uint32_t free = all & ~(down | left | right); free; free &= free - 1) {
        uint32_t queen = free & -free;
        count += rows <= 1 ? 1 : place(all, down | queen, (left | queen) << 1, (right | queen) >> 1, rows - 1);
    }
    return count;
}

uint64_t queens(uint32_t n) { return place((1u << n) - 1, 0, 0, 0, n); }
```

## Machine code

In front of each instruction is how often it runs for one queen. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
L1:                                            0.01  mov r8d,edi
    0.98  sub rsp,0x40                         0.01  mov edi,0x1
    0.98  mov rax,r9                           0.01  xor edx,edx
    0.98  sub eax,0x1                          0.01  xor esi,esi
    0.98  mov r10d,0x0                         0.01  mov ecx,r8d
    0.98  mov QWORD PTR [rsp],rbx              0.01  shl edi,cl
    0.98  mov QWORD PTR [rsp+0x8],rbp          0.01  xor ecx,ecx
    0.98  mov QWORD PTR [rsp+0x10],r12         0.01  sub edi,0x1
    0.98  mov QWORD PTR [rsp+0x18],r13         0.01  jmp <place>
    0.98  mov QWORD PTR [rsp+0x20],r14               nop DWORD PTR [rax+rax*1+0x0]
    0.98  mov QWORD PTR [rsp+0x28],r15        48.51  in place
    0.98  mov QWORD PTR [rsp+0x30],rdi
    0.98  mov QWORD PTR [rsp+0x38],rax
    0.98  mov rbx,r8
    0.98  mov rbp,r9
    0.98  mov r12,r10
    0.98  mov r13,rsi
    0.98  mov r14,rdx
    0.98  mov r15,rcx
    0.98  cmp ebx,0x0
    0.98  je L5
L2:
    1.00  cmp ebp,0x1
    1.00  jbe L3
    0.97  mov eax,0x0
    0.97  sub eax,ebx
    0.97  and eax,ebx
    0.97  mov rsi,r13
    0.97  or esi,eax
    0.97  mov rdx,r14
    0.97  or edx,eax
    0.97  shl edx,1
    0.97  or eax,r15d
    0.97  shr eax,1
    0.97  mov rcx,rsi
    0.97  or ecx,edx
    0.97  or ecx,eax
    0.97  not ecx
    0.97  and ecx,DWORD PTR [rsp+0x30]
    0.97  mov rdi,QWORD PTR [rsp+0x30]
    0.97  mov r8,rcx
    0.97  mov rcx,rax
    0.97  mov r9,QWORD PTR [rsp+0x38]
    0.97  call L1
    0.97  jmp L4
L3:
    0.03  mov eax,0x1
L4:
    1.00  add r12,rax
    1.00  mov rax,rbx
    1.00  sub eax,0x1
    1.00  and ebx,eax
    1.00  cmp ebx,0x0
    1.00  jne L2
L5:
    0.98  mov rbx,QWORD PTR [rsp]
    0.98  mov rbp,QWORD PTR [rsp+0x8]
    0.98  mov r13,QWORD PTR [rsp+0x18]
    0.98  mov r14,QWORD PTR [rsp+0x20]
    0.98  mov r15,QWORD PTR [rsp+0x28]
    0.98  mov rax,r12
    0.98  mov r12,QWORD PTR [rsp+0x10]
    0.98  add rsp,0x40
    0.98  ret
a call starts here:
    0.01  mov eax,edi
    0.01  cmp rax,0x20
    0.01  jae L6
    0.01  mov rcx,rdi
    0.01  mov eax,0x1
    0.01  shl eax,cl
    0.01  jmp L7
L6:
          mov eax,0x0
L7:
    0.01  sub eax,0x1
    0.01  mov esi,0x0
    0.01  mov edx,0x0
    0.01  mov ecx,0x0
    0.01  mov r8,rax
    0.01  mov r9,rdi
    0.01  mov rdi,rax
    0.01  call L1
    0.01  ret
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 57.01 for this machine code.
