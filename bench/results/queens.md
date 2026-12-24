# queens: a function that calls itself in a loop

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One queen after the other is tried with a call, where gcc has a loop. So we make twice as many calls, and each saves and fetches up to eight words. [A loop around the recursion](../../issues/loop-around-a-call-of-the-function-itself.md) is refused today. [A jump for the last call](../../issues/optimizer-last-call-is-a-jump.md) takes 9.3 cycles by hand, in place of 12.8.

Cycles for one queen: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 8 | 13.34 (10.18–15.35) | 7.48 (7.46–7.58) | 4.50 (4.39–4.50) | 7.98 (7.83–8.21) |
| 10 | 26.48 (25.69–28.91) | 20.40 (19.77–21.19) | 16.46 (15.87–16.87) | 21.30 (20.72–22.27) |
| 12 | 29.23 (28.35–32.62) | 23.73 (22.74–24.17) | 19.77 (19.61–20.27) | 25.07 (24.80–25.39) |
| instructions | 60.94 | 48.57 | 28.93 | 48.82 |
| bytes of code | 293 | 27 | 114 | 26 |

## Heather

```heather
// In how many ways can `n` queens stand on a board of `n` rows, so that none attacks another?
// Each row is a word with a bit for each place.
import std::word;
import native::native;
import native::forms;

// workaround: [[loop-around-a-call-of-the-function-itself]]. The second call is the loop over the free places.
// All ways to fill the rows from here on. `down`, `left` and `right` are the places that the queens above attack, and
// `free` are those of this row that are still to be tried.
fn place(all, down, left, right, free, rows: u32) → u64 decreases rows.toNat() * 2 ^ 32 + free.toNat() {
    if some: free != 0 {
        let queen = free & (0 - free);
        let here: u64 = if more: 1 < rows {
            let down = down | queen;
            let left = (left | queen) << 1;
            let right = (right | queen) >> 1;
            place(all, down, left, right, all & (down | left | right).complement(), rows - 1)
        } else {
            1
        };
        here + place(all, down, left, right, free & (free - 1), rows)
    } else {
        0
    }
}

fn place::native → Native(place) { by read }

register native place::native;

fn queens(n: u32) → u64 {
    let all: u32 = (1 << n) - 1;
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
Heather                                      gcc -O2
L1:                                              0.01  mov r8d,edi
    1.98  sub rsp,0x40                           0.01  mov edi,0x1
    1.98  cmp r8d,0x0                            0.01  xor edx,edx
    1.98  jne L2                                 0.01  xor esi,esi
    0.98  mov eax,0x0                            0.01  mov ecx,r8d
    0.98  jmp L5                                 0.01  shl edi,cl
L2:                                              0.01  xor ecx,ecx
    1.00  cmp r9d,0x1                            0.01  sub edi,0x1
    1.00  jbe L3                                 0.01  jmp <place>
    0.97  mov eax,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
    0.97  sub eax,r8d                           48.51  in place
    0.97  and eax,r8d
    0.97  mov r10,rsi
    0.97  or r10d,eax
    0.97  mov r11,rdx
    0.97  or r11d,eax
    0.97  shl r11d,1
    0.97  or eax,ecx
    0.97  shr eax,1
    0.97  mov QWORD PTR [rsp+0x8],r15
    0.97  mov r15,r10
    0.97  or r15d,r11d
    0.97  or r15d,eax
    0.97  not r15d
    0.97  and r15d,edi
    0.97  mov QWORD PTR [rsp+0x10],r14
    0.97  mov r14,r9
    0.97  sub r14d,0x1
    0.97  mov QWORD PTR [rsp],r8
    0.97  mov QWORD PTR [rsp+0x18],rdi
    0.97  mov QWORD PTR [rsp+0x20],rsi
    0.97  mov QWORD PTR [rsp+0x28],rdx
    0.97  mov QWORD PTR [rsp+0x30],rcx
    0.97  mov QWORD PTR [rsp+0x38],r9
    0.97  mov rsi,r10
    0.97  mov rdx,r11
    0.97  mov rcx,rax
    0.97  mov r8,r15
    0.97  mov r9,r14
    0.97  call L1
    0.97  mov r8,QWORD PTR [rsp]
    0.97  mov rdi,QWORD PTR [rsp+0x18]
    0.97  mov rsi,QWORD PTR [rsp+0x20]
    0.97  mov rdx,QWORD PTR [rsp+0x28]
    0.97  mov rcx,QWORD PTR [rsp+0x30]
    0.97  mov r9,QWORD PTR [rsp+0x38]
    0.97  mov r14,QWORD PTR [rsp+0x10]
    0.97  mov r15,QWORD PTR [rsp+0x8]
    0.97  jmp L4
L3:
    0.03  mov eax,0x1
L4:
    1.00  mov r10,r8
    1.00  sub r10d,0x1
    1.00  and r8d,r10d
    1.00  mov QWORD PTR [rsp],rax
    1.00  call L1
    1.00  mov rcx,rax
    1.00  mov rax,QWORD PTR [rsp]
    1.00  add rax,rcx
L5:
    1.98  add rsp,0x40
    1.98  ret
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
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`instructions` in bench/programs.toml is 60.94 for this machine code.
