# insertion_sort: a short loop inside a loop, on one buffer

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

A store right after the inner loop can't be read. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 64 | 86.77 (97.94) | 43.23 (43.78) | 29.36 (44.65) | 49.93 (55.39) |
| 1,024 | 1064.54 (2246.45) | 266.50 (324.55) | 253.44 (346.39) | 371.56 (398.08) |
| instructions | 473.88 | 136.55 | 136.55 | 107.39 |
| bytes of code | 227 | 81 | 81 | 84 |

## Heather

```heather
// Insertion sort in place.
import std::word;
import std::data::list::buffer;

fn insertion_sort(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n {
        let x = a[i];
        let mut j = i;
        while j <= i && j > 0 && a[j - 1] > x {
            a[j] := a[j - 1];
            j := j - 1;
        }
        if j < n {
            a[j] := x;
        }
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void insertion_sort(uint32_t *xs, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t x = xs[i];
        size_t j = i;
        while (j > 0 && xs[j - 1] > x) {
            xs[j] = xs[j - 1];
            j--;
        }
        xs[j] = x;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
    0.02  sub rsp,0x10                           0.02  test rsi,rsi
    0.02  mov rax,0x0                            0.02  je L4
L1:                                              0.02  mov ecx,DWORD PTR [rdi]
    1.02  cmp rax,rdx                            0.02  mov r9,rdi
    1.02  jae L8                                 0.02  xor r10d,r10d
    1.00  mov rcx,rax                            0.02  nop DWORD PTR [rax]
    1.00  add rcx,0x1                        L1:
    1.00  mov r8d,DWORD PTR [rdi+rax*4]          0.06  mov r8,rdi
    1.00  mov r9,rax                         L2:
L2:                                              1.00  add r10,0x1
   16.58  mov r10,0x0                            1.00  mov DWORD PTR [r8],ecx
   16.58  cmp rax,r9                             1.00  add r9,0x4
   16.58  setbe r10b                             1.00  cmp rsi,r10
   16.58  mov r11,0x0                            1.00  je L4
   16.58  mov QWORD PTR [rsp+0x8],rsi            0.98  mov ecx,DWORD PTR [r9]
   16.58  mov rsi,0x0                            0.98  mov rax,r9
   16.58  cmp r11,rax                            0.98  nop DWORD PTR [rax+0x0]
   16.58  setb sil                           L3:
   16.58  and r10d,esi                          16.52  mov edx,DWORD PTR [rax-0x4]
   16.58  cmp r10b,0x0                          16.52  mov r8,rax
   16.58  je L3                                 16.52  cmp ecx,edx
   16.52  mov rsi,rax                           16.52  jae L2
   16.52  sub rsi,0x1                           15.58  mov DWORD PTR [rax],edx
   16.52  mov esi,DWORD PTR [rdi+rsi*4]         15.58  sub rax,0x4
   16.52  mov r10,0x0                           15.58  cmp rax,rdi
   16.52  cmp r8d,esi                           15.58  jne L3
   16.52  setb r10b                              0.05  jmp L1
   16.52  mov rsi,r10                                  nop WORD PTR [rax+rax*1+0x0]
   16.52  jmp L4                             L4:
L3:                                              0.02  ret
    0.06  mov rsi,0x0                                  cs nop WORD PTR [rax+rax*1+0x0]
L4:                                                    nop DWORD PTR [rax+rax*1+0x0]
   16.58  cmp sil,0x0
   16.58  je L5
   15.58  mov rsi,rax
   15.58  sub rsi,0x1
   15.58  mov r10d,DWORD PTR [rdi+rsi*4]
   15.58  mov DWORD PTR [rdi+rax*4],r10d
   15.58  mov rax,rsi
   15.58  mov rsi,QWORD PTR [rsp+0x8]
   15.58  jmp L2
L5:
    1.00  mov rsi,rdi
    1.00  mov rdi,QWORD PTR [rsp+0x8]
    1.00  cmp rax,rdx
    1.00  jae L6
    1.00  mov DWORD PTR [rsi+rax*4],r8d
    1.00  mov rax,rdi
    1.00  mov rdi,rsi
    1.00  mov rsi,rax
    1.00  jmp L7
L6:
          mov rax,rdi
          mov rdi,rsi
          mov rsi,rax
L7:
    1.00  mov rax,rcx
    1.00  jmp L1
L8:
    0.02  mov rax,rdi
    0.02  mov rdx,rsi
    0.02  add rsp,0x10
    0.02  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `18687776631e86d2` for this machine code.
