# insertion_sort: a short loop inside a loop, on one buffer

2026-12-24 15:44 UTC, commit 9df89c43d  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone. gcc steps a pointer where we have an index.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 64 | 46.49 (48.83) | 41.44 (44.30) | 41.32 (44.10) | 50.71 (51.77) |
| 1,024 | 275.04 (394.11) | 265.76 (302.17) | 251.45 (297.16) | 372.20 (421.78) |
| instructions | 136.64 | 136.55 | 136.55 | 107.39 |
| bytes of code | 127 | 81 | 81 | 84 |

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
Heather                                     gcc -O2
L1:                                             0.02  test rsi,rsi
    0.02  mov eax,0x0                           0.02  je L4
    0.02  cmp rax,rdx                           0.02  mov ecx,DWORD PTR [rdi]
    0.02  jae L7                                0.02  mov r9,rdi
L2:                                             0.02  xor r10d,r10d
    1.00  mov ecx,DWORD PTR [rdi+rax*4]         0.02  nop DWORD PTR [rax]
    1.00  mov r8,rax                        L1:
    1.00  cmp rax,0x0                           0.06  mov r8,rdi
    1.00  je L4                             L2:
L3:                                             1.00  add r10,0x1
   16.52  lea r9,[rax-0x1]                      1.00  mov DWORD PTR [r8],ecx
   16.52  mov r10d,DWORD PTR [rdi+r9*4]         1.00  add r9,0x4
   16.52  cmp ecx,r10d                          1.00  cmp rsi,r10
   16.52  jae L5                                1.00  je L4
   15.58  mov DWORD PTR [rdi+rax*4],r10d        0.98  mov ecx,DWORD PTR [r9]
   15.58  mov rax,r9                            0.98  mov rax,r9
   15.58  cmp rax,0x0                           0.98  nop DWORD PTR [rax+0x0]
   15.58  jne L3                            L3:
L4:                                            16.52  mov edx,DWORD PTR [rax-0x4]
    0.06  mov DWORD PTR [rdi+rax*4],ecx        16.52  mov r8,rax
    0.06  lea rax,[r8+0x1]                     16.52  cmp ecx,edx
    0.06  jmp L6                               16.52  jae L2
L5:                                            15.58  mov DWORD PTR [rax],edx
    0.94  mov DWORD PTR [rdi+rax*4],ecx        15.58  sub rax,0x4
    0.94  lea rax,[r8+0x1]                     15.58  cmp rax,rdi
L6:                                            15.58  jne L3
    1.00  cmp rax,rdx                           0.05  jmp L1
    1.00  jb L2                                       nop WORD PTR [rax+rax*1+0x0]
L7:                                         L4:
    0.02  mov rax,rdi                           0.02  ret
    0.02  mov rdx,rsi                                 cs nop WORD PTR [rax+rax*1+0x0]
    0.02  ret                                         nop DWORD PTR [rax+rax*1+0x0]
L8:
    0.02  mov eax,0x0
    0.02  cmp rdx,rsi
    0.02  setbe al
    0.02  ret
a call starts here:
    0.02  call L8
    0.02  cmp eax,0x0
    0.02  jne L1
          ud2
          nop
```

`instructions` in bench/programs.toml is 136.64 for this machine code.
