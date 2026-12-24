# insertion_sort: a short loop inside a loop, on one buffer

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test of the inner loop has three parts and is made with 0s and 1s. In each round a register goes to the stack and back, and the word is loaded twice: once for the test and once to move it.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 64 | 84.64 (88.19) | 42.47 (44.87) | 43.32 (43.89) | 50.26 (51.40) |
| 1,024 | 1088.39 (1095.76) | 245.33 (282.62) | 235.38 (317.92) | 371.71 (374.95) |
| instructions | 473.98 | 136.55 | 136.55 | 107.39 |
| bytes of code | 257 | 81 | 81 | 84 |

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
L1:                                              0.02  test rsi,rsi
    0.02  sub rsp,0x10                           0.02  je L4
    0.02  mov rax,0x0                            0.02  mov ecx,DWORD PTR [rdi]
L2:                                              0.02  mov r9,rdi
    1.02  cmp rax,rdx                            0.02  xor r10d,r10d
    1.02  jae L9                                 0.02  nop DWORD PTR [rax]
    1.00  mov rcx,rax                        L1:
    1.00  add rcx,0x1                            0.06  mov r8,rdi
    1.00  mov r8d,DWORD PTR [rdi+rax*4]      L2:
    1.00  mov r9,rax                             1.00  add r10,0x1
L3:                                              1.00  mov DWORD PTR [r8],ecx
   16.58  mov r10,0x0                            1.00  add r9,0x4
   16.58  cmp rax,r9                             1.00  cmp rsi,r10
   16.58  setbe r10b                             1.00  je L4
   16.58  mov r11,0x0                            0.98  mov ecx,DWORD PTR [r9]
   16.58  mov QWORD PTR [rsp+0x8],rsi            0.98  mov rax,r9
   16.58  mov rsi,0x0                            0.98  nop DWORD PTR [rax+0x0]
   16.58  cmp r11,rax                        L3:
   16.58  setb sil                              16.52  mov edx,DWORD PTR [rax-0x4]
   16.58  and r10d,esi                          16.52  mov r8,rax
   16.58  cmp r10b,0x0                          16.52  cmp ecx,edx
   16.58  je L4                                 16.52  jae L2
   16.52  mov rsi,rax                           15.58  mov DWORD PTR [rax],edx
   16.52  sub rsi,0x1                           15.58  sub rax,0x4
   16.52  mov esi,DWORD PTR [rdi+rsi*4]         15.58  cmp rax,rdi
   16.52  mov r10,0x0                           15.58  jne L3
   16.52  cmp r8d,esi                            0.05  jmp L1
   16.52  setb r10b                                    nop WORD PTR [rax+rax*1+0x0]
   16.52  mov rsi,r10                        L4:
   16.52  jmp L5                                 0.02  ret
L4:                                                    cs nop WORD PTR [rax+rax*1+0x0]
    0.06  mov rsi,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
L5:
   16.58  cmp sil,0x0
   16.58  je L6
   15.58  mov rsi,rax
   15.58  sub rsi,0x1
   15.58  mov r10d,DWORD PTR [rdi+rsi*4]
   15.58  mov DWORD PTR [rdi+rax*4],r10d
   15.58  mov rax,rsi
   15.58  mov rsi,QWORD PTR [rsp+0x8]
   15.58  jmp L3
L6:
    1.00  mov rsi,rdi
    1.00  mov rdi,QWORD PTR [rsp+0x8]
    1.00  cmp rax,rdx
    1.00  jae L7
    1.00  mov DWORD PTR [rsi+rax*4],r8d
    1.00  mov rax,rdi
    1.00  mov rdi,rsi
    1.00  mov rsi,rax
    1.00  jmp L8
L7:
          mov rax,rdi
          mov rdi,rsi
          mov rsi,rax
L8:
    1.00  mov rax,rcx
    1.00  jmp L2
L9:
    0.02  mov rax,rdi
    0.02  mov rdx,rsi
    0.02  add rsp,0x10
    0.02  ret
L10:
    0.02  mov rax,0x0
    0.02  cmp rdx,rsi
    0.02  setbe al
    0.02  ret
a call starts here:
    0.02  call L10
    0.02  cmp eax,0x0
    0.02  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `805c851a52731980` for this machine code.
