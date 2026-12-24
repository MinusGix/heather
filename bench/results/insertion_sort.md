# insertion_sort: a short loop inside a loop, on one buffer

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

A store right after the inner loop can't be read.

Cycles for one word: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 64 | 40.92 (44.58) | 41.57 (44.09) | 47.68 (52.01) |
| 1,024 | 276.04 (285.78) | 261.97 (285.72) | 340.28 (375.84) |
| instructions | 136.55 | 136.55 | 107.39 |
| bytes of code | 81 | 81 | 84 |

The compiler refuses `insertion_sort`:

```
`read` can't make code for `Loop::run(Loop::mk(|x: …| …, |x: …| …), (v5.snd, v5.fst)).fst.items`: this is not there at run time (in `Buffer::set`, used by `Pass::when_bit`, used by `Loop::repeat`, used by `Loop::count_by`, used by `insertion_sort::loop`, used by `insertion_sort`)
```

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
gcc -O2
    0.02  test rsi,rsi
    0.02  je L4
    0.02  mov ecx,DWORD PTR [rdi]
    0.02  mov r9,rdi
    0.02  xor r10d,r10d
    0.02  nop DWORD PTR [rax]
L1:
    0.06  mov r8,rdi
L2:
    1.00  add r10,0x1
    1.00  mov DWORD PTR [r8],ecx
    1.00  add r9,0x4
    1.00  cmp rsi,r10
    1.00  je L4
    0.98  mov ecx,DWORD PTR [r9]
    0.98  mov rax,r9
    0.98  nop DWORD PTR [rax+0x0]
L3:
   16.52  mov edx,DWORD PTR [rax-0x4]
   16.52  mov r8,rax
   16.52  cmp ecx,edx
   16.52  jae L2
   15.58  mov DWORD PTR [rax],edx
   15.58  sub rax,0x4
   15.58  cmp rax,rdi
   15.58  jne L3
    0.05  jmp L1
          nop WORD PTR [rax+rax*1+0x0]
L4:
    0.02  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```
