# quicksort: recursion, and a partition

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop of `partition` gives back the buffer and a place, and the compiler makes two loops. Recursion itself is fine. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 195.21 (232.23) | 150.58 (184.44) | 163.46 (181.32) | 138.75 (153.36) |
| 131,072 | 276.44 (348.72) | 224.08 (272.79) | 217.64 (293.61) | 225.68 (240.08) |
| 1,048,576 | 331.31 (336.38) | 306.56 (323.14) | 265.62 (344.06) | 259.46 (284.55) |
| instructions | 246.39 | 89.41 | 90.86 | 94.60 |
| bytes of code | 499 | 10 | 134 | 5 |

## Heather

```heather
// Quicksort in place.
import std::word;
import native::native;
import native::forms;
import std::data::list::buffer;

// Put the words below the last one in front, and the last one after them.
// The answer is its place.
fn partition(n: Nat, a: &mut Buffer(u32, n), lo, hi: u64, some: lo < hi, fits: hi.toNat() <= n) → u64 {
    let pivot = a[hi - 1];
    let mut i = lo;
    let mut j = lo;
    while lo <= i && i <= j && j < hi - 1 {
        let x = a[j];
        if x < pivot {
            a[j] := a[i];
            a[i] := x;
            i := i + 1;
        }
        j := j + 1;
    }
    if i < hi {
        a[hi - 1] := a[i];
        a[i] := pivot;
    }
    i
}

// Functions that others call, or that call themselves, need these two lines to be compiled.
fn partition_native → Native(partition) { by read }

register native partition_native;

// Sort what is before and after `m`, where `partition` put the word that belongs there.
// The first test always passes. It says to `omega` what `partition` gives.
// workaround: [[decreases-two-calls-after-a-loop]]: `sort(lo, hi)` would call `partition` itself.
fn sort(n: Nat, a: &mut Buffer(u32, n), lo, hi, m: u64, fits: hi.toNat() <= n) → Unit decreases hi.toNat() - lo.toNat() {
    if lo <= m && m < hi {
        if some: lo < m {
            let k = partition(n, &mut a, lo, m, some, by omega);
            sort(n, &mut a, lo, m, k, by omega);
        }
        if some: m + 1 < hi {
            let k = partition(n, &mut a, m + 1, hi, some, fits);
            sort(n, &mut a, m + 1, hi, k, fits);
        }
    }
}

fn sort_native → Native(sort) { by read }

register native sort_native;

fn quicksort(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    if some: 0 < n {
        let k = partition(n.toNat(), &mut a, 0, n, some, by omega);
        sort(n.toNat(), &mut a, 0, n, k, by omega);
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* Put the words below the last one in front, and the last one after them. */
static size_t partition(uint32_t *xs, size_t lo, size_t hi) {
    uint32_t pivot = xs[hi - 1];
    size_t i = lo;
    for (size_t j = lo; j < hi - 1; j++) {
        uint32_t x = xs[j];
        if (x < pivot) {
            xs[j] = xs[i];
            xs[i] = x;
            i++;
        }
    }
    xs[hi - 1] = xs[i];
    xs[i] = pivot;
    return i;
}

static void sort(uint32_t *xs, size_t lo, size_t hi) {
    if (hi - lo < 2) return;
    size_t m = partition(xs, lo, hi);
    sort(xs, lo, m);
    sort(xs, m + 1, hi);
}

void quicksort(uint32_t *xs, size_t n) { sort(xs, 0, n); }
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
       ·  sub rsp,0x8                               ·  mov rdx,rsi
       ·  mov rax,0x0                               ·  xor esi,esi
       ·  cmp rax,rdx                               ·  jmp <sort>
       ·  jae L1                                       nop WORD PTR [rax+rax*1+0x0]
       ·  mov rax,0x0                           89.39  in sort
       ·  mov QWORD PTR [rsp],rdx
       ·  mov rdx,rax
       ·  mov rcx,QWORD PTR [rsp]
       ·  call 4021da <quicksort+0x5a>
       ·  mov rdi,rdx
       ·  mov rsi,rcx
       ·  mov rdx,QWORD PTR [rsp]
       ·  mov r8,rax
       ·  mov rax,0x0
       ·  mov rcx,rdx
       ·  mov rdx,rax
       ·  call 4022a0 <quicksort+0x120>
       ·  jmp L2
L1:
          mov rax,rdi
          mov rdx,rsi
L2:
       ·  add rsp,0x8
       ·  ret
    1.00  sub rsp,0x10
    1.00  mov rax,rcx
    1.00  sub rax,0x1
    1.00  mov r8d,DWORD PTR [rdi+rax*4]
    1.00  mov r9,rdx
    1.00  mov r10,rdx
L3:
    8.82  mov r11,0x0
    8.82  cmp rdx,r9
    8.82  setbe r11b
    8.82  mov QWORD PTR [rsp+0x8],rsi
    8.82  mov rsi,0x0
    8.82  cmp r9,r10
    8.82  setbe sil
    8.82  and r11d,esi
    8.82  mov rsi,0x0
    8.82  cmp r10,rax
    8.82  setb sil
    8.82  and r11d,esi
    8.82  cmp r11b,0x0
    8.82  je L6
    7.82  mov esi,DWORD PTR [rdi+r10*4]
    7.82  cmp esi,r8d
    7.82  jae L4
    4.00  mov r11d,DWORD PTR [rdi+r9*4]
    4.00  mov DWORD PTR [rdi+r10*4],r11d
    4.00  mov DWORD PTR [rdi+r9*4],esi
    4.00  add r9,0x1
    4.00  mov rsi,QWORD PTR [rsp+0x8]
    4.00  jmp L5
L4:
    3.82  mov rsi,QWORD PTR [rsp+0x8]
L5:
    7.82  add r10,0x1
    7.82  jmp L3
L6:
    1.00  mov rdx,r9
    1.00  mov rsi,rdi
    1.00  mov rdi,QWORD PTR [rsp+0x8]
    1.00  cmp rdx,rcx
    1.00  jae L7
    1.00  mov ecx,DWORD PTR [rsi+rdx*4]
    1.00  mov DWORD PTR [rsi+rax*4],ecx
    1.00  mov DWORD PTR [rsi+rdx*4],r8d
    1.00  mov rax,rsi
    1.00  mov rcx,rdi
    1.00  jmp L8
L7:
          mov rax,rsi
          mov rcx,rdi
L8:
    1.00  mov rsi,rax
    1.00  mov rax,rdx
    1.00  mov rdx,rsi
    1.00  add rsp,0x10
    1.00  ret
    1.00  sub rsp,0x18
    1.00  mov rax,0x0
    1.00  cmp rdx,r8
    1.00  setbe al
    1.00  mov r9,0x0
    1.00  cmp r8,rcx
    1.00  setb r9b
    1.00  and eax,r9d
    1.00  cmp al,0x0
    1.00  je L11
    1.00  cmp rdx,r8
    1.00  jae L9
    0.44  mov QWORD PTR [rsp],rdx
    0.44  mov QWORD PTR [rsp+0x8],r8
    0.44  mov QWORD PTR [rsp+0x10],rcx
    0.44  mov rcx,r8
    0.44  call 4021da <quicksort+0x5a>
    0.44  mov rdi,rdx
    0.44  mov rsi,rcx
    0.44  mov rdx,QWORD PTR [rsp]
    0.44  mov r8,QWORD PTR [rsp+0x8]
    0.44  mov rcx,QWORD PTR [rsp+0x10]
    0.44  mov QWORD PTR [rsp],r8
    0.44  mov QWORD PTR [rsp+0x8],rcx
    0.44  mov rcx,r8
    0.44  mov r8,rax
    0.44  call 4022a0 <quicksort+0x120>
    0.44  mov r8,QWORD PTR [rsp]
    0.44  mov rcx,QWORD PTR [rsp+0x8]
    0.44  jmp L10
L9:
    0.56  mov rax,rdi
    0.56  mov rdx,rsi
L10:
    1.00  add r8,0x1
    1.00  cmp r8,rcx
    1.00  jae L12
    0.55  mov QWORD PTR [rsp],r8
    0.55  mov QWORD PTR [rsp+0x8],rcx
    0.55  mov rdi,rax
    0.55  mov rsi,rdx
    0.55  mov rdx,r8
    0.55  call 4021da <quicksort+0x5a>
    0.55  mov rdi,rdx
    0.55  mov rsi,rcx
    0.55  mov r8,QWORD PTR [rsp]
    0.55  mov rcx,QWORD PTR [rsp+0x8]
    0.55  mov rdx,r8
    0.55  mov r8,rax
    0.55  call 4022a0 <quicksort+0x120>
    0.55  jmp L12
L11:
          mov rax,rdi
          mov rdx,rsi
L12:
    1.00  add rsp,0x18
    1.00  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `bef0b0417de37b38` for this machine code.
