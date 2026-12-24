# quicksort: recursion, and a partition

2026-12-24 03:54 UTC, commit 5882ac112  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test of the loop in `partition` has three parts and is made with 0s and 1s, and a register goes to the stack and back in each round.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 190.17 (253.79) | 150.64 (169.19) | 149.34 (171.78) | 138.98 (152.16) |
| 131,072 | 275.50 (358.21) | 223.62 (256.52) | 217.45 (265.51) | 200.25 (243.32) |
| 1,048,576 | 321.36 (329.03) | 265.09 (298.28) | 245.52 (255.59) | 278.76 (282.69) |
| instructions | 246.42 | 89.41 | 90.86 | 94.60 |
| bytes of code | 529 | 10 | 134 | 5 |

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
       ·  call 402383 <quicksort+0x203>             ·  mov rdx,rsi
       ·  cmp eax,0x0                               ·  xor esi,esi
       ·  jne L1                                    ·  jmp <sort>
          ud2                                          nop WORD PTR [rax+rax*1+0x0]
L1:                                             89.39  in sort
       ·  sub rsp,0x8
       ·  mov rax,0x0
       ·  cmp rax,rdx
       ·  jae L2
       ·  mov rax,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  mov rdx,rax
       ·  mov rcx,QWORD PTR [rsp]
       ·  call 4021ea <quicksort+0x6a>
       ·  mov rdi,rdx
       ·  mov rsi,rcx
       ·  mov rdx,QWORD PTR [rsp]
       ·  mov r8,rax
       ·  mov rax,0x0
       ·  mov rcx,rdx
       ·  mov rdx,rax
       ·  call 4022b0 <quicksort+0x130>
       ·  jmp L3
L2:
          mov rax,rdi
          mov rdx,rsi
L3:
       ·  add rsp,0x8
       ·  ret
    1.00  sub rsp,0x10
    1.00  mov rax,rcx
    1.00  sub rax,0x1
    1.00  mov r8d,DWORD PTR [rdi+rax*4]
    1.00  mov r9,rdx
    1.00  mov r10,rdx
L4:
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
    8.82  je L7
    7.82  mov esi,DWORD PTR [rdi+r10*4]
    7.82  cmp esi,r8d
    7.82  jae L5
    4.00  mov r11d,DWORD PTR [rdi+r9*4]
    4.00  mov DWORD PTR [rdi+r10*4],r11d
    4.00  mov DWORD PTR [rdi+r9*4],esi
    4.00  add r9,0x1
    4.00  mov rsi,QWORD PTR [rsp+0x8]
    4.00  jmp L6
L5:
    3.82  mov rsi,QWORD PTR [rsp+0x8]
L6:
    7.82  add r10,0x1
    7.82  jmp L4
L7:
    1.00  mov rdx,r9
    1.00  mov rsi,rdi
    1.00  mov rdi,QWORD PTR [rsp+0x8]
    1.00  cmp rdx,rcx
    1.00  jae L8
    1.00  mov ecx,DWORD PTR [rsi+rdx*4]
    1.00  mov DWORD PTR [rsi+rax*4],ecx
    1.00  mov DWORD PTR [rsi+rdx*4],r8d
    1.00  mov rax,rsi
    1.00  mov rcx,rdi
    1.00  jmp L9
L8:
          mov rax,rsi
          mov rcx,rdi
L9:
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
    1.00  je L12
    1.00  cmp rdx,r8
    1.00  jae L10
    0.44  mov QWORD PTR [rsp],rdx
    0.44  mov QWORD PTR [rsp+0x8],r8
    0.44  mov QWORD PTR [rsp+0x10],rcx
    0.44  mov rcx,r8
    0.44  call 4021ea <quicksort+0x6a>
    0.44  mov rdi,rdx
    0.44  mov rsi,rcx
    0.44  mov rdx,QWORD PTR [rsp]
    0.44  mov r8,QWORD PTR [rsp+0x8]
    0.44  mov rcx,QWORD PTR [rsp+0x10]
    0.44  mov QWORD PTR [rsp],r8
    0.44  mov QWORD PTR [rsp+0x8],rcx
    0.44  mov rcx,r8
    0.44  mov r8,rax
    0.44  call 4022b0 <quicksort+0x130>
    0.44  mov r8,QWORD PTR [rsp]
    0.44  mov rcx,QWORD PTR [rsp+0x8]
    0.44  jmp L11
L10:
    0.56  mov rax,rdi
    0.56  mov rdx,rsi
L11:
    1.00  add r8,0x1
    1.00  cmp r8,rcx
    1.00  jae L13
    0.55  mov QWORD PTR [rsp],r8
    0.55  mov QWORD PTR [rsp+0x8],rcx
    0.55  mov rdi,rax
    0.55  mov rsi,rdx
    0.55  mov rdx,r8
    0.55  call 4021ea <quicksort+0x6a>
    0.55  mov rdi,rdx
    0.55  mov rsi,rcx
    0.55  mov r8,QWORD PTR [rsp]
    0.55  mov rcx,QWORD PTR [rsp+0x8]
    0.55  mov rdx,r8
    0.55  mov r8,rax
    0.55  call 4022b0 <quicksort+0x130>
    0.55  jmp L13
L12:
          mov rax,rdi
          mov rdx,rsi
L13:
    1.00  add rsp,0x18
    1.00  ret
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `5cc6c24f882c9159` for this machine code.
