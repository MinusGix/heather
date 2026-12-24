# quicksort: recursion, and a partition

2026-12-24 22:33 UTC, commit 4b5743dd6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop for the buffer and the place. Two of its three tests, `lo <= i` and `i <= j`, are only there for the proof. They always hold, and the optimizer leaves them out. The last call of the function itself is a jump to its start, as in gcc's code. What is left is the call of `partition`, which gcc writes into `sort`.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 150.51 (149.15–154.11) | 147.72 (142.14–152.63) | 151.21 (145.14–153.64) | 145.41 (141.63–148.29) |
| 131,072 | 218.03 (214.58–226.71) | 218.97 (208.02–226.42) | 220.94 (212.45–223.85) | 213.00 (205.43–215.77) |
| 1,048,576 | 256.74 (249.95–265.69) | 258.35 (247.57–268.34) | 258.45 (256.28–261.44) | 249.57 (244.03–256.58) |
| instructions | 108.83 | 89.41 | 90.86 | 94.60 |
| bytes of code | 633 | 10 | 134 | 5 |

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
fn partition::native → Native(partition) { by read }

register native partition::native;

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

fn sort::native → Native(sort) { by read }

register native sort::native;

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
Heather                                     gcc -O2
          int3                                     ·  mov rdx,rsi
          int3                                     ·  xor esi,esi
          int3                                     ·  jmp <sort>
          int3                                        nop WORD PTR [rax+rax*1+0x0]
          int3                                 89.39  in sort
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L1:
    1.00  lea rax,[rcx-0x1]
    1.00  mov r8d,DWORD PTR [rdi+rax*4]
    1.00  mov r9,rdx
    1.00  cmp rdx,rax
    1.00  jae L4
L2:
    7.82  mov r10d,DWORD PTR [rdi+rdx*4]
    7.82  cmp r10d,r8d
    7.82  jae L3
    4.00  mov r11d,DWORD PTR [rdi+r9*4]
    4.00  mov DWORD PTR [rdi+rdx*4],r11d
    4.00  mov DWORD PTR [rdi+r9*4],r10d
    4.00  add r9,0x1
    4.00  add rdx,0x1
    4.00  cmp rdx,rax
    4.00  jb L2
    0.26  jmp L4
L3:
    3.82  add rdx,0x1
    3.82  cmp rdx,rax
    3.82  jb L2
L4:
    1.00  mov rdx,r9
    1.00  mov r9,rsi
    1.00  mov rsi,rdi
    1.00  mov rdi,r9
    1.00  cmp rdx,rcx
    1.00  jae L5
    1.00  mov ecx,DWORD PTR [rsi+rdx*4]
    1.00  mov DWORD PTR [rsi+rax*4],ecx
    1.00  mov DWORD PTR [rsi+rdx*4],r8d
    1.00  mov rax,rdx
    1.00  mov rdx,rsi
    1.00  mov rcx,rdi
    1.00  jmp L6
L5:
          mov rax,rdx
          mov rdx,rsi
          mov rcx,rdi
L6:
    1.00  ret
L7:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
L8:
    0.45  sub rsp,0x28
    0.45  mov QWORD PTR [rsp],rbp
    0.45  mov QWORD PTR [rsp+0x8],r12
    0.45  mov QWORD PTR [rsp+0x10],r13
    0.45  mov QWORD PTR [rsp+0x18],r14
    0.45  mov QWORD PTR [rsp+0x20],r15
    0.45  mov rbp,rdx
    0.45  mov r12,r8
    0.45  mov r13,rcx
    0.45  cmp rbp,r12
    0.45  ja L14
L9:
    1.00  cmp r12,r13
    1.00  jae L13
    1.00  cmp rbp,r12
    1.00  jae L10
    0.44  mov rdx,rbp
    0.44  mov rcx,r12
    0.44  call L1
    0.44  mov rsi,rax
    0.44  mov rax,rdx
    0.44  mov rdx,rsi
    0.44  mov rdi,rax
    0.44  mov rsi,rcx
    0.44  mov rcx,r12
    0.44  mov r8,rdx
    0.44  mov rdx,rbp
    0.44  call L8
    0.44  lea rbp,[r12+0x1]
    0.44  cmp rbp,r13
    0.44  jae L11
    0.33  mov rdi,rax
    0.33  mov rsi,rdx
    0.33  mov rdx,rbp
    0.33  mov rcx,r13
    0.33  call L1
    0.33  mov r12,rax
    0.33  mov rdi,rdx
    0.33  mov rsi,rcx
    0.33  cmp rbp,r12
    0.33  jbe L9
          jmp L14
L10:
    0.56  lea rbp,[r12+0x1]
    0.56  cmp rbp,r13
    0.56  jae L12
    0.23  mov rdx,rbp
    0.23  mov rcx,r13
    0.23  call L1
    0.23  mov r12,rax
    0.23  mov rdi,rdx
    0.23  mov rsi,rcx
    0.23  cmp rbp,r12
    0.23  jbe L9
          jmp L14
L11:
    0.11  mov rbp,QWORD PTR [rsp]
    0.11  mov r12,QWORD PTR [rsp+0x8]
    0.11  mov r13,QWORD PTR [rsp+0x10]
    0.11  mov r14,QWORD PTR [rsp+0x18]
    0.11  mov r15,QWORD PTR [rsp+0x20]
    0.11  jmp L15
L12:
    0.33  mov rbp,QWORD PTR [rsp]
    0.33  mov r12,QWORD PTR [rsp+0x8]
    0.33  mov r13,QWORD PTR [rsp+0x10]
    0.33  mov r14,QWORD PTR [rsp+0x18]
    0.33  mov r15,QWORD PTR [rsp+0x20]
    0.33  mov rax,rdi
    0.33  mov rdx,rsi
    0.33  jmp L15
L13:
          mov rbp,QWORD PTR [rsp]
          mov r12,QWORD PTR [rsp+0x8]
          mov r13,QWORD PTR [rsp+0x10]
          mov r14,QWORD PTR [rsp+0x18]
          mov r15,QWORD PTR [rsp+0x20]
          mov rax,rdi
          mov rdx,rsi
          jmp L15
L14:
          mov rbp,QWORD PTR [rsp]
          mov r12,QWORD PTR [rsp+0x8]
          mov r13,QWORD PTR [rsp+0x10]
          mov r14,QWORD PTR [rsp+0x18]
          mov r15,QWORD PTR [rsp+0x20]
          mov rax,rdi
          mov rdx,rsi
L15:
    0.45  add rsp,0x28
    0.45  ret
L16:
       ·  sub rsp,0x8
       ·  cmp rdx,0x0
       ·  jne L17
          mov rax,rdi
          mov rdx,rsi
          jmp L18
L17:
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  mov rdx,rax
       ·  mov rcx,QWORD PTR [rsp]
       ·  call L1
       ·  mov rsi,rax
       ·  mov rax,rdx
       ·  mov rdx,QWORD PTR [rsp]
       ·  mov edi,0x0
       ·  mov r8,rsi
       ·  mov rsi,rcx
       ·  mov rcx,rdx
       ·  mov rdx,rdi
       ·  mov rdi,rax
       ·  call L8
L18:
       ·  add rsp,0x8
       ·  ret
a call starts here:
       ·  call L7
       ·  cmp eax,0x0
       ·  jne L16
          ud2
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 108.83 for this machine code.
