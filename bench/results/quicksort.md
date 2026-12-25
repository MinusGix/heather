# quicksort: recursion, and a partition

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop for the buffer and the place. Two of its three tests, `lo <= i` and `i <= j`, are only there for the proof. They always hold, and the optimizer leaves them out. The partition is written into the sort, as gcc does it. **This was written for older machine code, with 109.63 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 144.52 (141.20–148.84) | 147.54 (139.32–152.24) | 150.59 (147.38–153.56) | 145.25 (141.26–150.05) |
| 131,072 | 213.04 (204.34–214.97) | 217.76 (203.27–225.42) | 219.38 (217.29–221.94) | 212.69 (204.62–216.09) |
| 1,048,576 | 244.04 (222.54–252.66) | 249.50 (242.40–265.28) | 258.97 (254.29–260.50) | 251.28 (243.24–255.94) |
| instructions | 92.05 | 89.41 | 90.86 | 94.60 |
| bytes of code | 632 | 10 | 134 | 5 |

## Heather

```heather
// Quicksort in place.
import std::word;
import std::data::list::buffer;

// Put the words below the last one in front, and the last one after them.
// The answer is its place.
fn partition(n: ℕ, a: &mut Buffer(u32, n), lo, hi: u64, some: lo < hi, fits: hi.toNat() <= n) → u64 {
    let pivot := a[hi - 1];
    let mut i := lo;
    let mut j := lo;
    while j < hi - 1 {
        let x := a[j];
        if x < pivot {
            a[j] := a[i];
            a[i] := x;
            i := i + 1;
        }
        j := j + 1;
    }
    a[hi - 1] := a[i];
    a[i] := pivot;
    i
}

// Functions that others call, or that call themselves, need these two lines to be compiled.

// Sort what is before and after `m`, where `partition` put the word that belongs there.
// The first test always passes. It says to `omega` what `partition` gives.
// workaround: [[decreases-two-calls-after-a-loop]]: `sort(lo, hi)` would call `partition` itself.
fn sort(n: ℕ, a: &mut Buffer(u32, n), lo, hi, m: u64, fits: hi.toNat() <= n) → Unit decreases hi.toNat() - lo.toNat() {
    if lo <= m && m < hi {
        if some: lo < m {
            let k := partition(n, &mut a, lo, m, some, by omega);
            sort(n, &mut a, lo, m, k, by omega);
        }
        if some: m + 1 < hi {
            let k := partition(n, &mut a, m + 1, hi, some, fits);
            sort(n, &mut a, m + 1, hi, k, fits);
        }
    }
}

fn quicksort(xs: List<u32>, n: u64, fits: n.toNat() <= xs.len()) → List<u32> {
    let mut a := Buffer::mk(xs, fits);
    if some: 0 < n {
        let k := partition(n.toNat(), &mut a, 0, n, some, by omega);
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
          int3
          int3
          int3
L1:
    0.45  sub rsp,0x20
    0.45  lea rax,[rcx-0x1]
    0.45  mov QWORD PTR [rsp],r13
    0.45  mov QWORD PTR [rsp+0x8],r14
    0.45  mov QWORD PTR [rsp+0x10],r15
    0.45  mov r13,r8
    0.45  mov r14,rcx
    0.45  mov r15,rax
    0.45  cmp rdx,r13
    0.45  ja L13
L2:
    1.00  cmp r13,r14
    1.00  jae L12
    1.00  cmp rdx,r13
    1.00  jae L6
    0.44  lea rax,[r13-0x1]
    0.44  mov ecx,DWORD PTR [rdi+rax*4]
    0.44  mov QWORD PTR [rsp+0x18],rdx
    0.44  mov r8,rdx
    0.44  cmp rdx,rax
    0.44  jae L5
L3:
    3.56  mov r9d,DWORD PTR [rdi+rdx*4]
    3.56  cmp r9d,ecx
    3.56  jae L4
    1.73  mov r10d,DWORD PTR [rdi+r8*4]
    1.73  mov DWORD PTR [rdi+rdx*4],r10d
    1.73  mov DWORD PTR [rdi+r8*4],r9d
    1.73  add r8,0x1
    1.73  add rdx,0x1
    1.73  cmp rdx,rax
    1.73  jb L3
    0.12  jmp L5
L4:
    1.82  add rdx,0x1
    1.82  cmp rdx,rax
    1.82  jb L3
L5:
    0.44  mov edx,DWORD PTR [rdi+r8*4]
    0.44  mov DWORD PTR [rdi+rax*4],edx
    0.44  mov DWORD PTR [rdi+r8*4],ecx
    0.44  mov rdx,QWORD PTR [rsp+0x18]
    0.44  mov rcx,r13
    0.44  call L1
    0.44  jmp L7
L6:
    0.56  mov rax,rdi
    0.56  mov rdx,rsi
L7:
    1.00  add r13,0x1
    1.00  cmp r13,r14
    1.00  jae L11
    0.55  mov ecx,DWORD PTR [rax+r15*4]
    0.55  mov rsi,r13
    0.55  mov rdi,r13
    0.55  cmp r13,r15
    0.55  jae L10
L8:
    3.27  mov r8d,DWORD PTR [rax+r13*4]
    3.27  cmp r8d,ecx
    3.27  jae L9
    1.43  mov r9d,DWORD PTR [rax+rsi*4]
    1.43  mov DWORD PTR [rax+r13*4],r9d
    1.43  mov DWORD PTR [rax+rsi*4],r8d
    1.43  add rsi,0x1
    1.43  add r13,0x1
    1.43  cmp r13,r15
    1.43  jb L8
    0.13  jmp L10
L9:
    1.84  add r13,0x1
    1.84  cmp r13,r15
    1.84  jb L8
L10:
    0.55  mov r8d,DWORD PTR [rax+rsi*4]
    0.55  mov DWORD PTR [rax+r15*4],r8d
    0.55  mov DWORD PTR [rax+rsi*4],ecx
    0.55  mov r13,rsi
    0.55  mov rsi,rdx
    0.55  mov rdx,rdi
    0.55  mov rdi,rax
    0.55  cmp rdx,r13
    0.55  jbe L2
          jmp L13
L11:
    0.45  mov r13,QWORD PTR [rsp]
    0.45  mov r14,QWORD PTR [rsp+0x8]
    0.45  mov r15,QWORD PTR [rsp+0x10]
    0.45  jmp L14
L12:
          mov r13,QWORD PTR [rsp]
          mov r14,QWORD PTR [rsp+0x8]
          mov r15,QWORD PTR [rsp+0x10]
          mov rax,rdi
          mov rdx,rsi
          jmp L14
L13:
          mov r13,QWORD PTR [rsp]
          mov r14,QWORD PTR [rsp+0x8]
          mov r15,QWORD PTR [rsp+0x10]
          mov rax,rdi
          mov rdx,rsi
L14:
    0.45  add rsp,0x20
    0.45  ret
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
L15:
       ·  sub rsp,0x8
       ·  cmp rdx,0x0
       ·  jne L16
          mov rax,rdi
          mov rdx,rsi
          jmp L20
L16:
       ·  lea rax,[rdx-0x1]
       ·  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r8d,0x0
       ·  mov r9d,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  cmp r8,rax
       ·  jae L19
L17:
    1.00  mov edx,DWORD PTR [rdi+r8*4]
    1.00  cmp edx,ecx
    1.00  jae L18
    0.84  mov r10d,DWORD PTR [rdi+r9*4]
    0.84  mov DWORD PTR [rdi+r8*4],r10d
    0.84  mov DWORD PTR [rdi+r9*4],edx
    0.84  add r9,0x1
    0.84  add r8,0x1
    0.84  cmp r8,rax
    0.84  jb L17
       ·  jmp L19
L18:
    0.16  add r8,0x1
    0.16  cmp r8,rax
    0.16  jb L17
L19:
       ·  mov edx,DWORD PTR [rdi+r9*4]
       ·  mov DWORD PTR [rdi+rax*4],edx
       ·  mov DWORD PTR [rdi+r9*4],ecx
       ·  mov edx,0x0
       ·  mov rcx,QWORD PTR [rsp]
       ·  mov r8,r9
       ·  call L1
L20:
       ·  add rsp,0x8
       ·  ret
L21:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L21
       ·  cmp eax,0x0
       ·  jne L15
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 92.05 for this machine code.
