# quicksort: recursion, and a partition

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop for the buffer and the place. Two of its three tests, `lo <= i` and `i <= j`, are only there for the proof. They always hold, and the optimizer leaves them out. What is left are calls: gcc writes `partition` into `sort`, and turns the last call into a loop. **This was written for older machine code, with 113.23 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 152.02 (141.41–153.32) | 142.61 (133.93–152.88) | 152.38 (151.18–171.31) | 142.70 (129.67–151.54) |
| 131,072 | 224.02 (221.22–229.33) | 219.34 (205.90–229.49) | 224.96 (218.18–256.86) | 215.65 (212.97–227.59) |
| 1,048,576 | 263.95 (262.21–265.17) | 256.27 (247.42–267.30) | 260.92 (245.00–314.14) | 255.17 (254.33–256.54) |
| instructions | 109.63 | 89.41 | 90.86 | 94.60 |
| bytes of code | 734 | 10 | 134 | 5 |

## Heather

```heather
// Quicksort in place.
import std::word;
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
L1:                                                ·  xor esi,esi
    1.00  sub rsp,0x10                             ·  jmp <sort>
    1.00  cmp rdx,r8                                  nop WORD PTR [rax+rax*1+0x0]
    1.00  ja L15                               89.39  in sort
    1.00  cmp r8,rcx
    1.00  jae L14
    1.00  cmp rdx,r8
    1.00  jae L6
    0.44  lea rax,[r8-0x1]
    0.44  mov r9d,DWORD PTR [rdi+rax*4]
    0.44  mov QWORD PTR [rsp],r14
    0.44  mov QWORD PTR [rsp+0x8],r15
    0.44  mov r10,rdx
    0.44  mov r11,rdx
    0.44  cmp rdx,rax
    0.44  jae L4
L2:
    3.56  mov r14d,DWORD PTR [rdi+rdx*4]
    3.56  cmp r14d,r9d
    3.56  jae L3
    1.73  mov r15d,DWORD PTR [rdi+r10*4]
    1.73  mov DWORD PTR [rdi+rdx*4],r15d
    1.73  mov DWORD PTR [rdi+r10*4],r14d
    1.73  add r10,0x1
    1.73  add rdx,0x1
    1.73  cmp rdx,rax
    1.73  jb L2
    0.12  jmp L4
L3:
    1.82  add rdx,0x1
    1.82  cmp rdx,rax
    1.82  jb L2
L4:
    0.44  mov rdx,r11
    0.44  mov r14,QWORD PTR [rsp]
    0.44  mov r15,QWORD PTR [rsp+0x8]
    0.44  mov r11,rsi
    0.44  mov rsi,r10
    0.44  mov r10,r11
    0.44  cmp rsi,r8
    0.44  jae L5
    0.44  mov r11d,DWORD PTR [rdi+rsi*4]
    0.44  mov DWORD PTR [rdi+rax*4],r11d
    0.44  mov DWORD PTR [rdi+rsi*4],r9d
    0.44  mov QWORD PTR [rsp],r8
    0.44  mov QWORD PTR [rsp+0x8],rcx
    0.44  mov rcx,r8
    0.44  mov r8,rsi
    0.44  mov rsi,r10
    0.44  call L1
    0.44  mov r8,QWORD PTR [rsp]
    0.44  mov rcx,QWORD PTR [rsp+0x8]
    0.44  jmp L7
L5:
          mov QWORD PTR [rsp],r8
          mov QWORD PTR [rsp+0x8],rcx
          mov rcx,r8
          mov r8,rsi
          mov rsi,r10
          call L1
          mov r8,QWORD PTR [rsp]
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L7
L6:
    0.56  mov rax,rdi
    0.56  mov rdx,rsi
L7:
    1.00  add r8,0x1
    1.00  cmp r8,rcx
    1.00  jae L16
    0.55  lea rsi,[rcx-0x1]
    0.55  mov edi,DWORD PTR [rax+rsi*4]
    0.55  mov QWORD PTR [rsp],r15
    0.55  mov r9,r8
    0.55  mov r10,r8
    0.55  cmp r8,r9
    0.55  ja L11
L8:
    3.82  cmp r10,rsi
    3.82  jae L10
    3.27  mov r11d,DWORD PTR [rax+r10*4]
    3.27  cmp r11d,edi
    3.27  jae L9
    1.43  mov r15d,DWORD PTR [rax+r9*4]
    1.43  mov DWORD PTR [rax+r10*4],r15d
    1.43  mov DWORD PTR [rax+r9*4],r11d
    1.43  add r9,0x1
    1.43  add r10,0x1
    1.43  cmp r8,r9
    1.43  jbe L8
          jmp L11
L9:
    1.84  add r10,0x1
    1.84  cmp r8,r9
    1.84  jbe L8
          jmp L11
L10:
    0.55  mov r15,QWORD PTR [rsp]
    0.55  mov r10,rax
    0.55  mov rax,r9
    0.55  mov r9,rdx
    0.55  mov rdx,r10
    0.55  jmp L12
L11:
          mov r15,QWORD PTR [rsp]
          mov r10,rax
          mov rax,r9
          mov r9,rdx
          mov rdx,r10
L12:
    0.55  cmp rax,rcx
    0.55  jae L13
    0.55  mov r10d,DWORD PTR [rdx+rax*4]
    0.55  mov DWORD PTR [rdx+rsi*4],r10d
    0.55  mov DWORD PTR [rdx+rax*4],edi
    0.55  mov rdi,rdx
    0.55  mov rsi,r9
    0.55  mov rdx,r8
    0.55  mov r8,rax
    0.55  call L1
    0.55  jmp L16
L13:
          mov rdi,rdx
          mov rsi,r9
          mov rdx,r8
          mov r8,rax
          call L1
          jmp L16
L14:
          mov rax,rdi
          mov rdx,rsi
          jmp L16
L15:
          mov rax,rdi
          mov rdx,rsi
L16:
    1.00  add rsp,0x10
    1.00  ret
L17:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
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
L18:
       ·  cmp rdx,0x0
       ·  jne L19
          mov rax,rdi
          mov rdx,rsi
          jmp L24
L19:
       ·  lea rax,[rdx-0x1]
       ·  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r8d,0x0
       ·  mov r9d,0x0
       ·  cmp r8,rax
       ·  jae L22
L20:
    1.00  mov r10d,DWORD PTR [rdi+r8*4]
    1.00  cmp r10d,ecx
    1.00  jae L21
    0.84  mov r11d,DWORD PTR [rdi+r9*4]
    0.84  mov DWORD PTR [rdi+r8*4],r11d
    0.84  mov DWORD PTR [rdi+r9*4],r10d
    0.84  add r9,0x1
    0.84  add r8,0x1
    0.84  cmp r8,rax
    0.84  jb L20
       ·  jmp L22
L21:
    0.16  add r8,0x1
    0.16  cmp r8,rax
    0.16  jb L20
L22:
       ·  mov r8,rsi
       ·  mov rsi,r9
       ·  cmp rsi,rdx
       ·  jae L23
       ·  mov r9d,DWORD PTR [rdi+rsi*4]
       ·  mov DWORD PTR [rdi+rax*4],r9d
       ·  mov DWORD PTR [rdi+rsi*4],ecx
       ·  mov eax,0x0
       ·  mov rcx,rdx
       ·  mov rdx,rax
       ·  mov rax,rsi
       ·  mov rsi,r8
       ·  mov r8,rax
       ·  call L1
       ·  jmp L24
L23:
          mov eax,0x0
          mov rcx,rdx
          mov rdx,rax
          mov rax,rsi
          mov rsi,r8
          mov r8,rax
          call L1
L24:
       ·  ret
a call starts here:
       ·  call L17
       ·  cmp eax,0x0
       ·  jne L18
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 109.63 for this machine code.
