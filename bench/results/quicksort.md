# quicksort: recursion, and a partition

2026-12-25 02:33 UTC, commit ffca562f7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop for the buffer and the place. Two of its three tests, `lo <= i` and `i <= j`, are only there for the proof. They always hold, and the optimizer leaves them out. The partition is written into the sort, as gcc does it. **This was written for older machine code, with 109.63 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 151.09 (149.29–163.27) | 148.41 (141.33–152.32) | 152.74 (151.42–153.53) | 147.39 (141.44–160.17) |
| 131,072 | 221.90 (218.22–252.53) | 218.83 (207.51–230.11) | 220.80 (219.56–223.27) | 214.66 (204.98–235.77) |
| 1,048,576 | 264.94 (260.20–286.53) | 257.99 (245.83–268.08) | 261.78 (256.83–264.04) | 254.36 (244.60–270.51) |
| instructions | 102.68 | 89.41 | 90.86 | 94.60 |
| bytes of code | 714 | 10 | 134 | 5 |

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
          int3
L1:
    0.45  sub rsp,0x18
    0.45  lea rax,[rcx-0x1]
    0.45  mov QWORD PTR [rsp],r13
    0.45  mov QWORD PTR [rsp+0x8],r14
    0.45  mov QWORD PTR [rsp+0x10],r15
    0.45  mov r13,r8
    0.45  mov r14,rcx
    0.45  mov r15,rax
    0.45  cmp rdx,r13
    0.45  ja L17
L2:
    1.00  cmp r13,r14
    1.00  jae L16
    1.00  cmp rdx,r13
    1.00  jae L7
    0.44  lea rax,[r13-0x1]
    0.44  mov ecx,DWORD PTR [rdi+rax*4]
    0.44  mov r8,rdx
    0.44  mov r9,rdx
    0.44  cmp rdx,rax
    0.44  jae L5
L3:
    3.56  mov r10d,DWORD PTR [rdi+rdx*4]
    3.56  cmp r10d,ecx
    3.56  jae L4
    1.73  mov r11d,DWORD PTR [rdi+r8*4]
    1.73  mov DWORD PTR [rdi+rdx*4],r11d
    1.73  mov DWORD PTR [rdi+r8*4],r10d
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
    0.44  mov rdx,r9
    0.44  cmp r8,r13
    0.44  jae L6
    0.44  mov r9d,DWORD PTR [rdi+r8*4]
    0.44  mov DWORD PTR [rdi+rax*4],r9d
    0.44  mov DWORD PTR [rdi+r8*4],ecx
    0.44  mov rcx,r13
    0.44  call L1
    0.44  jmp L8
L6:
          mov rcx,r13
          call L1
          jmp L8
L7:
    0.56  mov rax,rdi
    0.56  mov rdx,rsi
L8:
    1.00  add r13,0x1
    1.00  cmp r13,r14
    1.00  jae L15
    0.55  mov ecx,DWORD PTR [rax+r15*4]
    0.55  mov rsi,r13
    0.55  mov rdi,r13
    0.55  cmp r13,rsi
    0.55  ja L12
L9:
    3.82  cmp rdi,r15
    3.82  jae L11
    3.27  mov r8d,DWORD PTR [rax+rdi*4]
    3.27  cmp r8d,ecx
    3.27  jae L10
    1.43  mov r9d,DWORD PTR [rax+rsi*4]
    1.43  mov DWORD PTR [rax+rdi*4],r9d
    1.43  mov DWORD PTR [rax+rsi*4],r8d
    1.43  add rsi,0x1
    1.43  add rdi,0x1
    1.43  cmp r13,rsi
    1.43  jbe L9
          jmp L12
L10:
    1.84  add rdi,0x1
    1.84  cmp r13,rsi
    1.84  jbe L9
          jmp L12
L11:
    0.55  mov rdi,rax
    0.55  mov rax,rsi
    0.55  mov rsi,rdx
    0.55  jmp L13
L12:
          mov rdi,rax
          mov rax,rsi
          mov rsi,rdx
L13:
    0.55  cmp rax,r14
    0.55  jae L14
    0.55  mov edx,DWORD PTR [rdi+rax*4]
    0.55  mov DWORD PTR [rdi+r15*4],edx
    0.55  mov DWORD PTR [rdi+rax*4],ecx
    0.55  mov rdx,r13
    0.55  mov r13,rax
    0.55  cmp rdx,r13
    0.55  jbe L2
          jmp L17
L14:
          mov rdx,r13
          mov r13,rax
          cmp rdx,r13
          jbe L2
          jmp L17
L15:
    0.45  mov r13,QWORD PTR [rsp]
    0.45  mov r14,QWORD PTR [rsp+0x8]
    0.45  mov r15,QWORD PTR [rsp+0x10]
    0.45  jmp L18
L16:
          mov r13,QWORD PTR [rsp]
          mov r14,QWORD PTR [rsp+0x8]
          mov r15,QWORD PTR [rsp+0x10]
          mov rax,rdi
          mov rdx,rsi
          jmp L18
L17:
          mov r13,QWORD PTR [rsp]
          mov r14,QWORD PTR [rsp+0x8]
          mov r15,QWORD PTR [rsp+0x10]
          mov rax,rdi
          mov rdx,rsi
L18:
    0.45  add rsp,0x18
    0.45  ret
L19:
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
L20:
       ·  cmp rdx,0x0
       ·  jne L21
          mov rax,rdi
          mov rdx,rsi
          jmp L26
L21:
       ·  lea rax,[rdx-0x1]
       ·  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r8d,0x0
       ·  mov r9d,0x0
       ·  cmp r8,rax
       ·  jae L24
L22:
    1.00  mov r10d,DWORD PTR [rdi+r8*4]
    1.00  cmp r10d,ecx
    1.00  jae L23
    0.84  mov r11d,DWORD PTR [rdi+r9*4]
    0.84  mov DWORD PTR [rdi+r8*4],r11d
    0.84  mov DWORD PTR [rdi+r9*4],r10d
    0.84  add r9,0x1
    0.84  add r8,0x1
    0.84  cmp r8,rax
    0.84  jb L22
       ·  jmp L24
L23:
    0.16  add r8,0x1
    0.16  cmp r8,rax
    0.16  jb L22
L24:
       ·  mov r8,r9
       ·  cmp r8,rdx
       ·  jae L25
       ·  mov r9d,DWORD PTR [rdi+r8*4]
       ·  mov DWORD PTR [rdi+rax*4],r9d
       ·  mov DWORD PTR [rdi+r8*4],ecx
       ·  mov eax,0x0
       ·  mov rcx,rdx
       ·  mov rdx,rax
       ·  call L1
       ·  jmp L26
L25:
          mov eax,0x0
          mov rcx,rdx
          mov rdx,rax
          call L1
L26:
       ·  ret
a call starts here:
       ·  call L19
       ·  cmp eax,0x0
       ·  jne L20
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 102.68 for this machine code.
