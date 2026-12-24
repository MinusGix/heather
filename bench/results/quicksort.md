# quicksort: recursion, and a partition

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop for the buffer and the place. Two of its three tests, `lo <= i` and `i <= j`, are always true and only there for the proof. [Without them](../what-if/never_false/quicksort.s) it takes 161 to 166 cycles, so they are half of the distance to gcc. [The rest](../../docs/native/processor-model-design.md#a-second-example-why-quicksort-is-slower-than-gccs) is waiting for wrong guesses, as in gcc's. **This was written for older machine code, with 160.26 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 177.29 (175.74–179.58) | 146.49 (142.01–152.21) | 152.71 (151.72–153.32) | 145.22 (142.25–151.65) |
| 131,072 | 255.26 (252.61–261.18) | 218.03 (207.27–225.58) | 221.94 (219.20–223.15) | 212.85 (180.90–219.07) |
| 1,048,576 | 299.75 (290.43–308.40) | 257.85 (245.22–268.07) | 258.85 (254.59–261.01) | 252.95 (244.36–257.51) |
| instructions | 154.26 | 89.41 | 90.86 | 94.60 |
| bytes of code | 626 | 10 | 134 | 5 |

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
Heather                                      gcc -O2
L1:                                                 ·  mov rdx,rsi
    1.00  sub rsp,0x8                               ·  xor esi,esi
    1.00  lea rax,[rcx-0x1]                         ·  jmp <sort>
    1.00  mov r8d,DWORD PTR [rdi+rax*4]                nop WORD PTR [rax+rax*1+0x0]
    1.00  mov QWORD PTR [rsp],r15               89.39  in sort
    1.00  mov r9,rdx
    1.00  mov r10,rdx
    1.00  cmp rdx,r9
    1.00  ja L6
L2:
    8.82  cmp r9,r10
    8.82  ja L5
    8.82  cmp r10,rax
    8.82  jae L4
    7.82  mov r11d,DWORD PTR [rdi+r10*4]
    7.82  cmp r11d,r8d
    7.82  jae L3
    4.00  mov r15d,DWORD PTR [rdi+r9*4]
    4.00  mov DWORD PTR [rdi+r10*4],r15d
    4.00  mov DWORD PTR [rdi+r9*4],r11d
    4.00  add r9,0x1
    4.00  add r10,0x1
    4.00  cmp rdx,r9
    4.00  jbe L2
          jmp L6
L3:
    3.82  add r10,0x1
    3.82  cmp rdx,r9
    3.82  jbe L2
          jmp L6
L4:
    1.00  mov rdx,r9
    1.00  mov r15,QWORD PTR [rsp]
    1.00  mov r9,rsi
    1.00  mov rsi,rdi
    1.00  mov rdi,r9
    1.00  jmp L7
L5:
          mov rdx,r9
          mov r15,QWORD PTR [rsp]
          mov r9,rsi
          mov rsi,rdi
          mov rdi,r9
          jmp L7
L6:
          mov rdx,r9
          mov r15,QWORD PTR [rsp]
          mov r9,rsi
          mov rsi,rdi
          mov rdi,r9
L7:
    1.00  cmp rdx,rcx
    1.00  jae L8
    1.00  mov ecx,DWORD PTR [rsi+rdx*4]
    1.00  mov DWORD PTR [rsi+rax*4],ecx
    1.00  mov DWORD PTR [rsi+rdx*4],r8d
    1.00  mov rax,rdx
    1.00  mov rdx,rsi
    1.00  mov rcx,rdi
    1.00  jmp L9
L8:
          mov rax,rdx
          mov rdx,rsi
          mov rcx,rdi
L9:
    1.00  add rsp,0x8
    1.00  ret
L10:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
L11:
    1.00  sub rsp,0x18
    1.00  cmp rdx,r8
    1.00  ja L15
    1.00  cmp r8,rcx
    1.00  jae L14
    1.00  cmp rdx,r8
    1.00  jae L12
    0.44  mov QWORD PTR [rsp],rdx
    0.44  mov QWORD PTR [rsp+0x8],r8
    0.44  mov QWORD PTR [rsp+0x10],rcx
    0.44  mov rcx,r8
    0.44  call L1
    0.44  mov rsi,rcx
    0.44  mov r8,QWORD PTR [rsp+0x8]
    0.44  mov rdi,rax
    0.44  mov rax,rdx
    0.44  mov rdx,QWORD PTR [rsp]
    0.44  mov rcx,QWORD PTR [rsp+0x10]
    0.44  mov QWORD PTR [rsp],r8
    0.44  mov QWORD PTR [rsp+0x8],rcx
    0.44  mov rcx,r8
    0.44  mov r8,rdi
    0.44  mov rdi,rax
    0.44  call L11
    0.44  mov r8,QWORD PTR [rsp]
    0.44  mov rcx,QWORD PTR [rsp+0x8]
    0.44  add r8,0x1
    0.44  cmp r8,rcx
    0.44  jae L16
    0.33  mov QWORD PTR [rsp],r8
    0.33  mov QWORD PTR [rsp+0x8],rcx
    0.33  mov rdi,rax
    0.33  mov rsi,rdx
    0.33  mov rdx,r8
    0.33  call L1
    0.33  mov r8,QWORD PTR [rsp]
    0.33  mov rsi,rax
    0.33  mov rax,rdx
    0.33  mov rdx,rcx
    0.33  mov rcx,QWORD PTR [rsp+0x8]
    0.33  mov rdi,rax
    0.33  mov rax,rsi
    0.33  mov rsi,rdx
    0.33  mov rdx,r8
    0.33  mov r8,rax
    0.33  call L11
    0.33  jmp L16
L12:
    0.56  add r8,0x1
    0.56  cmp r8,rcx
    0.56  jae L13
    0.23  mov QWORD PTR [rsp],r8
    0.23  mov QWORD PTR [rsp+0x8],rcx
    0.23  mov rdx,r8
    0.23  call L1
    0.23  mov r8,QWORD PTR [rsp]
    0.23  mov rsi,rax
    0.23  mov rax,rdx
    0.23  mov rdx,rcx
    0.23  mov rcx,QWORD PTR [rsp+0x8]
    0.23  mov rdi,rax
    0.23  mov rax,rsi
    0.23  mov rsi,rdx
    0.23  mov rdx,r8
    0.23  mov r8,rax
    0.23  call L11
    0.23  jmp L16
L13:
    0.33  mov rax,rdi
    0.33  mov rdx,rsi
    0.33  jmp L16
L14:
          mov rax,rdi
          mov rdx,rsi
          jmp L16
L15:
          mov rax,rdi
          mov rdx,rsi
L16:
    1.00  add rsp,0x18
    1.00  ret
L17:
       ·  sub rsp,0x8
       ·  cmp rdx,0x0
       ·  jne L18
          mov rax,rdi
          mov rdx,rsi
          jmp L19
L18:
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
       ·  call L11
L19:
       ·  add rsp,0x8
       ·  ret
a call starts here:
       ·  call L10
       ·  cmp eax,0x0
       ·  jne L17
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 154.26 for this machine code.
