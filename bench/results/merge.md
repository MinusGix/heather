# merge: three buffers, and two places that move by turns

2026-12-24 05:18 UTC, commit d72afa70e with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The buffer goes from one loop to the function that copies the rest, and that can't be read.

Cycles for one word: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 4,096 | 3.02 (3.02) | 2.07 (2.08) | 2.59 (2.88) |
| 131,072 | 10.16 (10.55) | 9.36 (9.71) | 11.49 (11.84) |
| 2,097,152 | 11.24 (11.26) | 10.43 (10.52) | 12.72 (12.92) |
| instructions | 12.58 | 11.61 | 13.12 |
| bytes of code | 193 | 217 | 581 |

The compiler refuses `merge`:

```
`read` can't make code for `Loop::run(Loop::mk(|x: …| …, |x: …| …), (….fst, ….snd)).fst.items`: this is not there at run time (in `merge`)
```

## Heather

```heather
// Merge two sorted lists into a third.
import std::word;
import std::data::list::buffer;

// What is left of `xs`, from place `i` on. `j` words of the other list are out already.
fn copy_rest(k: Nat, out: &mut Buffer(u32, k), xs, ys: List<u32>, i, j: u64, room: len(xs) + len(ys) <= k, small: k < pow(2, 64)) → Unit {
    let mut i = i;
    while i.toNat() < len(xs) && j.toNat() <= len(ys) {
        out[i + j] := xs[i];
        i := i + 1;
    }
}

fn merge(to, xs, ys: List<u32>, room: len(xs) + len(ys) <= len(to), small: len(to) < pow(2, 64)) → List<u32> {
    let mut out = Buffer::mk(to, room);
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i.toNat() < len(xs) && j.toNat() < len(ys) {
        if xs[i] <= ys[j] {
            out[i + j] := xs[i];
            i := i + 1;
        } else {
            out[i + j] := ys[j];
            j := j + 1;
        }
    }
    copy_rest(len(xs) + len(ys), &mut out, xs, ys, i, j, by omega, by omega);
    copy_rest(len(xs) + len(ys), &mut out, ys, xs, j, i, by omega, by omega);
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void merge(uint32_t *restrict to, const uint32_t *xs, size_t n, const uint32_t *ys, size_t m) {
    size_t i = 0, j = 0;
    while (i < n && j < m) {
        if (xs[i] <= ys[j]) { to[i + j] = xs[i]; i++; }
        else { to[i + j] = ys[j]; j++; }
    }
    while (i < n) { to[i + j] = xs[i]; i++; }
    while (j < m) { to[i + j] = ys[j]; j++; }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  push r14
       ·  xor eax,eax
       ·  mov r14,rcx
       ·  push r13
       ·  mov r13,rdi
       ·  mov rdi,rsi
       ·  push r12
       ·  mov r12,rdx
       ·  push rbp
       ·  mov rbp,r8
       ·  push rbx
       ·  xor ebx,ebx
       ·  test rdx,rdx
       ·  je L4
       ·  test r8,r8
       ·  jne L3
          jmp L4
          nop WORD PTR [rax+rax*1+0x0]
L1:
    0.49  mov edx,ecx
    0.49  add rax,0x1
    0.49  mov DWORD PTR [rsi],edx
    0.49  cmp rbx,rbp
    0.49  jae L4
L2:
    0.99  cmp rax,r12
    0.99  jae L6
L3:
    0.99  mov ecx,DWORD PTR [rdi+rax*4]
    0.99  mov edx,DWORD PTR [r14+rbx*4]
    0.99  lea rsi,[rbx+rax*1]
    0.99  lea rsi,[r13+rsi*4+0x0]
    0.99  cmp edx,ecx
    0.99  jae L1
    0.50  add rbx,0x1
    0.50  mov DWORD PTR [rsi],edx
    0.50  cmp rbx,rbp
    0.50  jb L2
L4:
       ·  cmp rax,r12
       ·  jae L6
       ·  mov rdx,r12
       ·  lea rsi,[rdi+rax*4]
       ·  sub rdx,rax
       ·  add rax,rbx
       ·  shl rdx,0x2
       ·  lea rdi,[r13+rax*4+0x0]
       ·  call <_init+0x30>
       ·  cmp rbx,rbp
       ·  jae L7
L5:
          sub rbp,rbx
          add r12,rbx
          lea rsi,[r14+rbx*4]
          pop rbx
          lea rdi,[r13+r12*4+0x0]
          lea rdx,[rbp*4+0x0]
          pop rbp
          pop r12
          pop r13
          pop r14
          jmp <_init+0x30>
          nop WORD PTR [rax+rax*1+0x0]
L6:
          mov r12,rax
          cmp rbx,rbp
          jb L5
L7:
       ·  pop rbx
       ·  pop rbp
       ·  pop r12
       ·  pop r13
       ·  pop r14
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
       ·  in .plt
    0.06  in __memcpy_avx512_unaligned_erms
```
