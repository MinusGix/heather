# heapsort: places that double in each round, so no test may wrap

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2`. It costs little: gcc needs two thirds of the instructions and is 6 percent faster.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 227.92 (228.76) | 213.00 (214.15) | 200.47 (253.68) | 186.07 (196.74) |
| 131,072 | 341.92 (349.31) | 323.70 (326.07) | 355.04 (385.24) | 285.08 (294.64) |
| 1,048,576 | 449.07 (561.54) | 438.18 (471.47) | 447.41 (506.31) | 412.23 (495.32) |
| instructions | 231.80 | 156.21 | 145.77 | 133.68 |
| bytes of code | 450 | 73 | 283 | 289 |

## Heather

```heather
// Heapsort in place. The word at `i` is at least as large as those at `2 * i + 1` and
// `2 * i + 2`, so the largest is in front.
import std::word;
import native::native;
import native::forms;
import std::data::list::buffer;

// The larger of the words at `left` and next to it.
fn larger(n: Nat, a: Buffer(u32, n), left, m: u64, some: left < m, fits: m.toNat() <= n) → u64 {
    if left + 1 < m {
        if a[left] < a[left + 1] { left + 1 } else { left }
    } else {
        left
    }
}

theorem either(P: u64 → Sort, a, b: u64, c: Bool, h: P(a), g: P(b)): P(if c { a } else { b }) {
    match c {
        true => h,
        false => g
    }
}

theorem larger_is_there(n: Nat, a: Buffer(u32, n), left, m: u64, some: left < m, fits: m.toNat() <= n): And::<left <= larger(n, a, left, m, some, fits), larger(n, a, left, m, some, fits) < m> {
    have first: And::<left <= left, left < m> := And::mk(by omega, some);
    if right: left + 1 < m { either(|k| And::<left <= k, k < m>, _, _, _, And::mk(by omega, right), first) } else { first }
}

// Let the word at `start` sink below the larger ones, among the first `m`.
fn sink(n: Nat, a: &mut Buffer(u32, n), start, m: u64, fits: m.toNat() <= n) → Unit {
    let mut i = start;
    while 2 * i.toNat() + 1 < m.toNat() decreases m.toNat() - i.toNat() {
        have some: 2 * i + 1 < m := by omega;
        let k = larger(n, a, 2 * i + 1, m, some, fits);
        have there: And::<2 * i + 1 <= k, k < m> := larger_is_there(n, a, 2 * i + 1, m, some, fits);
        have after: 2 * i + 1 <= k := there.left;
        have before: k < m := there.right;
        let x = a[i];
        if x < a[k] {
            a[i] := a[k];
            a[k] := x;
            i := k;
        } else {
            i := m;
        }
    }
}

// Functions that others call need these two lines to be compiled.
fn sink_native → Native(sink) { by read }

register native sink_native;

fn heapsort(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    let mut i = n >> 1;
    while 0 < i {
        i := i - 1;
        sink(n.toNat(), &mut a, i, n, by omega);
    }
    let mut m = n;
    while 1 < m && m <= n {
        m := m - 1;
        let x = a[0];
        a[0] := a[m];
        a[m] := x;
        sink(n.toNat(), &mut a, 0, m, by omega);
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* Let the word at `i` sink below the larger ones, among the first `m`. */
static void sink(uint32_t *xs, size_t i, size_t m) {
    while (2 * i + 1 < m) {
        size_t k = 2 * i + 1;
        if (k + 1 < m && xs[k] < xs[k + 1]) k++;
        uint32_t x = xs[i];
        if (x >= xs[k]) return;
        xs[i] = xs[k];
        xs[k] = x;
        i = k;
    }
}

void heapsort(uint32_t *xs, size_t n) {
    for (size_t i = n >> 1; i > 0;) sink(xs, --i, n);
    for (size_t m = n; m > 1;) {
        m--;
        uint32_t x = xs[0];
        xs[0] = xs[m];
        xs[m] = x;
        sink(xs, 0, m);
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  push rbp
    1.50  sub rsp,0x8                               ·  mov rbp,rsi
    1.50  mov rax,rcx                               ·  shr rbp,1
    1.50  sub rax,0x2                               ·  push rbx
    1.50  mov QWORD PTR [rsp],r15                   ·  je L3
L2:                                                 ·  mov rbx,rdi
    7.99  movabs r8,0x7fffffffffffffff              ·  mov rdx,rsi
    7.99  cmp rdx,r8                         L1:
    7.99  ja L8                                  0.50  sub rbp,0x1
    7.99  mov r8,0x2                             0.50  mov rdi,rbx
    7.99  cmp r8,rcx                             0.50  mov rsi,rbp
    7.99  ja L7                                  0.50  call <sink>
    7.98  mov r8,rdx                             0.50  test rbp,rbp
    7.98  shl r8,1                               0.50  jne L1
    7.98  cmp r8,rax                                ·  nop DWORD PTR [rax+0x0]
    7.98  ja L6                              L2:
    6.49  mov r9,r8                              1.00  sub rdx,0x1
    6.49  add r9,0x1                             1.00  mov eax,DWORD PTR [rbx]
    6.49  add r8,0x2                             1.00  xor esi,esi
    6.49  cmp r8,rcx                             1.00  mov rdi,rbx
    6.49  jae L3                                 1.00  mov ecx,DWORD PTR [rbx+rdx*4]
    6.46  mov r10d,DWORD PTR [rdi+r9*4]          1.00  mov DWORD PTR [rbx],ecx
    6.46  mov r11d,DWORD PTR [rdi+r8*4]          1.00  mov DWORD PTR [rbx+rdx*4],eax
    6.46  cmp r10d,r11d                          1.00  call <sink>
    6.46  jb L4                                  1.00  cmp rdx,0x1
    3.38  mov r8,r9                              1.00  jne L2
    3.38  jmp L4                             L3:
L3:                                                 ·  pop rbx
    0.04  mov r8,r9                                 ·  pop rbp
L4:                                                 ·  ret
    6.49  mov r9d,DWORD PTR [rdi+rdx*4]                nop DWORD PTR [rax+0x0]
    6.49  mov r10d,DWORD PTR [rdi+r8*4]        143.21  in sink
    6.49  cmp r9d,r10d
    6.49  jae L5
    6.19  mov DWORD PTR [rdi+rdx*4],r10d
    6.19  mov DWORD PTR [rdi+r8*4],r9d
    6.19  mov rdx,r8
    6.19  jmp L2
L5:
    0.30  mov rdx,rcx
    0.30  jmp L2
L6:
    1.49  mov r15,QWORD PTR [rsp]
    1.49  mov rax,rdi
    1.49  mov rdx,rsi
    1.49  jmp L9
L7:
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  jmp L9
L8:
          mov r15,QWORD PTR [rsp]
          mov rax,rdi
          mov rdx,rsi
L9:
    1.50  add rsp,0x8
    1.50  ret
L10:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
L11:
       ·  sub rsp,0x28
       ·  mov rax,rdx
       ·  shr rax,1
       ·  mov QWORD PTR [rsp],r12
       ·  mov QWORD PTR [rsp+0x8],r13
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov QWORD PTR [rsp+0x18],r15
       ·  mov r12,rax
       ·  mov r13,rdx
L12:
    0.50  cmp r12,0x0
    0.50  jne L16
       ·  mov QWORD PTR [rsp+0x20],rbp
       ·  mov rbp,r13
L13:
    1.00  mov rax,0x1
    1.00  cmp rax,r13
    1.00  jae L15
    1.00  cmp r13,rbp
    1.00  ja L14
    1.00  mov eax,DWORD PTR [rdi+r12*4]
    1.00  sub r13,0x1
    1.00  mov ecx,DWORD PTR [rdi+r13*4]
    1.00  mov DWORD PTR [rdi+r12*4],ecx
    1.00  mov DWORD PTR [rdi+r13*4],eax
    1.00  mov rdx,r12
    1.00  mov rcx,r13
    1.00  call L1
    1.00  mov rdi,rax
    1.00  mov rsi,rdx
    1.00  jmp L13
L14:
          mov rbp,QWORD PTR [rsp+0x20]
          mov r12,QWORD PTR [rsp]
          mov r13,QWORD PTR [rsp+0x8]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x18]
          mov rax,rdi
          mov rdx,rsi
          jmp L17
L15:
       ·  mov rbp,QWORD PTR [rsp+0x20]
       ·  mov r12,QWORD PTR [rsp]
       ·  mov r13,QWORD PTR [rsp+0x8]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x18]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  jmp L17
L16:
    0.50  sub r12,0x1
    0.50  mov rdx,r12
    0.50  mov rcx,r13
    0.50  call L1
    0.50  mov rdi,rax
    0.50  mov rsi,rdx
    0.50  jmp L12
L17:
       ·  add rsp,0x28
       ·  ret
a call starts here:
       ·  call L10
       ·  cmp eax,0x0
       ·  jne L11
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `2d1c6f7e4cd9237c` for this machine code.
