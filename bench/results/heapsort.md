# heapsort: places that double in each round, so no test may wrap

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2`. It costs little: gcc needs two thirds of the instructions and is only a few percent faster. **This was written for older machine code, with 198.85 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 212.30 (209.13–228.54) | 215.25 (208.71–222.35) | 216.08 (199.99–218.69) | 197.90 (188.11–202.94) |
| 131,072 | 317.23 (314.82–346.10) | 319.26 (306.12–330.99) | 316.47 (293.20–328.32) | 293.22 (276.11–304.80) |
| 1,048,576 | 436.69 (432.49–468.49) | 445.47 (417.18–458.19) | 437.11 (422.38–451.24) | 406.36 (397.22–417.90) |
| instructions | 181.38 | 156.21 | 145.77 | 133.68 |
| bytes of code | 528 | 73 | 283 | 289 |

## Heather

```heather
// Heapsort in place. The word at `i` is at least as large as those at `2 * i + 1` and
// `2 * i + 2`, so the largest is in front.
import std::word;
import std::data::list::buffer;

// The larger of the words at `left` and next to it.
fn larger(n: ℕ, a: Buffer(u32, n), left, m: u64, some: left < m, fits: m.toNat() <= n) → u64 {
    if left + 1 < m {
        if a[left] < a[left + 1] { left + 1 } else { left }
    } else {
        left
    }
}

theorem either(P: u64 → Sort, a, b: u64, c: Bool, h: P(a), g: P(b)): P(if c { a } else { b }) {
    match c {
        true => h,
        false => g,
    }
}

theorem larger_is_there(n: ℕ, a: Buffer(u32, n), left, m: u64, some: left < m, fits: m.toNat() <= n):
    left <= larger(n, a, left, m, some, fits) ∧ larger(n, a, left, m, some, fits) < m
{
    have first: left <= left ∧ left < m := And::mk(by omega, some);
    if right: left + 1 < m { either(λ k => left <= k ∧ k < m, _, _, _, And::mk(by omega, right), first) } else { first }
}

// Let the word at `start` sink below the larger ones, among the first `m`.
fn sink(n: ℕ, a: &mut Buffer(u32, n), start, m: u64, fits: m.toNat() <= n) → Unit {
    let mut i := start;
    while 2 * i.toNat() + 1 < m.toNat() decreases m.toNat() - i.toNat() {
        have some: 2 * i + 1 < m := by omega;
        let k := larger(n, a, 2 * i + 1, m, some, fits);
        have there: 2 * i + 1 <= k ∧ k < m := larger_is_there(n, a, 2 * i + 1, m, some, fits);
        have after: 2 * i + 1 <= k := there.left;
        have before: k < m := there.right;
        let x := a[i];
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

fn heapsort(xs: List<u32>, n: u64, fits: n.toNat() <= xs.len()) → List<u32> {
    let mut a := Buffer::mk(xs, fits);
    let mut i := n >> 1;
    while 0 < i {
        i := i - 1;
        sink(n.toNat(), &mut a, i, n, by omega);
    }
    let mut m := n;
    while 1 < m {
        m := m - 1;
        let x := a[0];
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
Heather                                     gcc -O2
L1:                                                ·  push rbp
       ·  sub rsp,0x18                             ·  mov rbp,rsi
       ·  movabs rax,0x7fffffffffffffff            ·  shr rbp,1
       ·  lea rcx,[rdx-0x2]                        ·  push rbx
       ·  mov r8,rdx                               ·  je L3
       ·  shr r8,1                                 ·  mov rbx,rdi
       ·  mov QWORD PTR [rsp],r13                  ·  mov rdx,rsi
       ·  mov QWORD PTR [rsp+0x8],r14       L1:
       ·  mov QWORD PTR [rsp+0x10],r15          0.50  sub rbp,0x1
       ·  cmp r8,0x0                            0.50  mov rdi,rbx
       ·  je L10                                0.50  mov rsi,rbp
L2:                                             0.50  call <sink>
    0.50  sub r8,0x1                            0.50  test rbp,rbp
    0.50  mov r9,r8                             0.50  jne L1
    0.50  cmp r8,rax                               ·  nop DWORD PTR [rax+0x0]
    0.50  ja L9                             L2:
L3:                                             1.00  sub rdx,0x1
    1.44  cmp rdx,0x2                           1.00  mov eax,DWORD PTR [rbx]
    1.44  jb L8                                 1.00  xor esi,esi
    1.44  mov r10,r8                            1.00  mov rdi,rbx
    1.44  shl r10,1                             1.00  mov ecx,DWORD PTR [rbx+rdx*4]
    1.44  cmp r10,rcx                           1.00  mov DWORD PTR [rbx],ecx
    1.44  ja L7                                 1.00  mov DWORD PTR [rbx+rdx*4],eax
    0.94  lea r11,[r10+0x1]                     1.00  call <sink>
    0.94  add r10,0x2                           1.00  cmp rdx,0x1
    0.94  cmp r10,rdx                           1.00  jne L2
    0.94  jae L4                            L3:
    0.93  mov r13d,DWORD PTR [rdi+r11*4]           ·  pop rbx
    0.93  mov r14d,DWORD PTR [rdi+r10*4]           ·  pop rbp
    0.93  cmp r13d,r14d                            ·  ret
    0.93  jb L5                                       nop DWORD PTR [rax+0x0]
    0.46  mov r10,r11                         143.21  in sink
    0.46  jmp L5
L4:
    0.01  mov r10,r11
L5:
    0.94  mov r11d,DWORD PTR [rdi+r8*4]
    0.94  mov r13d,DWORD PTR [rdi+r10*4]
    0.94  cmp r11d,r13d
    0.94  jae L6
    0.77  mov DWORD PTR [rdi+r8*4],r13d
    0.77  mov DWORD PTR [rdi+r10*4],r11d
    0.77  mov r8,r10
    0.77  cmp r8,rax
    0.77  jbe L3
          jmp L9
L6:
    0.17  mov r8,rdx
    0.17  cmp r8,rax
    0.17  jbe L3
          jmp L9
L7:
    0.50  mov r8,r9
    0.50  cmp r8,0x0
    0.50  je L10
    0.50  jmp L2
L8:
          mov r8,r9
          cmp r8,0x0
          je L10
          jmp L2
L9:
          mov r8,r9
          cmp r8,0x0
          jne L2
L10:
       ·  cmp rdx,0x1
       ·  jbe L19
L11:
    1.00  mov ecx,DWORD PTR [rdi+r8*4]
    1.00  lea r9,[rdx-0x1]
    1.00  mov r10d,DWORD PTR [rdi+r9*4]
    1.00  mov DWORD PTR [rdi+r8*4],r10d
    1.00  mov DWORD PTR [rdi+r9*4],ecx
    1.00  lea rcx,[rdx-0x3]
    1.00  mov r10,r8
    1.00  cmp r8,rax
    1.00  ja L18
L12:
    6.55  cmp rdx,0x2
    6.55  je L16
    6.54  mov r11,r8
    6.54  shl r11,1
    6.54  cmp r11,rcx
    6.54  ja L17
    5.55  lea r13,[r11+0x1]
    5.55  add r11,0x2
    5.55  cmp r11,r9
    5.55  jae L13
    5.53  mov r14d,DWORD PTR [rdi+r13*4]
    5.53  mov r15d,DWORD PTR [rdi+r11*4]
    5.53  cmp r14d,r15d
    5.53  jb L14
    2.92  mov r11,r13
    2.92  jmp L14
L13:
    0.02  mov r11,r13
L14:
    5.55  mov r13d,DWORD PTR [rdi+r8*4]
    5.55  mov r14d,DWORD PTR [rdi+r11*4]
    5.55  cmp r13d,r14d
    5.55  jae L15
    5.42  mov DWORD PTR [rdi+r8*4],r14d
    5.42  mov DWORD PTR [rdi+r11*4],r13d
    5.42  mov r8,r11
    5.42  cmp r8,rax
    5.42  jbe L12
          jmp L18
L15:
    0.13  mov r8,r9
    0.13  cmp r8,rax
    0.13  jbe L12
          jmp L18
L16:
       ·  mov rdx,r9
       ·  mov r8,r10
       ·  cmp rdx,0x1
       ·  ja L11
       ·  jmp L19
L17:
    0.99  mov rdx,r9
    0.99  mov r8,r10
    0.99  cmp rdx,0x1
    0.99  ja L11
          jmp L19
L18:
          mov rdx,r9
          mov r8,r10
          cmp rdx,0x1
          ja L11
L19:
       ·  mov r13,QWORD PTR [rsp]
       ·  mov r14,QWORD PTR [rsp+0x8]
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x18
       ·  ret
L20:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L20
       ·  cmp eax,0x0
       ·  jne L1
          ud2
```

`instructions` in bench/programs.toml is 181.38 for this machine code.
