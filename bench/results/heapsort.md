# heapsort: places that double in each round, so no test may wrap

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2`. It costs little: gcc needs two thirds of the instructions and is only a few percent faster. **This was written for older machine code, with 220.01 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 215.44 (210.96–222.80) | 218.89 (212.17–224.24) | 213.56 (208.01–224.56) | 196.45 (193.33–198.04) |
| 131,072 | 331.35 (318.90–336.66) | 327.21 (315.28–332.66) | 320.67 (310.01–332.28) | 296.53 (288.39–304.87) |
| 1,048,576 | 430.38 (406.34–445.42) | 430.01 (418.58–440.92) | 428.33 (413.52–434.30) | 392.68 (382.69–404.05) |
| instructions | 189.35 | 156.21 | 145.77 | 133.68 |
| bytes of code | 567 | 73 | 283 | 289 |

## Heather

```heather
// Heapsort in place. The word at `i` is at least as large as those at `2 * i + 1` and
// `2 * i + 2`, so the largest is in front.
import std::word;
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
Heather                                     gcc -O2
L1:                                                ·  push rbp
       ·  sub rsp,0x10                             ·  mov rbp,rsi
       ·  lea rax,[rdx-0x2]                        ·  shr rbp,1
       ·  mov rcx,rdx                              ·  push rbx
       ·  shr rcx,1                                ·  je L3
       ·  mov QWORD PTR [rsp],r14                  ·  mov rbx,rdi
       ·  mov QWORD PTR [rsp+0x8],r15              ·  mov rdx,rsi
       ·  cmp rcx,0x0                       L1:
       ·  je L10                                0.50  sub rbp,0x1
L2:                                             0.50  mov rdi,rbx
    0.50  sub rcx,0x1                           0.50  mov rsi,rbp
    0.50  mov r8,rcx                            0.50  call <sink>
    0.50  movabs r9,0x7fffffffffffffff          0.50  test rbp,rbp
    0.50  cmp rcx,r9                            0.50  jne L1
    0.50  ja L9                                    ·  nop DWORD PTR [rax+0x0]
L3:                                         L2:
    1.44  cmp rdx,0x2                           1.00  sub rdx,0x1
    1.44  jb L8                                 1.00  mov eax,DWORD PTR [rbx]
    1.44  mov r9,rcx                            1.00  xor esi,esi
    1.44  shl r9,1                              1.00  mov rdi,rbx
    1.44  cmp r9,rax                            1.00  mov ecx,DWORD PTR [rbx+rdx*4]
    1.44  ja L7                                 1.00  mov DWORD PTR [rbx],ecx
    0.94  lea r10,[r9+0x1]                      1.00  mov DWORD PTR [rbx+rdx*4],eax
    0.94  add r9,0x2                            1.00  call <sink>
    0.94  cmp r9,rdx                            1.00  cmp rdx,0x1
    0.94  jae L4                                1.00  jne L2
    0.93  mov r11d,DWORD PTR [rdi+r10*4]    L3:
    0.93  mov r14d,DWORD PTR [rdi+r9*4]            ·  pop rbx
    0.93  cmp r11d,r14d                            ·  pop rbp
    0.93  jb L5                                    ·  ret
    0.46  mov r9,r10                                  nop DWORD PTR [rax+0x0]
    0.46  jmp L5                              143.21  in sink
L4:
    0.01  mov r9,r10
L5:
    0.94  mov r10d,DWORD PTR [rdi+rcx*4]
    0.94  mov r11d,DWORD PTR [rdi+r9*4]
    0.94  cmp r10d,r11d
    0.94  jae L6
    0.77  mov DWORD PTR [rdi+rcx*4],r11d
    0.77  mov DWORD PTR [rdi+r9*4],r10d
    0.77  mov rcx,r9
    0.77  movabs r9,0x7fffffffffffffff
    0.77  cmp rcx,r9
    0.77  jbe L3
          jmp L9
L6:
    0.17  mov rcx,rdx
    0.17  movabs r9,0x7fffffffffffffff
    0.17  cmp rcx,r9
    0.17  jbe L3
          jmp L9
L7:
    0.50  mov rcx,r8
    0.50  cmp rcx,0x0
    0.50  je L10
    0.50  jmp L2
L8:
          mov rcx,r8
          cmp rcx,0x0
          je L10
          jmp L2
L9:
          mov rcx,r8
          cmp rcx,0x0
          jne L2
L10:
       ·  cmp rdx,0x1
       ·  jbe L19
L11:
    1.00  mov eax,DWORD PTR [rdi+rcx*4]
    1.00  lea r8,[rdx-0x1]
    1.00  mov r9d,DWORD PTR [rdi+r8*4]
    1.00  mov DWORD PTR [rdi+rcx*4],r9d
    1.00  mov DWORD PTR [rdi+r8*4],eax
    1.00  lea rax,[rdx-0x3]
    1.00  mov r9,rcx
    1.00  movabs r10,0x7fffffffffffffff
    1.00  cmp rcx,r10
    1.00  ja L18
L12:
    6.55  cmp rdx,0x2
    6.55  je L16
    6.54  mov r10,rcx
    6.54  shl r10,1
    6.54  cmp r10,rax
    6.54  ja L17
    5.55  lea r11,[r10+0x1]
    5.55  add r10,0x2
    5.55  cmp r10,r8
    5.55  jae L13
    5.53  mov r14d,DWORD PTR [rdi+r11*4]
    5.53  mov r15d,DWORD PTR [rdi+r10*4]
    5.53  cmp r14d,r15d
    5.53  jb L14
    2.92  mov r10,r11
    2.92  jmp L14
L13:
    0.02  mov r10,r11
L14:
    5.55  mov r11d,DWORD PTR [rdi+rcx*4]
    5.55  mov r14d,DWORD PTR [rdi+r10*4]
    5.55  cmp r11d,r14d
    5.55  jae L15
    5.42  mov DWORD PTR [rdi+rcx*4],r14d
    5.42  mov DWORD PTR [rdi+r10*4],r11d
    5.42  mov rcx,r10
    5.42  movabs r10,0x7fffffffffffffff
    5.42  cmp rcx,r10
    5.42  jbe L12
          jmp L18
L15:
    0.13  mov rcx,r8
    0.13  movabs r10,0x7fffffffffffffff
    0.13  cmp rcx,r10
    0.13  jbe L12
          jmp L18
L16:
       ·  mov rdx,r8
       ·  mov rcx,r9
       ·  cmp rdx,0x1
       ·  ja L11
       ·  jmp L19
L17:
    0.99  mov rdx,r8
    0.99  mov rcx,r9
    0.99  cmp rdx,0x1
    0.99  ja L11
          jmp L19
L18:
          mov rdx,r8
          mov rcx,r9
          cmp rdx,0x1
          ja L11
L19:
       ·  mov r14,QWORD PTR [rsp]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x10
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
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 189.35 for this machine code.
