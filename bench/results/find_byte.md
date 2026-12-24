# find_byte: a loop with two ways out

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

`i < n && …` becomes a 0 or a 1, and then a second test asks which. That is 12 instructions for a byte, and gcc needs 5.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.95 (2.08) | 0.98 (0.99) | 0.98 (1.00) | 0.96 (0.99) |
| 524,288 | 1.96 (2.34) | 0.98 (1.09) | 0.97 (1.06) | 0.96 (1.28) |
| 16,777,216 | 2.82 (3.36) | 1.93 (2.14) | 2.16 (2.27) | 2.02 (2.16) |
| instructions | 12.03 | 5.01 | 5.01 | 5.01 |
| bytes of code | 99 | 34 | 33 | 33 |

## Heather

```heather
// The first place of a byte, or `n`.
import std::word;

fn find_byte(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = 0;
    while i < n && xs[i] != c {
        i := i + 1;
    }
    i
}

// Every place that holds `c` is at the answer or after it.
theorem find_byte_first(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs), k: Nat, holds: nth(xs, k) == Some(c)): find_byte(xs, n, c, fits).toNat() <= k {
    apply Loop::repeat_rule(find_byte::loop(xs, n, c, fits), Refl(), λ i => i.toNat() <= k, λ i => i.toNat() <= k, done = λ i stop before => before, start = by omega);
    ?keeps := λ i test before => {
        have less: i < n := Condition::yes(Nat::le_decide(), Condition::also_left(_, _, test));
        have other: ¬(xs[i] == c) := Condition::yes(Condition::not(BitVec::eq_decide()), Condition::also_right(_, _, test));
        have differs: ¬(i.toNat() == k) := λ same => other(at_of_nth(xs, i.toNat(), _, c, by rw(same, holds)));
        have next: (i + 1).toNat() == i.toNat() + 1 := by omega;
        by omega
    };
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

size_t find_byte(const uint8_t *xs, size_t n, uint8_t c) {
    size_t i = 0;
    while (i < n && xs[i] != c) i++;
    return i;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  mov rax,rsi
       ·  mov rax,0x0                               ·  xor ecx,ecx
L2:                                                 ·  test rsi,rsi
    1.00  cmp rax,rdx                               ·  jne L2
    1.00  jae L3                                       ret
    1.00  movzx esi,BYTE PTR [rdi+rax*1]               nop DWORD PTR [rax+rax*1+0x0]
    1.00  mov r8,0x0                         L1:
    1.00  cmp sil,cl                             1.00  add rcx,0x1
    1.00  setne r8b                              1.00  cmp rax,rcx
    1.00  mov rsi,r8                             1.00  je L3
    1.00  jmp L4                             L2:
L3:                                              1.00  cmp BYTE PTR [rdi+rcx*1],dl
          mov rsi,0x0                            1.00  jne L1
L4:                                                 ·  mov rax,rcx
    1.00  cmp sil,0x0                        L3:
    1.00  je L5                                     ·  ret
    1.00  add rax,0x1                                  cs nop WORD PTR [rax+rax*1+0x0]
    1.00  jmp L2                                       nop DWORD PTR [rax+0x0]
L5:
       ·  ret
L6:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `6fb2977bc8cdafab` for this machine code.
