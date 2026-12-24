# find_byte: a loop with two ways out

2026-12-24 02:13 UTC, commit c6a199d86  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which. The byte before the answer needs 36 instructions, and gcc needs 5.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 4.90 (6.47) | 0.99 (1.06) | 0.97 (0.98) | 0.90 (1.13) |
| 524,288 | 5.08 (5.35) | 0.90 (1.35) | 0.89 (0.94) | 0.86 (1.20) |
| 16,777,216 | 5.94 (6.20) | 0.99 (1.88) | 0.95 (1.12) | 0.99 (1.75) |
| instructions | 36.00 | 5.01 | 5.01 | 5.01 |
| bytes of code | 191 | 34 | 33 | 33 |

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
Heather                                     gcc -O2
       ·  mov rax,0x0                              ·  mov rax,rsi
L1:                                                ·  xor ecx,ecx
    1.00  cmp rax,rdx                              ·  test rsi,rsi
    1.00  jae L2                                   ·  jne L2
    1.00  movzx esi,BYTE PTR [rdi+rax*1]              ret
    1.00  mov r8,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
    1.00  cmp sil,cl                        L1:
    1.00  setne r8b                             1.00  add rcx,0x1
L2:                                             1.00  cmp rax,rcx
    1.00  cmp rax,rdx                           1.00  je L3
    1.00  jae L3                            L2:
    1.00  movzx esi,BYTE PTR [rdi+rax*1]        1.00  cmp BYTE PTR [rdi+rcx*1],dl
    1.00  mov r8,0x0                            1.00  jne L1
    1.00  cmp sil,cl                               ·  mov rax,rcx
    1.00  setne r8b                         L3:
    1.00  mov rsi,r8                               ·  ret
    1.00  jmp L4                                      cs nop WORD PTR [rax+rax*1+0x0]
L3:                                                   nop DWORD PTR [rax+0x0]
          mov rsi,0x0
L4:
    1.00  cmp sil,0x0
    1.00  je L5
    1.00  add rax,0x1
    1.00  jmp L1
L5:
       ·  mov rax,0x0
L6:
    1.00  cmp rax,rdx
    1.00  jae L7
    1.00  movzx esi,BYTE PTR [rdi+rax*1]
    1.00  mov r8,0x0
    1.00  cmp sil,cl
    1.00  setne r8b
L7:
    1.00  cmp rax,rdx
    1.00  jae L8
    1.00  movzx esi,BYTE PTR [rdi+rax*1]
    1.00  mov r8,0x0
    1.00  cmp sil,cl
    1.00  setne r8b
    1.00  mov rsi,r8
    1.00  jmp L9
L8:
          mov rsi,0x0
L9:
    1.00  cmp sil,0x0
    1.00  je L10
    1.00  add rax,0x1
    1.00  jmp L6
L10:
       ·  ret
          nop
```

`code` in bench/programs.toml is `6727151226673927` for this machine code.
