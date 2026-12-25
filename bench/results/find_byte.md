# find_byte: a loop with two ways out

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, with two tests in a round, as the source has them. gcc makes no vectors for it. `find_in_lanes` has them.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.00 (0.99–1.01) | 0.97 (0.96–0.98) | 1.00 (0.98–1.01) | 1.01 (0.93–1.01) |
| 524,288 | 1.00 (0.99–1.00) | 0.97 (0.97–0.99) | 0.97 (0.93–1.00) | 1.00 (0.99–1.00) |
| 16,777,216 | 2.06 (1.13–2.23) | 2.11 (1.15–2.20) | 2.12 (1.23–2.19) | 2.07 (1.17–2.16) |
| instructions | 6.03 | 5.01 | 5.01 | 5.01 |
| bytes of code | 69 | 34 | 33 | 33 |

## Heather

```heather
// The first place of a byte, or `n`.
import std::word;

fn find_byte(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= xs.len()) → u64 {
    let mut i := 0;
    while i < n && xs[i] != c {
        i := i + 1;
    }
    i
}

// Every place that holds `c` is at the answer or after it.
theorem find_byte_first(
    xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= xs.len(), k: ℕ,
    holds: xs.get(k) = Some(c),
): find_byte(xs, n, c, fits).toNat() <= k {
    apply Loop::repeat_rule(find_byte::loop(xs, n, c, fits), Refl(), λ i => i.toNat() <= k, λ i => i.toNat() <= k, done = λ i stop before => before, start = by omega);
    ?keeps := λ i test before => {
        have less: i < n := Condition::yes(Nat::le_decide, Condition::also_left(_, _, test));
        have other: ¬(xs[i] = c) :=
            Condition::yes(Condition::not(BitVec::eq_decide), Condition::also_right(_, _, test));
        have differs: ¬(i.toNat() = k) := λ same => other(at_of_nth(xs, i.toNat(), _, c, by rw(same, holds)));
        have next: (i + 1).toNat() = i.toNat() + 1 := by omega;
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
       ·  mov eax,0x0                               ·  xor ecx,ecx
       ·  cmp rax,rdx                               ·  test rsi,rsi
       ·  jae L3                                    ·  jne L2
L2:                                                    ret
    1.00  movzx esi,BYTE PTR [rdi+rax*1]               nop DWORD PTR [rax+rax*1+0x0]
    1.00  cmp sil,cl                         L1:
    1.00  je L3                                  1.00  add rcx,0x1
    1.00  add rax,0x1                            1.00  cmp rax,rcx
    1.00  cmp rax,rdx                            1.00  je L3
    1.00  jb L2                              L2:
L3:                                              1.00  cmp BYTE PTR [rdi+rcx*1],dl
       ·  ret                                    1.00  jne L1
L4:                                                 ·  mov rax,rcx
       ·  mov eax,0x0                        L3:
       ·  cmp rdx,rsi                               ·  ret
       ·  setbe al                                     cs nop WORD PTR [rax+rax*1+0x0]
       ·  ret                                          nop DWORD PTR [rax+0x0]
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`instructions` in bench/programs.toml is 6.03 for this machine code.
