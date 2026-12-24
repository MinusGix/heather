# copy_bytes: is a loop recognised as a copy?

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One byte goes over in each round, and gcc sees that the loop is `memcpy`. One `rep movsb` would do the same.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.96 (0.98) | 0.02 (0.02) | 0.02 (0.02) | 0.02 (0.02) |
| 524,288 | 0.98 (1.23) | 0.07 (0.08) | 0.07 (0.07) | 0.07 (0.07) |
| 16,777,216 | 1.72 (1.99) | 0.24 (0.29) | 0.23 (0.25) | 0.25 (0.27) |
| instructions | 8.02 | 0.10 | 0.10 | 0.09 |
| bytes of code | 47 | 17 | 17 | 12 |

## Heather

```heather
// Copy one buffer into another.
import std::word;
import std::data::list::buffer;

fn copy_bytes(to, from: List<u8>, n: u64, room: n.toNat() <= len(to), fits: n.toNat() <= len(from)) → List<u8> {
    let mut out = Buffer::mk(to, room);
    for i in n {
        out[i] := from[i];
    }
    out.items
}

// The first `n` bytes come from `from`, and the rest stay as they were.
theorem copy_bytes_copies(to, from: List<u8>, n: u64, room: n.toNat() <= len(to), fits: n.toNat() <= len(from), k: Nat): let out = copy_bytes(to, from, n, room, fits); (k < n.toNat() → nth(out, k) == nth(from, k)) ∧ (n.toNat() <= k → nth(out, k) == nth(to, k)) {
    apply Loop::repeat_rule(copy_bytes::loop(to, from, n, room, fits), Refl(),
        λ s => s.fst <= n ∧ (k < s.fst.toNat() → nth(s.snd.items, k) == nth(from, k)) ∧ (s.fst.toNat() <= k → nth(s.snd.items, k) == nth(to, k)),
        λ out => (k < n.toNat() → nth(out.items, k) == nth(from, k)) ∧ (n.toNat() <= k → nth(out.items, k) == nth(to, k)),
        s = (0, Buffer::mk(to, room)), start = ⟨by omega, λ h => false_elim(below_zero(k, h)), λ h => Refl()⟩);
    ?keeps := λ s more before => {
        have less: s.fst < n := more;
        have next: (s.fst + 1).toNat() == s.fst.toNat() + 1 := by omega;
        ⟨by omega,
            λ h => if here: k == s.fst.toNat() {
                rw(here);
                chain(nth_put_at_same(_, _, _, _), flip(at_nth(from, _, _)))
            } else { chain(nth_put_at_other(_, _, _, _, k, here), before.right.left(by omega)) },
            λ h => chain(nth_put_at_other(_, _, _, _, k, λ e => by omega), before.right.right(by omega))⟩
    };
    ?done := λ s stop before => {
        have past: ¬(s.fst < n) := stop;
        ⟨λ h => before.right.left(by omega), λ h => before.right.right(by omega)⟩
    };
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void copy_bytes(uint8_t *restrict to, const uint8_t *restrict from, size_t n) {
    for (size_t i = 0; i < n; i++) to[i] = from[i];
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
       ·  mov rax,0x0                              ·  test rdx,rdx
L1:                                                ·  je L1
    1.00  cmp rax,r8                               ·  jmp <_init+0x38>
    1.00  jae L2                                      nop WORD PTR [rax+rax*1+0x0]
    1.00  mov rcx,rax                       L1:
    1.00  add rcx,0x1                                 ret
    1.00  movzx r9d,BYTE PTR [rdx+rax*1]              cs nop WORD PTR [rax+rax*1+0x0]
    1.00  mov BYTE PTR [rdi+rax*1],r9b                nop DWORD PTR [rax+rax*1+0x0]
    1.00  mov rax,rcx                              ·  in .plt
    1.00  jmp L1                                0.08  in __memcpy_avx512_unaligned_erms
L2:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
          nop
```

`code` in bench/programs.toml is `a31420021ba46d30` for this machine code.
