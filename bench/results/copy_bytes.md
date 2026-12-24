# copy_bytes: is a loop recognised as a copy?

2026-12-24 03:54 UTC, commit 5882ac112  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One byte goes over in each round, and gcc sees that the loop is `memcpy`. One `rep movsb` would do the same.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.90 (0.99) | 0.02 (0.02) | 0.02 (0.02) | 0.02 (0.02) |
| 524,288 | 0.98 (1.46) | 0.07 (0.07) | 0.07 (0.07) | 0.07 (0.07) |
| 16,777,216 | 1.74 (2.20) | 0.24 (0.26) | 0.25 (0.27) | 0.24 (0.26) |
| instructions | 8.22 | 0.10 | 0.10 | 0.09 |
| bytes of code | 270 | 17 | 17 | 12 |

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
       ·  call 40216e <copy_bytes+0x6e>            ·  test rdx,rdx
       ·  cmp eax,0x0                              ·  je L1
       ·  jne L1                                   ·  jmp <_init+0x38>
          ud2                                         nop WORD PTR [rax+rax*1+0x0]
L1:                                         L1:
       ·  call 40214f <copy_bytes+0x4f>               ret
       ·  cmp eax,0x0                                 cs nop WORD PTR [rax+rax*1+0x0]
       ·  jne L2                                      nop DWORD PTR [rax+rax*1+0x0]
          ud2                                      ·  in .plt
L2:                                             0.08  in __memcpy_avx512_unaligned_erms
       ·  mov rax,0x0
L3:
    1.00  cmp rax,r8
    1.00  jae L4
    1.00  mov rcx,rax
    1.00  add rcx,0x1
    1.00  movzx r9d,BYTE PTR [rdx+rax*1]
    1.00  mov BYTE PTR [rdi+rax*1],r9b
    1.00  mov rax,rcx
    1.00  jmp L3
L4:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
       ·  mov rax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
       ·  sub rsp,0x20
       ·  mov rax,0x1
       ·  mov r10,rsi
       ·  imul r10,rax
       ·  mov rax,0x1
       ·  mov r11,rcx
       ·  imul r11,rax
       ·  mov rax,0x0
       ·  cmp r10,0x0
       ·  sete al
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x0
       ·  cmp r11,0x0
       ·  sete r15b
       ·  or eax,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13,0x0
       ·  cmp r10,r15
       ·  setbe r13b
       ·  mov r10,0x0
       ·  cmp r11,r14
       ·  setbe r10b
       ·  and r13d,r10d
       ·  or eax,r13d
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  cmp al,0x0
       ·  je L5
       ·  mov rax,0x1
L5:
       ·  add rsp,0x20
       ·  ret
          xchg ax,ax
```

`code` in bench/programs.toml is `dc375d57b6bb8668` for this machine code.
