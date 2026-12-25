# xor_into: two buffers, and a store in each round

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

64 bytes in a round, with the library's loop for writing. gcc has one byte in a round at `-O2`. With `-O3` and AVX2 it is faster by a half while everything is in the cache, and rustc is as fast as Heather. That the two buffers have nothing in common is tested at the start, where C and Rust trust the caller. **This was written for older machine code, with 0.49 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.05 (0.05–0.05) | 1.10 (1.07–1.11) | 0.04 (0.04–0.04) | 0.06 (0.06–0.06) |
| 524,288 | 0.09 (0.09–0.09) | 1.11 (1.09–1.13) | 0.07 (0.07–0.07) | 0.09 (0.09–0.09) |
| 16,777,216 | 0.25 (0.25–0.26) | 1.87 (1.34–2.49) | 0.24 (0.24–0.25) | 0.25 (0.24–0.26) |
| instructions | 0.46 | 5.02 | 0.24 | 0.39 |
| bytes of code | 326 | 33 | 447 | 147 |

## Heather

```heather
// `out[i] ^= key[i]` for `n` bytes, 64 of them in a round, in the vector registers. A stream cipher ends with this.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(out, key: List<u8>, n: u64, fits: n.toNat() <= out.len(), there: n.toNat() <= key.len()) → List<u8> {
    let mut to: Buffer(u8, n.toNat()) := Buffer::mk(out, fits);
    for i in n.toNat() {
        to[i] := to[i] ⊕ key[i];
    }
    to.items
}

// The type says what the loop does with one byte, and the value how it does that with 64.
fn body(
    key: List<u8>,
    m: ℕ,
    there: m <= key.len(),
    to: Buffer(u8, m),
) → Widened(64, m, λ i to h => Buffer::set(m, to, i, Buffer::get(m, to, i, h) ⊕ key[i], h), to) {
    Widened::change(λ i h now => now ⊕ key[i], block = λ i on now => Lanes::both(λ a b => a ⊕ b, now, Lanes::load(key, i, 64, by omega)), λ to => Gives::both(λ a b => a ⊕ b, Lanes::present_gives(64, to), Gives::load(64, m, key)), to)
}

fn xor_into(out, key: List<u8>, n: u64, fits: n.toNat() <= out.len(), there: n.toNat() <= key.len()) → List<u8> {
    body(key, n.toNat(), there, Buffer::mk(out, fits)).run(by omega, by omega).items
}

theorem xor_into_is_the_loop(
    out, key: List<u8>, n: u64, fits: n.toNat() <= out.len(), there: n.toNat() <= key.len(),
): xor_into(out, key, n, fits, there) = one_by_one(out, key, n, fits, there) {
    cong_fn(λ(to: Buffer(u8, n.toNat())) => to.items, flip(Loop::count_widened(by omega, by omega, body(key, n.toNat(), there, Buffer::mk(out, fits)))))
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void xor_into(uint8_t *restrict out, const uint8_t *restrict key, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] ^= key[i];
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  test rdx,rdx
       ·  cmp r8,0x40                                        ·  je L2
       ·  jb L4                                              ·  xor eax,eax
       ·  lea rax,[r8-0x40]                                  ·  nop WORD PTR [rax+rax*1+0x0]
       ·  mov ecx,0x0                                 L1:
       ·  cmp rcx,rax                                     1.00  movzx ecx,BYTE PTR [rsi+rax*1]
       ·  ja L3                                           1.00  xor BYTE PTR [rdi+rax*1],cl
L2:                                                       1.00  add rax,0x1
    0.02  movdqu xmm0,XMMWORD PTR [rdi+rcx*1]             1.00  cmp rdx,rax
    0.02  movdqu xmm1,XMMWORD PTR [rdi+rcx*1+0x10]        1.00  jne L1
    0.02  movdqu xmm2,XMMWORD PTR [rdi+rcx*1+0x20]    L2:
    0.02  movdqu xmm3,XMMWORD PTR [rdi+rcx*1+0x30]           ·  ret
    0.02  movdqu xmm4,XMMWORD PTR [rdx+rcx*1]                   cs nop WORD PTR [rax+rax*1+0x0]
    0.02  movdqu xmm5,XMMWORD PTR [rdx+rcx*1+0x10]              nop DWORD PTR [rax+rax*1+0x0]
    0.02  movdqu xmm6,XMMWORD PTR [rdx+rcx*1+0x20]
    0.02  movdqu xmm7,XMMWORD PTR [rdx+rcx*1+0x30]
    0.02  pxor xmm0,xmm4
    0.02  pxor xmm1,xmm5
    0.02  pxor xmm2,xmm6
    0.02  pxor xmm3,xmm7
    0.02  movdqu XMMWORD PTR [rdi+rcx*1],xmm0
    0.02  movdqu XMMWORD PTR [rdi+rcx*1+0x10],xmm1
    0.02  movdqu XMMWORD PTR [rdi+rcx*1+0x20],xmm2
    0.02  movdqu XMMWORD PTR [rdi+rcx*1+0x30],xmm3
    0.02  add rcx,0x40
    0.02  cmp rcx,rax
    0.02  jbe L2
L3:
       ·  mov rax,rcx
       ·  mov rcx,rdi
       ·  jmp L5
L4:
          mov eax,0x0
          mov rcx,rdi
L5:
       ·  cmp rax,r8
       ·  jae L7
L6:
          movzx edi,BYTE PTR [rcx+rax*1]
          movzx r9d,BYTE PTR [rdx+rax*1]
          xor edi,r9d
          mov BYTE PTR [rcx+rax*1],dil
          add rax,0x1
          cmp rax,r8
          jb L6
L7:
       ·  mov rax,rcx
       ·  mov rdx,rsi
       ·  ret
L8:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
L9:
       ·  cmp rsi,0x0
       ·  je L11
       ·  cmp rcx,0x0
       ·  je L11
       ·  mov rax,rdx
       ·  sub rax,rdi
       ·  cmp rsi,rax
       ·  ja L10
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  jbe L11
          mov eax,0x0
          jmp L12
L10:
          mov eax,0x0
          jmp L12
L11:
       ·  mov eax,0x1
L12:
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L13
          ud2
L13:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 0.46 for this machine code.
