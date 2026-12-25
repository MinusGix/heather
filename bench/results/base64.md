# base64: bytes cut into pieces, and four stores in a round

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Nearly as fast as gcc. The letters are a table in the source, and the code finds it once, before the loop. Six places are computed with an addition each, which could be part of the load or the store. `base64_lent`, which borrows the letters, compiles as well.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.02 (1.87–2.07) | 1.98 (1.95–2.01) | 1.94 (1.75–1.98) | 1.29 (1.27–1.34) |
| 131,072 | 2.06 (1.90–2.06) | 1.99 (1.89–2.01) | 1.95 (1.92–1.95) | 1.29 (1.23–1.33) |
| 4,194,304 | 2.28 (2.24–2.55) | 2.22 (2.15–2.65) | 2.28 (2.13–2.59) | 1.46 (1.37–1.85) |
| instructions | 13.16 | 12.35 | 12.35 | 9.04 |
| bytes of code | 510 | 161 | 161 | 178 |

## Heather, `base64` is measured

```heather
// Base64: three bytes become four letters. This is the part before the padding.
import std::word;
import std::data::bitvec::core;
import std::data::list::buffer;

fn alphabet → List<u8> { b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" }

fn letter(k: u8, low: k < 64) → u8 { alphabet[k] }

fn base64(to, xs: List<u8>, n: u64, fits: n.toNat() * 3 <= xs.len(), room: n.toNat() * 4 <= to.len()) → List<u8> {
    let mut out: Buffer(u8, n.toNat() * 4) := Buffer::mk(to, room);
    for i in n {
        let a := xs[i * 3];
        let b := xs[i * 3 + 1];
        let c := xs[i * 3 + 2];
        out[i * 4] := letter(a >> 2, by omega);
        out[i * 4 + 1] := letter(((a & 3) << 4 | b >> 4) & 63, by omega);
        out[i * 4 + 2] := letter(((b & 15) << 2 | c >> 6) & 63, by omega);
        out[i * 4 + 3] := letter(c & 63, by omega);
    }
    out.items
}

// The same with an alphabet that the caller has.
fn base64_lent(
    to, xs, letters: List<u8>,
    full: 64 <= letters.len(),
    small: xs.len() + 2 < pow(2, 64),
    less: to.len() + 3 < pow(2, 64),
) → List<u8> {
    let mut out := Buffer::mk(to, le_refl(to.len()));
    let mut i: u64 := 0;
    let mut o: u64 := 0;
    while i.toNat() + 2 < xs.len() && o.toNat() + 3 < to.len() {
        let a := xs[i];
        let b := xs[i + 1];
        let c := xs[i + 2];
        out[o] := letters[a >> 2];
        out[o + 1] := letters[((a & 3) << 4 | b >> 4) & 63];
        out[o + 2] := letters[((b & 15) << 2 | c >> 6) & 63];
        out[o + 3] := letters[c & 63];
        i := i + 3;
        o := o + 4;
    }
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

static const char letters[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/* 3 * n bytes become 4 * n letters. */
void base64(uint8_t *restrict to, const uint8_t *restrict xs, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t a = xs[3 * i], b = xs[3 * i + 1], c = xs[3 * i + 2];
        to[4 * i] = (uint8_t)letters[a >> 2];
        to[4 * i + 1] = (uint8_t)letters[(a & 3) << 4 | b >> 4];
        to[4 * i + 2] = (uint8_t)letters[(b & 15) << 2 | c >> 6];
        to[4 * i + 3] = (uint8_t)letters[c & 63];
    }
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                           gcc -O2
          rex.B                                          ·  test rdx,rdx
          rex.X                                          ·  je L2
          rex.XB                                         ·  lea rcx,[rdx+rdx*2]
          rex.R                                          ·  add rcx,rsi
          rex.RB                                  L1:
          rex.RX                                      0.33  movzx eax,BYTE PTR [rsi]
          rex.RXB                                     0.33  movzx r8d,BYTE PTR [rsi+0x1]
          rex.W                                       0.33  add rsi,0x3
          rex.WB                                      0.33  add rdi,0x4
          rex.WX                                      0.33  movzx r10d,BYTE PTR [rsi-0x1]
          rex.WXB                                     0.33  mov r9d,eax
          rex.WR                                      0.33  mov edx,eax
          rex.WRB                                     0.33  mov eax,r8d
          rex.WRX                                     0.33  shl edx,0x4
          rex.WRXB push r8                            0.33  shr al,0x4
          push rcx                                    0.33  lea r8d,[r8*4+0x0]
          push rdx                                    0.33  movzx eax,al
          push rbx                                    0.33  and edx,0x30
          push rsp                                    0.33  and r8d,0x3c
          push rbp                                    0.33  shr r9b,0x2
          push rsi                                    0.33  or edx,eax
          push rdi                                    0.33  mov eax,r10d
          pop rax                                     0.33  and r10d,0x3f
          pop rcx                                     0.33  and r9d,0x3f
          pop rdx                                     0.33  shr al,0x6
          (bad)                                       0.33  movsxd rdx,edx
          (bad)                                       0.33  movzx eax,al
          addr32 push 0x6c6b6a69                      0.33  movzx edx,BYTE PTR [rdx+0x496020]
          ins DWORD PTR es:[rdi],dx                   0.33  or r8d,eax
          outs dx,BYTE PTR ds:[rsi]                   0.33  movzx eax,BYTE PTR [r10+0x496020]
          outs dx,DWORD PTR ds:[rsi]                  0.33  movsxd r8,r8d
          jo <base64.before+0x9c>                     0.33  movzx r8d,BYTE PTR [r8+0x496020]
          jb <base64.before+0xa0>                     0.33  shl eax,0x8
          je <base64.before+0xa4>                     0.33  or eax,r8d
          jbe <base64.before+0xa8>                    0.33  shl eax,0x8
          js <base64.before+0xac>                     0.33  or eax,edx
          jp <base64.before+0x65>                     0.33  movzx edx,BYTE PTR [r9+0x496020]
          xor DWORD PTR [rdx],esi                     0.33  shl eax,0x8
          xor esi,DWORD PTR [rsi*1+0x39383736]        0.33  or eax,edx
          sub ebp,DWORD PTR [rdi]                     0.33  mov DWORD PTR [rdi-0x4],eax
L1:                                                   0.33  cmp rsi,rcx
       ·  sub rsp,0x18                                0.33  jne L1
       ·  lea rax,[rip+0xffffffffffffffb5]        L2:
       ·  mov ecx,0x0                                    ·  ret
       ·  mov r9d,0x0                                       cs nop WORD PTR [rax+rax*1+0x0]
       ·  mov QWORD PTR [rsp],r13                           nop DWORD PTR [rax+rax*1+0x0]
       ·  mov QWORD PTR [rsp+0x8],r14
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  cmp rcx,r8
       ·  jae L3
L2:
    0.33  movzx r10d,BYTE PTR [rdx+r9*1]
    0.33  lea r11,[r9+0x1]
    0.33  movzx r11d,BYTE PTR [rdx+r11*1]
    0.33  lea r13,[r9+0x2]
    0.33  movzx r13d,BYTE PTR [rdx+r13*1]
    0.33  mov r14,r10
    0.33  shr r14b,0x2
    0.33  movzx r14d,r14b
    0.33  movzx r14d,BYTE PTR [rax+r14*1]
    0.33  mov r15,rcx
    0.33  shl r15,0x2
    0.33  mov BYTE PTR [rdi+r15*1],r14b
    0.33  and r10d,0x3
    0.33  shl r10b,0x4
    0.33  mov r14,r11
    0.33  shr r14b,0x4
    0.33  or r10d,r14d
    0.33  movzx r10d,r10b
    0.33  movzx r10d,BYTE PTR [rax+r10*1]
    0.33  lea r14,[r15+0x1]
    0.33  mov BYTE PTR [rdi+r14*1],r10b
    0.33  and r11d,0xf
    0.33  shl r11b,0x2
    0.33  mov r10,r13
    0.33  shr r10b,0x6
    0.33  or r11d,r10d
    0.33  movzx r11d,r11b
    0.33  movzx r10d,BYTE PTR [rax+r11*1]
    0.33  lea r11,[r15+0x2]
    0.33  mov BYTE PTR [rdi+r11*1],r10b
    0.33  and r13d,0x3f
    0.33  movzx r13d,r13b
    0.33  movzx r10d,BYTE PTR [rax+r13*1]
    0.33  add r15,0x3
    0.33  mov BYTE PTR [rdi+r15*1],r10b
    0.33  add rcx,0x1
    0.33  add r9,0x3
    0.33  cmp rcx,r8
    0.33  jb L2
L3:
       ·  mov r13,QWORD PTR [rsp]
       ·  mov r14,QWORD PTR [rsp+0x8]
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x18
       ·  ret
L4:
       ·  sub rsp,0x10
       ·  movabs rax,0x5555555555555555
       ·  lea r10,[r8+r8*2]
       ·  mov r11d,0x0
       ·  cmp r8,rax
       ·  setbe r11b
       ·  mov eax,0x0
       ·  cmp r10,rcx
       ·  setbe al
       ·  and r11d,eax
       ·  movabs rax,0x3fffffffffffffff
       ·  mov r10,r8
       ·  shl r10,0x2
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15d,0x0
       ·  cmp r8,rax
       ·  setbe r15b
       ·  mov eax,0x0
       ·  cmp r10,rsi
       ·  setbe al
       ·  and r15d,eax
       ·  and r11d,r15d
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov rax,r11
       ·  add rsp,0x10
       ·  ret
L5:
       ·  cmp rsi,0x0
       ·  je L7
       ·  cmp rcx,0x0
       ·  je L7
       ·  mov rax,rdx
       ·  sub rax,rdi
       ·  cmp rsi,rax
       ·  ja L6
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  jbe L7
          mov eax,0x0
          jmp L8
L6:
          mov eax,0x0
          jmp L8
L7:
       ·  mov eax,0x1
L8:
       ·  ret
a call starts here:
       ·  call L5
       ·  cmp eax,0x0
       ·  jne L9
          ud2
L9:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 13.16 for this machine code.
