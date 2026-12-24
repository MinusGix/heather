# sha256_block: eight values that change places, rotations, and too few registers

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

There are more values than registers, so seven moves in a round go to the stack and nine reads come back, and a rotation takes five instructions and not one. The round itself is one loop. The constants come from the caller, and could be a table now.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 256 | 18.66 (18.92) | 11.16 (11.23) | 11.58 (11.59) | 12.33 (12.33) |
| 8,192 | 19.74 (20.55) | 11.48 (11.51) | 11.78 (11.79) | 12.72 (12.99) |
| 262,144 | 20.59 (20.66) | 11.85 (12.01) | 11.92 (12.20) | 13.27 (13.48) |
| instructions | 114.27 | 61.50 | 50.19 | 62.38 |
| bytes of code | 1153 | 568 | 479 | 493 |

## Heather

```heather
// SHA-256: put one block into the state. `w` holds the 16 words of the block, and
// has room for the 64 that are made of them.
import std::word;
import std::data::bitvec::rotate;
import std::data::list::buffer;

fn choice(e, f, g: u32) → u32 { (e & f) ⊕ (e.complement() & g) }

fn majority(a, b, c: u32) → u32 { (a & b) ⊕ (a & c) ⊕ (b & c) }

fn big_0(x: u32) → u32 { x.rotr(2) ⊕ x.rotr(13) ⊕ x.rotr(22) }

fn big_1(x: u32) → u32 { x.rotr(6) ⊕ x.rotr(11) ⊕ x.rotr(25) }

fn small_0(x: u32) → u32 { x.rotr(7) ⊕ x.rotr(18) ⊕ (x >> 3) }

fn small_1(x: u32) → u32 { x.rotr(17) ⊕ x.rotr(19) ⊕ (x >> 10) }

fn schedule(words: List<u32>, room: 64 <= len(words)) → List<u32> {
    let mut w = Buffer::mk(words, room);
    for i in (48: u64) {
        w[i + 16] := small_1(w[i + 14]) + w[i + 9] + small_0(w[i + 1]) + w[i];
    }
    w.items
}

fn sha256_block(state, words, ks: List<u32>, p: 8 <= len(state), room: 64 <= len(words), q: 64 <= len(ks)) → List<u32> {
    let mut w = Buffer::mk(words, room);
    for i in (48: u64) {
        w[i + 16] := small_1(w[i + 14]) + w[i + 9] + small_0(w[i + 1]) + w[i];
    }
    let mut s = Buffer::mk(state, p);
    let mut a = s[0];
    let mut b = s[1];
    let mut c = s[2];
    let mut d = s[3];
    let mut e = s[4];
    let mut f = s[5];
    let mut g = s[6];
    let mut h = s[7];
    for i in (64: u64) {
        let t = h + big_1(e) + choice(e, f, g) + ks[i] + w[i];
        let u = big_0(a) + majority(a, b, c);
        h := g;
        g := f;
        f := e;
        e := d + t;
        d := c;
        c := b;
        b := a;
        a := t + u;
    }
    s[0] := s[0] + a;
    s[1] := s[1] + b;
    s[2] := s[2] + c;
    s[3] := s[3] + d;
    s[4] := s[4] + e;
    s[5] := s[5] + f;
    s[6] := s[6] + g;
    s[7] := s[7] + h;
    s.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

static const uint32_t ks[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

static uint32_t rotr(uint32_t x, int k) { return x >> k | x << (32 - k); }

void sha256_block(uint32_t state[8], const uint32_t block[16]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = block[i];
    for (int i = 16; i < 64; i++) {
        uint32_t x = w[i - 15], y = w[i - 2];
        w[i] = (rotr(y, 17) ^ rotr(y, 19) ^ y >> 10) + w[i - 7] + (rotr(x, 7) ^ rotr(x, 18) ^ x >> 3) + w[i - 16];
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3], e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t t = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + ks[i] + w[i];
        uint32_t u = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t; d = c; c = b; b = a; a = t + u;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d; state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                              0.02  push r15
    0.02  sub rsp,0x78                           0.02  push r14
    0.02  mov eax,0x0                            0.02  push r13
    0.02  mov QWORD PTR [rsp],rbx                0.02  push r12
    0.02  mov QWORD PTR [rsp+0x8],rbp            0.02  push rbp
    0.02  mov QWORD PTR [rsp+0x10],r12           0.02  mov rbp,rdi
    0.02  mov QWORD PTR [rsp+0x18],r13           0.02  push rbx
    0.02  mov QWORD PTR [rsp+0x20],r14           0.02  sub rsp,0xb0
    0.02  mov QWORD PTR [rsp+0x28],r15           0.02  movdqu xmm5,XMMWORD PTR [rsi]
    0.02  cmp rax,0x30                           0.02  movdqu xmm6,XMMWORD PTR [rsi+0x10]
    0.02  jae L3                                 0.02  movdqu xmm7,XMMWORD PTR [rsi+0x20]
L2:                                              0.02  lea rax,[rsp-0x18]
    0.75  lea rcx,[rax+0xe]                      0.02  lea rdx,[rsp+0xa8]
    0.75  mov ecx,DWORD PTR [rdx+rcx*4]          0.02  movaps XMMWORD PTR [rsp-0x58],xmm5
    0.75  lea r9,[rax+0x9]                       0.02  movdqu xmm5,XMMWORD PTR [rsi+0x30]
    0.75  mov r9d,DWORD PTR [rdx+r9*4]           0.02  movaps XMMWORD PTR [rsp-0x48],xmm6
    0.75  lea r10,[rax+0x1]                      0.02  movaps XMMWORD PTR [rsp-0x28],xmm5
    0.75  mov r11d,DWORD PTR [rdx+r10*4]         0.02  movq xmm0,QWORD PTR [rsp-0x20]
    0.75  mov ebx,DWORD PTR [rdx+rax*4]          0.02  movaps XMMWORD PTR [rsp-0x38],xmm7
    0.75  add rax,0x10                           0.02  xchg ax,ax
    0.75  mov rbp,rcx                        L1:
    0.75  shr ebp,0x11                           0.38  movq xmm2,QWORD PTR [rax-0x3c]
    0.75  mov r12,rcx                            0.38  add rax,0x8
    0.75  shl r12d,0xf                           0.38  movdqa xmm1,xmm2
    0.75  or ebp,r12d                            0.38  movdqa xmm3,xmm2
    0.75  mov r12,rcx                            0.38  movdqa xmm4,xmm2
    0.75  shr r12d,0x13                          0.38  psrld xmm3,0x12
    0.75  mov r13,rcx                            0.38  pslld xmm1,0xe
    0.75  shl r13d,0xd                           0.38  por xmm1,xmm3
    0.75  or r12d,r13d                           0.38  psrld xmm4,0x7
    0.75  xor ebp,r12d                           0.38  movdqa xmm3,xmm2
    0.75  shr ecx,0xa                            0.38  pslld xmm3,0x19
    0.75  xor ebp,ecx                            0.38  psrld xmm2,0x3
    0.75  add ebp,r9d                            0.38  por xmm3,xmm4
    0.75  mov rcx,r11                            0.38  movdqa xmm4,xmm0
    0.75  shr ecx,0x7                            0.38  pxor xmm1,xmm3
    0.75  mov r9,r11                             0.38  psrld xmm4,0x11
    0.75  shl r9d,0x19                           0.38  movdqa xmm3,xmm0
    0.75  or ecx,r9d                             0.38  pxor xmm1,xmm2
    0.75  mov r9,r11                             0.38  psrld xmm3,0x13
    0.75  shr r9d,0x12                           0.38  movdqa xmm2,xmm0
    0.75  mov r12,r11                            0.38  pslld xmm2,0xd
    0.75  shl r12d,0xe                           0.38  por xmm2,xmm3
    0.75  or r9d,r12d                            0.38  movdqa xmm3,xmm0
    0.75  xor ecx,r9d                            0.38  pslld xmm3,0xf
    0.75  shr r11d,0x3                           0.38  psrld xmm0,0xa
    0.75  xor ecx,r11d                           0.38  por xmm3,xmm4
    0.75  add ebp,ecx                            0.38  pxor xmm2,xmm3
    0.75  add ebp,ebx                            0.38  pxor xmm2,xmm0
    0.75  mov DWORD PTR [rdx+rax*4],ebp          0.38  movq xmm0,QWORD PTR [rax-0x24]
    0.75  mov rax,r10                            0.38  paddd xmm1,xmm2
    0.75  cmp rax,0x30                           0.38  movq xmm2,QWORD PTR [rax-0x48]
    0.75  jb L2                                  0.38  paddd xmm0,xmm2
L3:                                              0.38  paddd xmm0,xmm1
    0.02  mov eax,DWORD PTR [rdi]                0.38  movq QWORD PTR [rax-0x8],xmm0
    0.02  mov ecx,DWORD PTR [rdi+0x4]            0.38  cmp rdx,rax
    0.02  mov r9d,DWORD PTR [rdi+0x8]            0.38  jne L1
    0.02  mov r10d,DWORD PTR [rdi+0xc]           0.02  mov r13d,DWORD PTR [rbp+0x0]
    0.02  mov r11d,DWORD PTR [rdi+0x10]          0.02  mov eax,DWORD PTR [rbp+0x1c]
    0.02  mov ebx,DWORD PTR [rdi+0x14]           0.02  xor edi,edi
    0.02  mov ebp,DWORD PTR [rdi+0x18]           0.02  mov r12d,DWORD PTR [rbp+0x4]
    0.02  mov r12d,DWORD PTR [rdi+0x1c]          0.02  mov r15d,DWORD PTR [rbp+0x8]
    0.02  mov r13d,0x0                           0.02  mov ebx,DWORD PTR [rbp+0xc]
    0.02  mov QWORD PTR [rsp+0x30],r9            0.02  mov ecx,DWORD PTR [rbp+0x10]
    0.02  mov QWORD PTR [rsp+0x38],r10           0.02  mov DWORD PTR [rsp-0x60],eax
    0.02  mov QWORD PTR [rsp+0x40],r11           0.02  mov edx,eax
    0.02  mov QWORD PTR [rsp+0x48],rbx           0.02  mov r11d,DWORD PTR [rbp+0x14]
    0.02  mov r14,rax                            0.02  mov r10d,DWORD PTR [rbp+0x18]
    0.02  mov r15,rcx                            0.02  mov DWORD PTR [rsp-0x5c],r13d
    0.02  cmp r13,0x40                           0.02  mov r8d,r15d
    0.02  jae L5                                 0.02  mov DWORD PTR [rsp-0x70],ebx
L4:                                              0.02  mov r9d,r12d
    1.00  mov QWORD PTR [rsp+0x50],rsi           0.02  mov esi,r13d
    1.00  mov esi,DWORD PTR [r8+r13*4]           0.02  mov DWORD PTR [rsp-0x6c],ecx
    1.00  mov QWORD PTR [rsp+0x58],r10           0.02  mov DWORD PTR [rsp-0x68],r11d
    1.00  mov r10d,DWORD PTR [rdx+r13*4]         0.02  mov DWORD PTR [rsp-0x64],r10d
    1.00  add r13,0x1                            0.02  jmp L3
    1.00  mov QWORD PTR [rsp+0x60],r9                  cs nop WORD PTR [rax+rax*1+0x0]
    1.00  mov r9,r11                         L2:
    1.00  shr r9d,0x6                            0.98  mov r10d,r11d
    1.00  mov QWORD PTR [rsp+0x68],rcx           0.98  mov r8d,r9d
    1.00  mov rcx,r11                            0.98  mov r11d,ecx
    1.00  shl ecx,0x1a                           0.98  mov r9d,esi
    1.00  or r9d,ecx                             0.98  mov ecx,r14d
    1.00  mov rcx,r11                            0.98  mov esi,eax
    1.00  shr ecx,0xb                        L3:
    1.00  mov QWORD PTR [rsp+0x70],rdi           1.00  mov eax,ecx
    1.00  mov rdi,r11                            1.00  mov r13d,ecx
    1.00  shl edi,0x15                           1.00  mov r14d,ecx
    1.00  or ecx,edi                             1.00  ror r13d,0xb
    1.00  xor r9d,ecx                            1.00  ror eax,0x6
    1.00  mov rcx,r11                            1.00  and r14d,r11d
    1.00  shr ecx,0x19                           1.00  xor eax,r13d
    1.00  mov rdi,r11                            1.00  mov r13d,ecx
    1.00  shl edi,0x7                            1.00  rol r13d,0x7
    1.00  or ecx,edi                             1.00  xor eax,r13d
    1.00  xor r9d,ecx                            1.00  mov r13d,DWORD PTR [rsp+rdi*1-0x58]
    1.00  add r12d,r9d                           1.00  add r13d,DWORD PTR [rdi+0x495100]
    1.00  mov rcx,r11                            1.00  add rdi,0x4
    1.00  and ecx,ebx                            1.00  add eax,r13d
    1.00  mov rdi,r11                            1.00  mov r13d,ecx
    1.00  not edi                                1.00  not r13d
    1.00  and edi,ebp                            1.00  and r13d,r10d
    1.00  xor ecx,edi                            1.00  xor r13d,r14d
    1.00  add r12d,ecx                           1.00  mov r14d,r9d
    1.00  add r12d,esi                           1.00  add eax,r13d
    1.00  add r12d,r10d                          1.00  mov r13d,esi
    1.00  mov rcx,r14                            1.00  and r14d,r8d
    1.00  shr ecx,0x2                            1.00  add eax,edx
    1.00  mov rsi,r14                            1.00  mov edx,esi
    1.00  shl esi,0x1e                           1.00  ror r13d,0x2
    1.00  or ecx,esi                             1.00  ror edx,0xd
    1.00  mov rsi,r14                            1.00  xor edx,r13d
    1.00  shr esi,0xd                            1.00  mov r13d,esi
    1.00  mov rdi,r14                            1.00  rol r13d,0xa
    1.00  shl edi,0x13                           1.00  xor edx,r13d
    1.00  or esi,edi                             1.00  mov r13d,r9d
    1.00  xor ecx,esi                            1.00  xor r13d,r8d
    1.00  mov rsi,r14                            1.00  and r13d,esi
    1.00  shr esi,0x16                           1.00  xor r13d,r14d
    1.00  mov rdi,r14                            1.00  lea r14d,[rax+rbx*1]
    1.00  shl edi,0xa                            1.00  mov ebx,r8d
    1.00  or esi,edi                             1.00  add edx,r13d
    1.00  xor ecx,esi                            1.00  add eax,edx
    1.00  mov rsi,r14                            1.00  mov edx,r10d
    1.00  and esi,r15d                           1.00  cmp rdi,0x100
    1.00  mov rdi,r14                            1.00  jne L2
    1.00  and edi,DWORD PTR [rsp+0x30]           0.02  mov r13d,DWORD PTR [rsp-0x5c]
    1.00  xor esi,edi                            0.02  add r12d,esi
    1.00  mov rdi,r15                            0.02  add r15d,r9d
    1.00  and edi,DWORD PTR [rsp+0x30]           0.02  mov DWORD PTR [rbp+0x4],r12d
    1.00  xor esi,edi                            0.02  add r13d,eax
    1.00  add ecx,esi                            0.02  mov eax,DWORD PTR [rsp-0x70]
    1.00  mov rsi,r12                            0.02  mov DWORD PTR [rbp+0x8],r15d
    1.00  add esi,ecx                            0.02  mov DWORD PTR [rbp+0x0],r13d
    1.00  mov rcx,QWORD PTR [rsp+0x38]           0.02  add eax,r8d
    1.00  add ecx,r12d                           0.02  mov DWORD PTR [rbp+0xc],eax
    1.00  mov rdi,QWORD PTR [rsp+0x30]           0.02  mov eax,DWORD PTR [rsp-0x6c]
    1.00  mov QWORD PTR [rsp+0x38],rdi           0.02  add eax,r14d
    1.00  mov QWORD PTR [rsp+0x30],r15           0.02  mov DWORD PTR [rbp+0x10],eax
    1.00  mov rdi,QWORD PTR [rsp+0x70]           0.02  mov eax,DWORD PTR [rsp-0x68]
    1.00  mov r12,rbp                            0.02  add eax,ecx
    1.00  mov r15,r14                            0.02  mov DWORD PTR [rbp+0x14],eax
    1.00  mov r14,rsi                            0.02  mov eax,DWORD PTR [rsp-0x64]
    1.00  mov r9,QWORD PTR [rsp+0x60]            0.02  add eax,r11d
    1.00  mov rbp,rbx                            0.02  mov DWORD PTR [rbp+0x18],eax
    1.00  mov rbx,r11                            0.02  mov eax,DWORD PTR [rsp-0x60]
    1.00  mov r11,rcx                            0.02  add eax,r10d
    1.00  mov rcx,QWORD PTR [rsp+0x68]           0.02  mov DWORD PTR [rbp+0x1c],eax
    1.00  mov r10,QWORD PTR [rsp+0x58]           0.02  add rsp,0xb0
    1.00  mov rsi,QWORD PTR [rsp+0x50]           0.02  pop rbx
    1.00  cmp r13,0x40                           0.02  pop rbp
    1.00  jb L4                                  0.02  pop r12
L5:                                              0.02  pop r13
    0.02  add eax,r14d                           0.02  pop r14
    0.02  mov DWORD PTR [rdi],eax                0.02  pop r15
    0.02  add ecx,r15d                           0.02  ret
    0.02  mov DWORD PTR [rdi+0x4],ecx                  nop DWORD PTR [rax+rax*1+0x0]
    0.02  add r9d,DWORD PTR [rsp+0x30]
    0.02  mov DWORD PTR [rdi+0x8],r9d
    0.02  add r10d,DWORD PTR [rsp+0x38]
    0.02  mov DWORD PTR [rdi+0xc],r10d
    0.02  mov rax,QWORD PTR [rsp+0x40]
    0.02  add eax,r11d
    0.02  mov DWORD PTR [rdi+0x10],eax
    0.02  mov rax,QWORD PTR [rsp+0x48]
    0.02  add eax,ebx
    0.02  mov DWORD PTR [rdi+0x14],eax
    0.02  mov eax,DWORD PTR [rdi+0x18]
    0.02  add eax,ebp
    0.02  mov DWORD PTR [rdi+0x18],eax
    0.02  mov eax,DWORD PTR [rdi+0x1c]
    0.02  add eax,r12d
    0.02  mov DWORD PTR [rdi+0x1c],eax
    0.02  mov rbx,QWORD PTR [rsp]
    0.02  mov rbp,QWORD PTR [rsp+0x8]
    0.02  mov r12,QWORD PTR [rsp+0x10]
    0.02  mov r13,QWORD PTR [rsp+0x18]
    0.02  mov r14,QWORD PTR [rsp+0x20]
    0.02  mov r15,QWORD PTR [rsp+0x28]
    0.02  mov rax,rdi
    0.02  mov rdx,rsi
    0.02  add rsp,0x78
    0.02  ret
L6:
    0.02  mov eax,0x3f
    0.02  mov r10d,0x0
    0.02  cmp rax,rcx
    0.02  setb r10b
    0.02  mov eax,0x3f
    0.02  mov r11d,0x0
    0.02  cmp rax,r9
    0.02  setb r11b
    0.02  and r10d,r11d
    0.02  mov eax,0x7
    0.02  mov r11d,0x0
    0.02  cmp rax,rsi
    0.02  setb r11b
    0.02  and r11d,r10d
    0.02  mov rax,r11
    0.02  ret
L7:
    0.02  sub rsp,0x28
    0.02  mov rax,rsi
    0.02  shl rax,0x2
    0.02  mov r10,rcx
    0.02  shl r10,0x2
    0.02  mov r11d,0x0
    0.02  cmp rax,0x0
    0.02  sete r11b
    0.02  mov QWORD PTR [rsp+0x8],r15
    0.02  mov r15d,0x0
    0.02  cmp r10,0x0
    0.02  sete r15b
    0.02  or r11d,r15d
    0.02  mov r15,rdx
    0.02  sub r15,rdi
    0.02  mov QWORD PTR [rsp+0x10],r14
    0.02  mov r14,rdi
    0.02  sub r14,rdx
    0.02  mov QWORD PTR [rsp+0x18],r13
    0.02  mov r13d,0x0
    0.02  cmp rax,r15
    0.02  setbe r13b
    0.02  mov r15d,0x0
    0.02  cmp r10,r14
    0.02  setbe r15b
    0.02  and r13d,r15d
    0.02  or r11d,r13d
    0.02  cmp r11b,0x0
    0.02  je L10
    0.02  mov r11,r9
    0.02  shl r11,0x2
    0.02  mov r13d,0x0
    0.02  cmp rax,0x0
    0.02  sete r13b
    0.02  mov r14d,0x0
    0.02  cmp r11,0x0
    0.02  sete r14b
    0.02  or r13d,r14d
    0.02  mov r14,r8
    0.02  sub r14,rdi
    0.02  mov r15,rdi
    0.02  sub r15,r8
    0.02  mov QWORD PTR [rsp+0x20],r12
    0.02  mov r12d,0x0
    0.02  cmp rax,r14
    0.02  setbe r12b
    0.02  mov eax,0x0
    0.02  cmp r11,r15
    0.02  setbe al
    0.02  and r12d,eax
    0.02  or r13d,r12d
    0.02  cmp r13b,0x0
    0.02  je L9
    0.02  mov eax,0x0
    0.02  cmp r10,0x0
    0.02  sete al
    0.02  mov r12d,0x0
    0.02  cmp r11,0x0
    0.02  sete r12b
    0.02  or eax,r12d
    0.02  mov r12,r8
    0.02  sub r12,rdx
    0.02  mov r13,rdx
    0.02  sub r13,r8
    0.02  mov r14d,0x0
    0.02  cmp r10,r12
    0.02  setbe r14b
    0.02  mov r10d,0x0
    0.02  cmp r11,r13
    0.02  setbe r10b
    0.02  and r14d,r10d
    0.02  or eax,r14d
    0.02  cmp al,0x0
    0.02  je L8
    0.02  mov eax,0x1
    0.02  mov r12,QWORD PTR [rsp+0x20]
    0.02  mov r13,QWORD PTR [rsp+0x18]
    0.02  mov r14,QWORD PTR [rsp+0x10]
    0.02  mov r15,QWORD PTR [rsp+0x8]
    0.02  jmp L11
L8:
          mov eax,0x0
          cmp r11,0x0
          sete al
          mov r12,QWORD PTR [rsp+0x20]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L11
L9:
          mov eax,0x0
          cmp r11,0x0
          sete al
          mov r12,QWORD PTR [rsp+0x20]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L11
L10:
          mov eax,0x0
          cmp r10,0x0
          sete al
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
L11:
    0.02  add rsp,0x28
    0.02  ret
a call starts here:
    0.02  call L7
    0.02  cmp eax,0x0
    0.02  jne L12
          ud2
L12:
    0.02  call L6
    0.02  cmp eax,0x0
    0.02  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 114.27 for this machine code.
