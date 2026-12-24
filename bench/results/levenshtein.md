# levenshtein: choosing the least of three, and a row that is read and written

2026-12-24 04:34 UTC, commit 6d037cb67  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2, although two registers go to the stack and back in each round. gcc chooses the least of three without a jump, and then probably waits for the entry before. We jump, and the processor can guess.

Cycles for one entry: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 128 | 5.60 (8.16) | 5.99 (6.44) | 6.12 (6.57) | 3.11 (3.15) |
| 1,024 | 9.99 (13.17) | 6.80 (7.12) | 6.89 (7.15) | 3.34 (3.38) |
| instructions | 25.03 | 15.49 | 15.39 | 15.94 |
| bytes of code | 756 | 175 | 431 | 438 |

## Heather

```heather
// The edit distance of two strings, with one row of the table. `row` has room
// for one more word than `ys` has bytes.
import std::word;
import std::data::list::buffer;

fn smaller(a, b: u32) → u32 { if a < b { a } else { b } }

fn levenshtein(row: List<u32>, xs, ys: List<u8>, room: len(ys) < len(row), small: len(row) < pow(2, 64)) → u32 {
    let mut r: Buffer(u32, Succ(len(ys))) = Buffer::mk(row, room);
    let mut k: u64 = 0;
    while k.toNat() < len(ys) {
        r[k] := k.resize(32);
        k := k + 1;
    }
    if k.toNat() < Succ(len(ys)) {
        r[k] := k.resize(32);
    }
    let mut i: u32 = 0;
    for x in xs {
        let mut corner = i;
        i := i + 1;
        let mut left = i;
        r[0] := i;
        let mut j: u64 = 0;
        while j.toNat() < len(ys) {
            let above = r[j + 1];
            left := smaller(smaller(above, left) + 1, corner + if x == ys[j] { 0 } else { 1 });
            r[j + 1] := left;
            corner := above;
            j := j + 1;
        }
    }
    if k.toNat() < Succ(len(ys)) { r[k] } else { 0 }
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

static uint32_t smaller(uint32_t a, uint32_t b) { return a < b ? a : b; }

/* `row` has room for m + 1 numbers. */
uint32_t levenshtein(uint32_t *restrict row, const uint8_t *xs, size_t n, const uint8_t *ys, size_t m) {
    for (size_t j = 0; j <= m; j++) row[j] = (uint32_t)j;
    for (size_t i = 0; i < n; i++) {
        uint32_t corner = (uint32_t)i, left = corner + 1;
        row[0] = left;
        for (size_t j = 0; j < m; j++) {
            uint32_t above = row[j + 1];
            left = smaller(smaller(above, left) + 1, corner + (xs[i] != ys[j]));
            row[j + 1] = left;
            corner = above;
        }
    }
    return row[m];
}
```

## Machine code

In front of each instruction is how often it runs for one entry. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
       ·  call 4022aa <levenshtein+0x16a>           ·  push r12
       ·  cmp eax,0x0                               ·  mov r11,rsi
       ·  jne L1                                    ·  xor eax,eax
          ud2                                       ·  push rbp
L1:                                                 ·  mov rbp,rcx
       ·  call 40229c <levenshtein+0x15c>           ·  push rbx
       ·  cmp eax,0x0                               ·  mov rbx,rdx
       ·  jne L2                                    ·  nop
          ud2                                L1:
L2:                                              0.03  mov rdx,rax
       ·  sub rsp,0x28                           0.03  mov DWORD PTR [rdi+rax*4],eax
       ·  mov rax,0x0                            0.03  add rax,0x1
L3:                                              0.03  cmp r8,rdx
    0.03  cmp rax,r9                             0.03  jne L1
    0.03  jae L4                                    ·  test rbx,rbx
    0.03  mov DWORD PTR [rdi+rax*4],eax             ·  je L7
    0.03  add rax,0x1                               ·  mov DWORD PTR [rdi],0x1
    0.03  jmp L3                                    ·  test r8,r8
L4:                                                 ·  je L4
       ·  mov rsi,rdi                               ·  xor r12d,r12d
       ·  mov rdi,0x0                               ·  xor esi,esi
       ·  cmp rax,r9                                ·  mov eax,0x1
       ·  setbe dil                                 ·  nop DWORD PTR [rax]
       ·  cmp dil,0x0                        L2:
       ·  je L5                                  0.03  movzx r10d,BYTE PTR [r11+r12*1]
       ·  mov DWORD PTR [rsi+rax*4],eax          0.03  xor edx,edx
L5:                                              0.03  nop WORD PTR [rax+rax*1+0x0]
       ·  mov rdi,0x0                        L3:
       ·  mov r10,0x0                            1.00  add rdx,0x1
L6:                                              1.00  mov r9d,esi
    0.03  cmp rdi,rcx                            1.00  xor ecx,ecx
    0.03  jae L13                                1.00  mov esi,DWORD PTR [rdi+rdx*4]
    0.03  mov r11,rdi                            1.00  cmp BYTE PTR [rbp+rdx*1-0x1],r10b
    0.03  add r11,0x1                            1.00  setne cl
    0.03  movzx edi,BYTE PTR [rdx+rdi*1]         1.00  add ecx,r9d
    0.03  mov QWORD PTR [rsp+0x8],r15            1.00  cmp esi,eax
    0.03  mov r15,r10                            1.00  cmovbe eax,esi
    0.03  add r15d,0x1                           1.00  add eax,0x1
    0.03  mov DWORD PTR [rsi],r15d               1.00  cmp ecx,eax
    0.03  mov QWORD PTR [rsp],r14                1.00  cmovbe eax,ecx
    0.03  mov r14,0x0                            1.00  mov DWORD PTR [rdi+rdx*4],eax
    0.03  mov QWORD PTR [rsp+0x10],r15           1.00  cmp rdx,r8
L7:                                              1.00  jne L3
    1.03  cmp r14,r9                             0.03  add r12,0x1
    1.03  jae L12                                0.03  cmp rbx,r12
    1.00  mov QWORD PTR [rsp+0x18],r13           0.03  je L7
    1.00  mov r13,r14                            0.03  lea eax,[r12+0x1]
    1.00  add r13,0x1                            0.03  mov esi,r12d
    1.00  mov QWORD PTR [rsp+0x20],r12           0.03  mov DWORD PTR [rdi],eax
    1.00  mov r12d,DWORD PTR [rsi+r13*4]         0.03  jmp L2
    1.00  cmp r12d,r15d                      L4:
    1.00  jae L8                                       xor eax,eax
    0.48  mov r15,r12                                  jmp L6
L8:                                                    nop DWORD PTR [rax]
    1.00  add r15d,0x1                       L5:
    1.00  movzx r14d,BYTE PTR [r8+r14*1]               lea edx,[rax+0x1]
    1.00  cmp dil,r14b                                 mov DWORD PTR [rdi],edx
    1.00  jne L9                             L6:
    0.30  mov r14,0x0                                  add rax,0x1
    0.30  jmp L10                                      cmp rbx,rax
L9:                                                    jne L5
    0.70  mov r14,0x1                        L7:
L10:                                                ·  pop rbx
    1.00  add r10d,r14d                             ·  mov eax,DWORD PTR [rdi+r8*4]
    1.00  cmp r15d,r10d                             ·  pop rbp
    1.00  jb L11                                    ·  pop r12
    0.34  mov r15,r10                               ·  ret
L11:                                                   nop
    1.00  mov DWORD PTR [rsi+r13*4],r15d
    1.00  mov r14,r13
    1.00  mov r10,r12
    1.00  mov r12,QWORD PTR [rsp+0x20]
    1.00  mov r13,QWORD PTR [rsp+0x18]
    1.00  jmp L7
L12:
    0.03  mov r15,QWORD PTR [rsp+0x10]
    0.03  mov r14,QWORD PTR [rsp]
    0.03  mov rdi,r11
    0.03  mov r10,r15
    0.03  mov r15,QWORD PTR [rsp+0x8]
    0.03  jmp L6
L13:
       ·  mov rcx,rsi
       ·  mov rdx,0x0
       ·  cmp rax,r9
       ·  setbe dl
       ·  cmp dl,0x0
       ·  je L14
       ·  mov eax,DWORD PTR [rcx+rax*4]
       ·  jmp L15
L14:
          mov rax,0x0
L15:
       ·  add rsp,0x28
       ·  ret
       ·  mov rax,0x0
       ·  cmp r9,rsi
       ·  setb al
       ·  ret
       ·  sub rsp,0x20
       ·  mov rax,0x4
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
       ·  mov QWORD PTR [rsp],r8
       ·  mov r10,rsi
       ·  mov r11,rdi
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp+0x8],r9
       ·  cmp al,0x0
       ·  je L16
       ·  mov rax,rdi
       ·  mov rdi,r11
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp],r15
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  jmp L17
L16:
          mov rsi,r10
          mov r8,QWORD PTR [rsp]
          mov r9,QWORD PTR [rsp+0x8]
          jmp L19
L17:
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x4
       ·  imul rsi,r15
       ·  mov r15,0x1
       ·  imul r9,r15
       ·  mov r15,0x0
       ·  cmp rsi,0x0
       ·  sete r15b
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,0x0
       ·  cmp r9,0x0
       ·  sete r14b
       ·  or r15d,r14d
       ·  mov r14,r8
       ·  sub r14,rdi
       ·  sub rdi,r8
       ·  mov r8,0x0
       ·  cmp rsi,r14
       ·  setbe r8b
       ·  mov rsi,0x0
       ·  cmp r9,rdi
       ·  setbe sil
       ·  and r8d,esi
       ·  or r15d,r8d
       ·  mov rsi,r15
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  cmp sil,0x0
       ·  jne L18
          mov rdi,rax
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov rax,rsi
          mov rsi,r10
          jmp L19
L18:
       ·  mov rsi,0x1
       ·  mov rdi,rax
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov rax,rsi
       ·  mov rsi,r10
L19:
       ·  add rsp,0x20
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`code` in bench/programs.toml is `e166b64166d15312` for this machine code.
