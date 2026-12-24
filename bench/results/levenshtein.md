# levenshtein: choosing the least of three, and a row that is read and written

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2, with one loop and no saves in it. Both find the least of three without a jump. gcc does it with `cmovbe`, which takes a cycle longer than our `cmovb`, and each entry waits for the one before.

Cycles for one entry: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 128 | 4.64 (4.24–4.65) | 6.53 (6.26–6.60) | 6.52 (6.31–6.59) | 3.13 (3.06–3.50) |
| 1,024 | 5.01 (5.00–5.48) | 6.98 (6.73–7.05) | 7.01 (7.00–7.05) | 3.43 (3.38–3.92) |
| instructions | 18.58 | 15.49 | 15.39 | 15.94 |
| bytes of code | 649 | 175 | 431 | 438 |

## Heather

```heather
// The edit distance of two strings, with one row of the table. `row` has room
// for one more word than `ys` has bytes.
import std::word;
import std::data::list::buffer;
import std::text::edit_row;

fn smaller(a, b: u32) → u32 { if a < b { a } else { b } }

fn levenshtein(row: List<u32>, xs, ys: List<u8>, room: len(ys) < len(row), small: Fits<u64>(len(row))) → u32 {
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

// It is the library's `EditRow::distance`. `EditRow::distance_is` proves that this is the least number of edits.
theorem levenshtein_is(row: List<u32>, xs, ys: List<u8>, room: len(ys) < len(row), small: Fits<u64>(len(row))): levenshtein(row, xs, ys, room, small) = EditRow::distance(row, xs, ys, room, small) { Refl() }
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
L1:                                                 ·  push r12
       ·  sub rsp,0x38                              ·  mov r11,rsi
       ·  mov eax,0x0                               ·  xor eax,eax
       ·  mov QWORD PTR [rsp],r8                    ·  push rbp
       ·  mov QWORD PTR [rsp+0x8],rbp               ·  mov rbp,rcx
       ·  mov QWORD PTR [rsp+0x10],r12              ·  push rbx
       ·  mov QWORD PTR [rsp+0x18],r13              ·  mov rbx,rdx
       ·  mov QWORD PTR [rsp+0x20],r14              ·  nop
       ·  mov QWORD PTR [rsp+0x28],r15       L1:
       ·  cmp rax,r9                             0.03  mov rdx,rax
       ·  jae L3                                 0.03  mov DWORD PTR [rdi+rax*4],eax
L2:                                              0.03  add rax,0x1
    0.03  mov DWORD PTR [rdi+rax*4],eax          0.03  cmp r8,rdx
    0.03  add rax,0x1                            0.03  jne L1
    0.03  cmp rax,r9                                ·  test rbx,rbx
    0.03  jb L2                                     ·  je L7
L3:                                                 ·  mov DWORD PTR [rdi],0x1
       ·  cmp rax,r9                                ·  test r8,r8
       ·  ja L4                                     ·  je L4
       ·  mov DWORD PTR [rdi+rax*4],eax             ·  xor r12d,r12d
       ·  mov rsi,rdi                               ·  xor esi,esi
       ·  jmp L5                                    ·  mov eax,0x1
L4:                                                 ·  nop DWORD PTR [rax]
          mov rsi,rdi                        L2:
L5:                                              0.03  movzx r10d,BYTE PTR [r11+r12*1]
       ·  mov edi,0x0                            0.03  xor edx,edx
       ·  mov r8d,0x0                            0.03  nop WORD PTR [rax+rax*1+0x0]
       ·  mov QWORD PTR [rsp+0x30],rbx       L3:
       ·  mov r10,QWORD PTR [rsp]                1.00  add rdx,0x1
       ·  cmp rdi,rcx                            1.00  mov r9d,esi
       ·  jae L9                                 1.00  xor ecx,ecx
L6:                                              1.00  mov esi,DWORD PTR [rdi+rdx*4]
    0.03  movzx r11d,BYTE PTR [rdx+rdi*1]        1.00  cmp BYTE PTR [rbp+rdx*1-0x1],r10b
    0.03  mov rbx,r8                             1.00  setne cl
    0.03  add ebx,0x1                            1.00  add ecx,r9d
    0.03  mov DWORD PTR [rsi],ebx                1.00  cmp esi,eax
    0.03  mov ebp,0x0                            1.00  cmovbe eax,esi
    0.03  mov r12,rbx                            1.00  add eax,0x1
    0.03  cmp rbp,r9                             1.00  cmp ecx,eax
    0.03  jae L8                                 1.00  cmovbe eax,ecx
L7:                                              1.00  mov DWORD PTR [rdi+rdx*4],eax
    1.00  lea r13,[rbp+0x1]                      1.00  cmp rdx,r8
    1.00  mov r14d,DWORD PTR [rsi+r13*4]         1.00  jne L3
    1.00  movzx ebp,BYTE PTR [r10+rbp*1]         0.03  add r12,0x1
    1.00  cmp r14d,ebx                           0.03  cmp rbx,r12
    1.00  cmovb rbx,r14                          0.03  je L7
    1.00  add ebx,0x1                            0.03  lea eax,[r12+0x1]
    1.00  mov r15d,0x0                           0.03  mov esi,r12d
    1.00  cmp r11b,bpl                           0.03  mov DWORD PTR [rdi],eax
    1.00  setne r15b                             0.03  jmp L2
    1.00  add r8d,r15d                       L4:
    1.00  cmp ebx,r8d                                  xor eax,eax
    1.00  cmovb r8,rbx                                 jmp L6
    1.00  mov DWORD PTR [rsi+r13*4],r8d                nop DWORD PTR [rax]
    1.00  mov rbp,r13                        L5:
    1.00  mov rbx,r8                                   lea edx,[rax+0x1]
    1.00  mov r8,r14                                   mov DWORD PTR [rdi],edx
    1.00  cmp rbp,r9                         L6:
    1.00  jb L7                                        add rax,0x1
L8:                                                    cmp rbx,rax
    0.03  add rdi,0x1                                  jne L5
    0.03  mov r8,r12                         L7:
    0.03  cmp rdi,rcx                               ·  pop rbx
    0.03  jb L6                                     ·  mov eax,DWORD PTR [rdi+r8*4]
L9:                                                 ·  pop rbp
       ·  cmp rax,r9                                ·  pop r12
       ·  ja L10                                    ·  ret
       ·  mov eax,DWORD PTR [rsi+rax*4]                nop
       ·  mov rbx,QWORD PTR [rsp+0x30]
       ·  mov rbp,QWORD PTR [rsp+0x8]
       ·  mov r12,QWORD PTR [rsp+0x10]
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x20]
       ·  mov r15,QWORD PTR [rsp+0x28]
       ·  jmp L11
L10:
          mov eax,0x0
          mov rbx,QWORD PTR [rsp+0x30]
          mov rbp,QWORD PTR [rsp+0x8]
          mov r12,QWORD PTR [rsp+0x10]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x28]
L11:
       ·  add rsp,0x38
       ·  ret
L12:
       ·  mov eax,0x0
       ·  cmp r9,rsi
       ·  setb al
       ·  ret
L13:
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L14
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L18
L14:
       ·  cmp rcx,0x0
       ·  jne L15
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L18
L15:
       ·  mov r10,rdx
       ·  sub r10,rdi
       ·  cmp rax,r10
       ·  ja L17
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  ja L16
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L18
L16:
          mov eax,0x0
          jmp L22
L17:
          mov eax,0x0
          jmp L22
L18:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L21
       ·  cmp r9,0x0
       ·  je L21
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L20
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L19
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L21
L19:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L22
L20:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L22
L21:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L22:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L13
       ·  cmp eax,0x0
       ·  jne L23
          ud2
L23:
       ·  call L12
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 18.58 for this machine code.
