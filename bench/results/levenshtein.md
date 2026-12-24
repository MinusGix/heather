# levenshtein: choosing the least of three, and a row that is read and written

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2, with one loop and no saves in it. Both find the least of three without a jump. gcc does it with `cmovbe`, which takes a cycle longer than our `cmovb`, and each entry waits for the one before.

Cycles for one entry: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 128 | 4.31 (4.55) | 6.42 (6.44) | 6.27 (6.43) | 3.11 (3.14) |
| 1,024 | 4.91 (4.91) | 6.86 (6.91) | 6.81 (6.85) | 3.32 (3.35) |
| instructions | 18.59 | 15.49 | 15.39 | 15.94 |
| bytes of code | 612 | 175 | 431 | 438 |

## Heather

```heather
// The edit distance of two strings, with one row of the table. `row` has room
// for one more word than `ys` has bytes.
import std::word;
import std::data::list::buffer;
import std::text::edit_row;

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

// It is the library's `EditRow::distance`. `EditRow::distance_is` proves that this is the least number of edits.
theorem levenshtein_is(row: List<u32>, xs, ys: List<u8>, room: len(ys) < len(row), small: len(row) < pow(2, 64)): levenshtein(row, xs, ys, room, small) = EditRow::distance(row, xs, ys, room, small) { Refl() }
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
       ·  sub rsp,0x30                              ·  mov r11,rsi
       ·  mov eax,0x0                               ·  xor eax,eax
       ·  mov QWORD PTR [rsp],rbx                   ·  push rbp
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
       ·  mov r10d,0x0                           0.03  nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rdi,rcx                        L3:
       ·  jae L9                                 1.00  add rdx,0x1
L6:                                              1.00  mov r9d,esi
    0.03  movzx r11d,BYTE PTR [rdx+rdi*1]        1.00  xor ecx,ecx
    0.03  mov rbx,r10                            1.00  mov esi,DWORD PTR [rdi+rdx*4]
    0.03  add ebx,0x1                            1.00  cmp BYTE PTR [rbp+rdx*1-0x1],r10b
    0.03  mov DWORD PTR [rsi],ebx                1.00  setne cl
    0.03  mov ebp,0x0                            1.00  add ecx,r9d
    0.03  mov r12,rbx                            1.00  cmp esi,eax
    0.03  cmp rbp,r9                             1.00  cmovbe eax,esi
    0.03  jae L8                                 1.00  add eax,0x1
L7:                                              1.00  cmp ecx,eax
    1.00  lea r13,[rbp+0x1]                      1.00  cmovbe eax,ecx
    1.00  mov r14d,DWORD PTR [rsi+r13*4]         1.00  mov DWORD PTR [rdi+rdx*4],eax
    1.00  movzx ebp,BYTE PTR [r8+rbp*1]          1.00  cmp rdx,r8
    1.00  cmp r14d,ebx                           1.00  jne L3
    1.00  cmovb rbx,r14                          0.03  add r12,0x1
    1.00  add ebx,0x1                            0.03  cmp rbx,r12
    1.00  mov r15d,0x0                           0.03  je L7
    1.00  cmp r11b,bpl                           0.03  lea eax,[r12+0x1]
    1.00  setne r15b                             0.03  mov esi,r12d
    1.00  add r10d,r15d                          0.03  mov DWORD PTR [rdi],eax
    1.00  cmp ebx,r10d                           0.03  jmp L2
    1.00  cmovb r10,rbx                      L4:
    1.00  mov DWORD PTR [rsi+r13*4],r10d               xor eax,eax
    1.00  mov rbp,r13                                  jmp L6
    1.00  mov rbx,r10                                  nop DWORD PTR [rax]
    1.00  mov r10,r14                        L5:
    1.00  cmp rbp,r9                                   lea edx,[rax+0x1]
    1.00  jb L7                                        mov DWORD PTR [rdi],edx
L8:                                          L6:
    0.03  add rdi,0x1                                  add rax,0x1
    0.03  mov r10,r12                                  cmp rbx,rax
    0.03  cmp rdi,rcx                                  jne L5
    0.03  jb L6                              L7:
L9:                                                 ·  pop rbx
       ·  cmp rax,r9                                ·  mov eax,DWORD PTR [rdi+r8*4]
       ·  ja L10                                    ·  pop rbp
       ·  mov eax,DWORD PTR [rsi+rax*4]             ·  pop r12
       ·  mov rbx,QWORD PTR [rsp]                   ·  ret
       ·  mov rbp,QWORD PTR [rsp+0x8]                  nop
       ·  mov r12,QWORD PTR [rsp+0x10]
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x20]
       ·  mov r15,QWORD PTR [rsp+0x28]
       ·  jmp L11
L10:
          mov eax,0x0
          mov rbx,QWORD PTR [rsp]
          mov rbp,QWORD PTR [rsp+0x8]
          mov r12,QWORD PTR [rsp+0x10]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x28]
L11:
       ·  add rsp,0x30
       ·  ret
L12:
       ·  mov eax,0x0
       ·  cmp r9,rsi
       ·  setb al
       ·  ret
L13:
       ·  sub rsp,0x18
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  mov r10d,0x0
       ·  cmp rax,0x0
       ·  sete r10b
       ·  mov r11d,0x0
       ·  cmp rcx,0x0
       ·  sete r11b
       ·  or r10d,r11d
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,rdi
       ·  sub r15,rdx
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14d,0x0
       ·  cmp rax,r11
       ·  setbe r14b
       ·  mov r11d,0x0
       ·  cmp rcx,r15
       ·  setbe r11b
       ·  and r14d,r11d
       ·  or r10d,r14d
       ·  cmp r10b,0x0
       ·  je L15
       ·  mov r10d,0x0
       ·  cmp rax,0x0
       ·  sete r10b
       ·  mov r11d,0x0
       ·  cmp r9,0x0
       ·  sete r11b
       ·  or r10d,r11d
       ·  mov r11,r8
       ·  sub r11,rdi
       ·  mov r14,rdi
       ·  sub r14,r8
       ·  mov r15d,0x0
       ·  cmp rax,r11
       ·  setbe r15b
       ·  mov eax,0x0
       ·  cmp r9,r14
       ·  setbe al
       ·  and r15d,eax
       ·  or r10d,r15d
       ·  cmp r10b,0x0
       ·  je L14
       ·  mov eax,0x1
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L16
L14:
          mov eax,0x0
          cmp r9,0x0
          sete al
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L16
L15:
          mov eax,0x0
          cmp rcx,0x0
          sete al
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
L16:
       ·  add rsp,0x18
       ·  ret
a call starts here:
       ·  call L13
       ·  cmp eax,0x0
       ·  jne L17
          ud2
L17:
       ·  call L12
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 18.59 for this machine code.
