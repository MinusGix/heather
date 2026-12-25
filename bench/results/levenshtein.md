# levenshtein: choosing the least of three, and a row that is read and written

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2, with one loop and no saves in it. Both find the least of three without a jump. gcc does it with `cmovbe`, which takes a cycle longer than our `cmovb`, and each entry waits for the one before.

Cycles for one entry: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 128 | 4.55 (4.52–4.64) | 6.58 (6.32–6.60) | 6.44 (6.40–6.58) | 3.15 (3.04–3.42) |
| 1,024 | 4.99 (4.95–5.01) | 7.04 (7.03–7.04) | 7.03 (6.90–7.04) | 3.52 (3.40–3.80) |
| instructions | 18.58 | 15.49 | 15.39 | 15.94 |
| bytes of code | 580 | 175 | 431 | 438 |

## Heather

```heather
// The edit distance of two strings, with one row of the table. `row` has room
// for one more word than `ys` has bytes.
import std::word;
import std::data::list::buffer;
import std::text::edit_row;

fn smaller(a, b: u32) → u32 { if a < b { a } else { b } }

fn levenshtein(row: List<u32>, xs, ys: List<u8>, room: ys.len() < row.len(), small: Fits<u64>(row.len())) → u32 {
    let mut r: Buffer(u32, Succ(ys.len())) := Buffer::mk(row, room);
    let mut k: u64 := 0;
    while k.toNat() < ys.len() {
        r[k] := k.resize(32);
        k := k + 1;
    }
    r[k] := k.resize(32);
    let mut i: u32 := 0;
    for x in xs {
        let mut corner := i;
        i := i + 1;
        let mut left := i;
        r[0] := i;
        let mut j: u64 := 0;
        while j.toNat() < ys.len() {
            let above := r[j + 1];
            left := smaller(smaller(above, left) + 1, corner + if x == ys[j] { 0 } else { 1 });
            r[j + 1] := left;
            corner := above;
            j := j + 1;
        }
    }
    r[k]
}

// It is the library's `EditRow::distance`. `EditRow::distance_is` proves that this is the least number of edits.
theorem levenshtein_is(
    row: List<u32>, xs, ys: List<u8>, room: ys.len() < row.len(), small: Fits<u64>(row.len()),
): levenshtein(row, xs, ys, room, small) = EditRow::distance(row, xs, ys, room, small) {
    Refl()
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
L1:                                                 ·  push r12
       ·  sub rsp,0x38                              ·  mov r11,rsi
       ·  mov eax,0x0                               ·  xor eax,eax
       ·  mov QWORD PTR [rsp],rbp                   ·  push rbp
       ·  mov QWORD PTR [rsp+0x8],r8                ·  mov rbp,rcx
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
       ·  mov DWORD PTR [rdi+rax*4],eax             ·  test r8,r8
       ·  mov esi,0x0                               ·  je L4
       ·  mov r8d,0x0                               ·  xor r12d,r12d
       ·  mov QWORD PTR [rsp+0x30],rbx              ·  xor esi,esi
       ·  mov r10,QWORD PTR [rsp+0x8]               ·  mov eax,0x1
       ·  cmp rsi,rcx                               ·  nop DWORD PTR [rax]
       ·  jae L7                             L2:
L4:                                              0.03  movzx r10d,BYTE PTR [r11+r12*1]
    0.03  movzx r11d,BYTE PTR [rdx+rsi*1]        0.03  xor edx,edx
    0.03  mov rbx,r8                             0.03  nop WORD PTR [rax+rax*1+0x0]
    0.03  add ebx,0x1                        L3:
    0.03  mov DWORD PTR [rdi],ebx                1.00  add rdx,0x1
    0.03  mov ebp,0x0                            1.00  mov r9d,esi
    0.03  mov r12,rbx                            1.00  xor ecx,ecx
    0.03  cmp rbp,r9                             1.00  mov esi,DWORD PTR [rdi+rdx*4]
    0.03  jae L6                                 1.00  cmp BYTE PTR [rbp+rdx*1-0x1],r10b
L5:                                              1.00  setne cl
    1.00  lea r13,[rbp+0x1]                      1.00  add ecx,r9d
    1.00  mov r14d,DWORD PTR [rdi+r13*4]         1.00  cmp esi,eax
    1.00  movzx ebp,BYTE PTR [r10+rbp*1]         1.00  cmovbe eax,esi
    1.00  cmp r14d,ebx                           1.00  add eax,0x1
    1.00  cmovb rbx,r14                          1.00  cmp ecx,eax
    1.00  add ebx,0x1                            1.00  cmovbe eax,ecx
    1.00  mov r15d,0x0                           1.00  mov DWORD PTR [rdi+rdx*4],eax
    1.00  cmp r11b,bpl                           1.00  cmp rdx,r8
    1.00  setne r15b                             1.00  jne L3
    1.00  add r8d,r15d                           0.03  add r12,0x1
    1.00  cmp ebx,r8d                            0.03  cmp rbx,r12
    1.00  cmovb r8,rbx                           0.03  je L7
    1.00  mov DWORD PTR [rdi+r13*4],r8d          0.03  lea eax,[r12+0x1]
    1.00  mov rbp,r13                            0.03  mov esi,r12d
    1.00  mov rbx,r8                             0.03  mov DWORD PTR [rdi],eax
    1.00  mov r8,r14                             0.03  jmp L2
    1.00  cmp rbp,r9                         L4:
    1.00  jb L5                                        xor eax,eax
L6:                                                    jmp L6
    0.03  add rsi,0x1                                  nop DWORD PTR [rax]
    0.03  mov r8,r12                         L5:
    0.03  cmp rsi,rcx                                  lea edx,[rax+0x1]
    0.03  jb L4                                        mov DWORD PTR [rdi],edx
L7:                                          L6:
       ·  mov eax,DWORD PTR [rdi+rax*4]                add rax,0x1
       ·  mov rbx,QWORD PTR [rsp+0x30]                 cmp rbx,rax
       ·  mov rbp,QWORD PTR [rsp]                      jne L5
       ·  mov r12,QWORD PTR [rsp+0x10]       L7:
       ·  mov r13,QWORD PTR [rsp+0x18]              ·  pop rbx
       ·  mov r14,QWORD PTR [rsp+0x20]              ·  mov eax,DWORD PTR [rdi+r8*4]
       ·  mov r15,QWORD PTR [rsp+0x28]              ·  pop rbp
       ·  add rsp,0x38                              ·  pop r12
       ·  ret                                       ·  ret
L8:                                                    nop
       ·  mov eax,0x0
       ·  cmp r9,rsi
       ·  setb al
       ·  ret
L9:
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L10
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L14
L10:
       ·  cmp rcx,0x0
       ·  jne L11
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L14
L11:
       ·  mov r10,rdx
       ·  sub r10,rdi
       ·  cmp rax,r10
       ·  ja L13
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  ja L12
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L14
L12:
          mov eax,0x0
          jmp L18
L13:
          mov eax,0x0
          jmp L18
L14:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L17
       ·  cmp r9,0x0
       ·  je L17
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L16
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L17
L15:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L18
L16:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L18
L17:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L18:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L19
          ud2
L19:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 18.58 for this machine code.
