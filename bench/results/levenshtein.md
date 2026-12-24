# levenshtein: choosing the least of three, and a row that is read and written

2026-12-24 07:54 UTC, commit 84e85d848  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The row has one word more than the string, and a test against `Succ(len(ys))` can't be read. After that comes a store right after a loop.

Cycles for one entry: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 128 | 6.34 (6.44) | 6.43 (6.43) | 3.15 (3.18) |
| 1,024 | 6.70 (6.90) | 6.90 (6.94) | 3.37 (3.38) |
| instructions | 15.49 | 15.39 | 15.94 |
| bytes of code | 175 | 431 | 438 |

The compiler refuses `levenshtein`:

```
`read` can't make code for `Succ(len(arg3))`: no word holds this number
```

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
gcc -O2
       ·  push r12
       ·  mov r11,rsi
       ·  xor eax,eax
       ·  push rbp
       ·  mov rbp,rcx
       ·  push rbx
       ·  mov rbx,rdx
       ·  nop
L1:
    0.03  mov rdx,rax
    0.03  mov DWORD PTR [rdi+rax*4],eax
    0.03  add rax,0x1
    0.03  cmp r8,rdx
    0.03  jne L1
       ·  test rbx,rbx
       ·  je L7
       ·  mov DWORD PTR [rdi],0x1
       ·  test r8,r8
       ·  je L4
       ·  xor r12d,r12d
       ·  xor esi,esi
       ·  mov eax,0x1
       ·  nop DWORD PTR [rax]
L2:
    0.03  movzx r10d,BYTE PTR [r11+r12*1]
    0.03  xor edx,edx
    0.03  nop WORD PTR [rax+rax*1+0x0]
L3:
    1.00  add rdx,0x1
    1.00  mov r9d,esi
    1.00  xor ecx,ecx
    1.00  mov esi,DWORD PTR [rdi+rdx*4]
    1.00  cmp BYTE PTR [rbp+rdx*1-0x1],r10b
    1.00  setne cl
    1.00  add ecx,r9d
    1.00  cmp esi,eax
    1.00  cmovbe eax,esi
    1.00  add eax,0x1
    1.00  cmp ecx,eax
    1.00  cmovbe eax,ecx
    1.00  mov DWORD PTR [rdi+rdx*4],eax
    1.00  cmp rdx,r8
    1.00  jne L3
    0.03  add r12,0x1
    0.03  cmp rbx,r12
    0.03  je L7
    0.03  lea eax,[r12+0x1]
    0.03  mov esi,r12d
    0.03  mov DWORD PTR [rdi],eax
    0.03  jmp L2
L4:
          xor eax,eax
          jmp L6
          nop DWORD PTR [rax]
L5:
          lea edx,[rax+0x1]
          mov DWORD PTR [rdi],edx
L6:
          add rax,0x1
          cmp rbx,rax
          jne L5
L7:
       ·  pop rbx
       ·  mov eax,DWORD PTR [rdi+r8*4]
       ·  pop rbp
       ·  pop r12
       ·  ret
          nop
```
