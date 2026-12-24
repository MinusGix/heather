# count_words: a hash table with insertion and lookup in one buffer

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, with half as many instructions more. Those are the masks and the doubled places, and nothing waits for them. Rust is faster in the first cache. It doesn't have fewer instructions, but only 1.3 of its jumps are taken for a word, and 3.5 of gcc's, and [the model](../clock/README.md) says the same.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 4.69 (4.37–5.60) | 5.02 (4.84–5.12) | 5.00 (4.86–5.08) | 3.02 (2.81–3.08) |
| 65,536 | 13.00 (12.60–13.56) | 12.87 (12.76–13.51) | 13.25 (12.94–13.42) | 10.31 (10.08–10.81) |
| 2,097,152 | 33.23 (31.92–34.80) | 30.77 (28.42–33.61) | 30.16 (29.01–32.55) | 28.40 (26.28–31.94) |
| instructions | 27.73 | 18.53 | 18.53 | 18.79 |
| bytes of code | 404 | 98 | 96 | 187 |

## Heather

```heather
// How often is each word there? A table with open addresses holds the words and their counts side by
// side: the word of place `i` is at `2 * i`, and its count after it. A count of 0 marks a free place.
import std::word;
import std::data::bitvec::facts;
import std::data::list::buffer;

fn mixed(key: u64) → u64 { (key * 0x9e3779b97f4a7c15) >> 32 }

// The place of the key, or the free one where it belongs.
fn find(k: Nat, table: Buffer(u64, k), mask, key: u64, fits: 2 * mask.toNat() + 1 < k) → u64 {
    let mut i = mixed(key) & mask;
    let mut tried = 0;
    while tried < mask && table[2 * (i & mask) + 1] != 0 && table[2 * (i & mask)] != key {
        i := i + 1;
        tried := tried + 1;
    }
    i & mask
}

theorem find_is_there(k: Nat, table: Buffer(u64, k), mask, key: u64, fits: 2 * mask.toNat() + 1 < k): find(k, table, mask, key, fits) <= mask { Word::band_known(64, _, mask).right }

fn count_words(xs, room: List<u64>, n, mask: u64, all: n.toNat() <= len(xs), fits: 2 * mask.toNat() + 1 < len(room)) → List<u64> {
    let mut table = Buffer::mk(room, le_refl(len(room)));
    for i in n {
        let place = find(len(room), table, mask, xs[i], fits);
        have there: place <= mask := find_is_there(len(room), table, mask, xs[i], fits);
        table[2 * place] := xs[i];
        table[2 * place + 1] := table[2 * place + 1] + 1;
    }
    table.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void count_words(const uint64_t *xs, uint64_t *table, size_t n, size_t mask) {
    for (size_t j = 0; j < n; j++) {
        size_t i = xs[j] * 0x9e3779b97f4a7c15 >> 32 & mask;
        while (table[2 * i + 1] && table[2 * i] != xs[j]) i = (i + 1) & mask;
        table[2 * i] = xs[j];
        table[2 * i + 1]++;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  mov r8,rsi
       ·  sub rsp,0x10                              ·  lea r11,[rdi+rdx*8]
       ·  mov eax,0x0                               ·  movabs r10,0x9e3779b97f4a7c15
       ·  mov QWORD PTR [rsp],r14                   ·  test rdx,rdx
       ·  mov QWORD PTR [rsp+0x8],r15               ·  je L5
       ·  cmp rax,r8                                ·  cs nop WORD PTR [rax+rax*1+0x0]
       ·  jae L5                             L1:
L2:                                              1.00  mov r9,QWORD PTR [rdi]
    1.00  mov rsi,QWORD PTR [rdi+rax*8]          1.00  mov rax,r9
    1.00  movabs r10,0x9e3779b97f4a7c15          1.00  imul rax,r10
    1.00  imul r10,rsi                           1.00  shr rax,0x20
    1.00  shr r10,0x20                           1.00  jmp L3
    1.00  and r10,r9                         L2:
    1.00  mov r11d,0x0                           0.75  cmp r9,QWORD PTR [rdx]
    1.00  cmp r11,r9                             0.75  je L4
    1.00  jae L4                                       add rax,0x1
L3:                                          L3:
    1.00  mov r14,r10                            1.00  and rax,rcx
    1.00  and r14,r9                             1.00  mov rdx,rax
    1.00  shl r14,1                              1.00  shl rdx,0x4
    1.00  lea r15,[r14+0x1]                      1.00  lea rsi,[r8+rdx*1+0x8]
    1.00  mov r15,QWORD PTR [rdx+r15*8]          1.00  add rdx,r8
    1.00  mov r14,QWORD PTR [rdx+r14*8]          1.00  cmp QWORD PTR [rsi],0x0
    1.00  cmp r15,0x0                            1.00  jne L2
    1.00  je L4                              L4:
    0.75  cmp r14,rsi                            1.00  add rdi,0x8
    0.75  je L4                                  1.00  mov QWORD PTR [rdx],r9
          add r10,0x1                            1.00  add QWORD PTR [rsi],0x1
          add r11,0x1                            1.00  cmp r11,rdi
          cmp r11,r9                             1.00  jne L1
          jb L3                              L5:
L4:                                                 ·  ret
    1.00  and r10,r9                                   cs nop WORD PTR [rax+rax*1+0x0]
    1.00  shl r10,1                                    nop DWORD PTR [rax+0x0]
    1.00  mov QWORD PTR [rdx+r10*8],rsi
    1.00  add r10,0x1
    1.00  mov rsi,QWORD PTR [rdx+r10*8]
    1.00  add rsi,0x1
    1.00  mov QWORD PTR [rdx+r10*8],rsi
    1.00  add rax,0x1
    1.00  cmp rax,r8
    1.00  jb L2
L5:
       ·  mov r14,QWORD PTR [rsp]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov rax,rdx
       ·  mov rdx,rcx
       ·  add rsp,0x10
       ·  ret
L6:
       ·  sub rsp,0x10
       ·  mov rax,r9
       ·  shl rax,1
       ·  lea r10,[rcx-0x2]
       ·  mov r11d,0x0
       ·  cmp rcx,0x2
       ·  setae r11b
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15d,0x0
       ·  cmp rax,r10
       ·  setbe r15b
       ·  and r11d,r15d
       ·  movabs rax,0x7fffffffffffffff
       ·  mov r10d,0x0
       ·  cmp r9,rax
       ·  setbe r10b
       ·  and r10d,r11d
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  and eax,r10d
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  add rsp,0x10
       ·  ret
L7:
       ·  mov rax,rsi
       ·  shl rax,0x3
       ·  cmp rax,0x0
       ·  je L9
       ·  mov r10,rcx
       ·  shl r10,0x3
       ·  cmp r10,0x0
       ·  je L9
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L8
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  jbe L9
          mov eax,0x0
          jmp L10
L8:
          mov eax,0x0
          jmp L10
L9:
       ·  mov eax,0x1
L10:
       ·  ret
a call starts here:
       ·  call L7
       ·  cmp eax,0x0
       ·  jne L11
          ud2
L11:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 27.73 for this machine code.
