# count_words: a hash table with insertion and lookup in one buffer

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, with half as many instructions more. Those are the masks and the doubled places, and nothing waits for them. Rust is faster in the first cache. It doesn't have fewer instructions, but only 1.3 of its jumps are taken for a word, and 3.5 of gcc's, and [the model](../clock/README.md) says the same.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 4.43 (4.36–4.51) | 5.04 (4.96–5.16) | 5.05 (4.81–5.20) | 2.99 (2.93–3.02) |
| 65,536 | 12.56 (12.23–13.07) | 12.66 (12.52–13.69) | 12.94 (12.88–13.07) | 10.47 (10.16–10.82) |
| 2,097,152 | 35.30 (33.23–36.81) | 33.77 (30.78–35.20) | 32.81 (30.87–33.72) | 30.70 (28.95–32.81) |
| instructions | 27.75 | 18.53 | 18.53 | 18.79 |
| bytes of code | 480 | 98 | 96 | 187 |

## Heather

```heather
// How often is each word there? A table with open addresses holds the words and their counts side by
// side: the word of place `i` is at `2 * i`, and its count after it. A count of 0 marks a free place.
import std::word;
import std::data::bitvec::facts;
import std::data::list::buffer;

fn mixed(key: u64) → u64 { (key * 0x9e3779b97f4a7c15) >> 32 }

// The place of the key, or the free one where it belongs.
fn find(k: ℕ, table: Buffer(u64, k), mask, key: u64, fits: 2 * mask.toNat() + 1 < k) → u64 {
    let mut i := mixed(key) & mask;
    let mut tried := 0;
    while tried < mask && table[2 * (i & mask) + 1] != 0 && table[2 * (i & mask)] != key {
        i := i + 1;
        tried := tried + 1;
    }
    i & mask
}

theorem find_is_there(
    k: ℕ, table: Buffer(u64, k), mask, key: u64, fits: 2 * mask.toNat() + 1 < k,
): find(k, table, mask, key, fits) <= mask {
    Word::band_known(64, _, mask).right
}

fn count_words(
    xs, room: List<u64>,
    n, mask: u64,
    all: n.toNat() <= xs.len(),
    fits: 2 * mask.toNat() + 1 < room.len(),
) → List<u64> {
    let mut table := Buffer::mk(room, le_refl(room.len()));
    for i in n {
        let place := find(room.len(), table, mask, xs[i], fits);
        have there: place <= mask := find_is_there(room.len(), table, mask, xs[i], fits);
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
Heather                                    gcc -O2
          int3                                    ·  mov r8,rsi
          int3                                    ·  lea r11,[rdi+rdx*8]
          int3                                    ·  movabs r10,0x9e3779b97f4a7c15
          int3                                    ·  test rdx,rdx
          int3                                    ·  je L5
          int3                                    ·  cs nop WORD PTR [rax+rax*1+0x0]
          int3                             L1:
          int3                                 1.00  mov r9,QWORD PTR [rdi]
          int3                                 1.00  mov rax,r9
          int3                                 1.00  imul rax,r10
          int3                                 1.00  shr rax,0x20
          int3                                 1.00  jmp L3
          int3                             L2:
          int3                                 0.75  cmp r9,QWORD PTR [rdx]
          int3                                 0.75  je L4
          int3                                       add rax,0x1
          int3                             L3:
          int3                                 1.00  and rax,rcx
          int3                                 1.00  mov rdx,rax
          int3                                 1.00  shl rdx,0x4
          int3                                 1.00  lea rsi,[r8+rdx*1+0x8]
          int3                                 1.00  add rdx,r8
          int3                                 1.00  cmp QWORD PTR [rsi],0x0
          int3                                 1.00  jne L2
          int3                             L4:
          int3                                 1.00  add rdi,0x8
          int3                                 1.00  mov QWORD PTR [rdx],r9
          int3                                 1.00  add QWORD PTR [rsi],0x1
          int3                                 1.00  cmp r11,rdi
          int3                                 1.00  jne L1
          int3                             L5:
          int3                                    ·  ret
          int3                                       cs nop WORD PTR [rax+rax*1+0x0]
          int3                                       nop DWORD PTR [rax+0x0]
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L1:
       ·  sub rsp,0x18
       ·  movabs rax,0x9e3779b97f4a7c15
       ·  mov esi,0x0
       ·  mov QWORD PTR [rsp],r13
       ·  mov QWORD PTR [rsp+0x8],r14
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  cmp rsi,r8
       ·  jae L5
L2:
    1.00  mov r10,QWORD PTR [rdi+rsi*8]
    1.00  mov r11,r10
    1.00  imul r11,rax
    1.00  shr r11,0x20
    1.00  and r11,r9
    1.00  mov r13d,0x0
    1.00  cmp r13,r9
    1.00  jae L4
L3:
    1.00  mov r14,r11
    1.00  and r14,r9
    1.00  shl r14,1
    1.00  lea r15,[r14+0x1]
    1.00  mov r15,QWORD PTR [rdx+r15*8]
    1.00  mov r14,QWORD PTR [rdx+r14*8]
    1.00  cmp r15,0x0
    1.00  je L4
    0.75  cmp r14,r10
    0.75  je L4
          add r11,0x1
          add r13,0x1
          cmp r13,r9
          jb L3
L4:
    1.00  and r11,r9
    1.00  shl r11,1
    1.00  mov QWORD PTR [rdx+r11*8],r10
    1.00  add r11,0x1
    1.00  mov r10,QWORD PTR [rdx+r11*8]
    1.00  add r10,0x1
    1.00  mov QWORD PTR [rdx+r11*8],r10
    1.00  add rsi,0x1
    1.00  cmp rsi,r8
    1.00  jb L2
L5:
       ·  mov r13,QWORD PTR [rsp]
       ·  mov r14,QWORD PTR [rsp+0x8]
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  mov rax,rdx
       ·  mov rdx,rcx
       ·  add rsp,0x18
       ·  ret
L6:
       ·  sub rsp,0x18
       ·  movabs rax,0x7fffffffffffffff
       ·  mov r10,r9
       ·  shl r10,1
       ·  lea r11,[rcx-0x2]
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15d,0x0
       ·  cmp rcx,0x2
       ·  setae r15b
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14d,0x0
       ·  cmp r10,r11
       ·  setbe r14b
       ·  and r15d,r14d
       ·  mov r10d,0x0
       ·  cmp r9,rax
       ·  setbe r10b
       ·  and r10d,r15d
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  and eax,r10d
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  add rsp,0x18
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
```

`instructions` in bench/programs.toml is 27.75 for this machine code.
