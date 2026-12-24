# bubble_pass: a swap that happens half of the time

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay. With an index it waits, in our code and in Rust's.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 5.69 (5.83) | 1.37 (1.40) | 1.26 (1.44) | 4.90 (5.65) |
| 131,072 | 4.90 (5.74) | 1.27 (1.95) | 1.11 (1.60) | 4.91 (5.90) |
| 2,097,152 | 7.29 (8.82) | 5.04 (6.23) | 4.40 (6.18) | 6.36 (7.70) |
| instructions | 11.97 | 8.93 | 8.93 | 8.47 |
| bytes of code | 121 | 40 | 40 | 136 |

## Heather, `bubble_pass` is measured

```heather
// One pass of bubble sort: the largest word goes to the end.
import std::word;
import std::data::list::buffer;

fn bubble_pass(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs), some: 0 < n) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n - 1 {
        let x = a[i];
        let y = a[i + 1];
        if y < x {
            a[i] := y;
            a[i + 1] := x;
        }
    }
    a.items
}

// The same, with both words stored in every round.
fn bubble_pass_always(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs), some: 0 < n) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n - 1 {
        let x = a[i];
        let y = a[i + 1];
        a[i] := if y < x { y } else { x };
        a[i + 1] := if y < x { x } else { y };
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void bubble_pass(uint32_t *xs, size_t n) {
    for (size_t i = 0; i + 1 < n; i++) {
        uint32_t x = xs[i], y = xs[i + 1];
        if (y < x) {
            xs[i] = y;
            xs[i + 1] = x;
        }
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
L1:                                               ·  cmp rsi,0x1
       ·  sub rdx,0x1                             ·  jbe L3
       ·  mov rax,0x0                             ·  lea rcx,[rdi+rsi*4-0x4]
L2:                                               ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  cmp rax,rdx                      L1:
    1.00  jae L4                               1.00  mov eax,DWORD PTR [rdi]
    1.00  mov rcx,rax                          1.00  mov edx,DWORD PTR [rdi+0x4]
    1.00  add rcx,0x1                          1.00  cmp edx,eax
    1.00  mov r8d,DWORD PTR [rdi+rax*4]        1.00  jae L2
    1.00  mov r9d,DWORD PTR [rdi+rcx*4]        0.97  mov DWORD PTR [rdi],edx
    1.00  cmp r9d,r8d                          0.97  mov DWORD PTR [rdi+0x4],eax
    1.00  jae L3                           L2:
    0.97  mov DWORD PTR [rdi+rax*4],r9d        1.00  add rdi,0x4
    0.97  mov DWORD PTR [rdi+rcx*4],r8d        1.00  cmp rdi,rcx
L3:                                            1.00  jne L1
    1.00  mov rax,rcx                      L3:
    1.00  jmp L2                                  ·  ret
L4:                                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
L5:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  mov r11,0x0
       ·  cmp r10,rdx
       ·  setb r11b
       ·  and eax,r11d
       ·  ret
a call starts here:
       ·  call L5
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `88b1329f9f46eadb` for this machine code.
