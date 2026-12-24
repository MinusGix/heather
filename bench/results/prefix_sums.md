# prefix_sums: a total that is also stored in each round

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The compiler needs the buffer and the total from one loop, and makes two loops. The second would need the buffer as it was. The reader's branch has repaired this.

Cycles for one word: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 4,096 | 0.90 (0.96) | 0.92 (1.00) | 0.89 (0.95) |
| 131,072 | 0.89 (0.93) | 0.88 (0.93) | 0.92 (0.93) |
| 4,194,304 | 0.97 (1.01) | 0.90 (1.00) | 0.91 (1.04) |
| instructions | 5.02 | 5.02 | 2.44 |
| bytes of code | 31 | 31 | 127 |

The compiler refuses `prefix_sums`:

```
a loop needs a buffer as it was before it changed, or no plan for the registers passed its test
```

## Heather

```heather
// Replace each word by the sum of all up to it.
import std::word;
import std::data::list::buffer;

fn prefix_sums(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    let mut total = 0;
    for i in n {
        total := total + a[i];
        a[i] := total;
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void prefix_sums(uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) {
        total += xs[i];
        xs[i] = total;
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  test rsi,rsi
       ·  je L2
       ·  lea rdx,[rdi+rsi*4]
       ·  xor eax,eax
       ·  nop DWORD PTR [rax+rax*1+0x0]
L1:
    1.00  add eax,DWORD PTR [rdi]
    1.00  add rdi,0x4
    1.00  mov DWORD PTR [rdi-0x4],eax
    1.00  cmp rdi,rdx
    1.00  jne L1
L2:
       ·  ret
          nop
```
