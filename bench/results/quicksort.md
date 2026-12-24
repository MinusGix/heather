# quicksort: recursion, and a partition

2026-12-24 07:54 UTC, commit 84e85d848  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop of `partition` gives back the buffer and a place, and the reader makes two loops. The second needs the buffer as it was. Recursion itself is fine.

Cycles for one word: the best round, and the worst in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 4,096 | 147.60 (150.25) | 149.27 (152.09) | 137.75 (138.42) |
| 131,072 | 221.05 (224.26) | 216.18 (220.47) | 199.09 (204.74) |
| 1,048,576 | 262.18 (264.95) | 254.90 (257.44) | 237.78 (240.25) |
| instructions | 89.41 | 90.86 | 94.60 |
| bytes of code | 10 | 134 | 5 |

The compiler refuses `quicksort`:

```
it calls a function without machine code: it needs a buffer as it was before it changed, or calls a function that changes a buffer with two that may be the same
```

## Heather

```heather
// Quicksort in place.
import std::word;
import native::native;
import native::forms;
import std::data::list::buffer;

// Put the words below the last one in front, and the last one after them.
// The answer is its place.
fn partition(n: Nat, a: &mut Buffer(u32, n), lo, hi: u64, some: lo < hi, fits: hi.toNat() <= n) → u64 {
    let pivot = a[hi - 1];
    let mut i = lo;
    let mut j = lo;
    while lo <= i && i <= j && j < hi - 1 {
        let x = a[j];
        if x < pivot {
            a[j] := a[i];
            a[i] := x;
            i := i + 1;
        }
        j := j + 1;
    }
    if i < hi {
        a[hi - 1] := a[i];
        a[i] := pivot;
    }
    i
}

// Functions that others call, or that call themselves, need these two lines to be compiled.
fn partition_native → Native(partition) { by read }

register native partition_native;

// Sort what is before and after `m`, where `partition` put the word that belongs there.
// The first test always passes. It says to `omega` what `partition` gives.
// workaround: [[decreases-two-calls-after-a-loop]]: `sort(lo, hi)` would call `partition` itself.
fn sort(n: Nat, a: &mut Buffer(u32, n), lo, hi, m: u64, fits: hi.toNat() <= n) → Unit decreases hi.toNat() - lo.toNat() {
    if lo <= m && m < hi {
        if some: lo < m {
            let k = partition(n, &mut a, lo, m, some, by omega);
            sort(n, &mut a, lo, m, k, by omega);
        }
        if some: m + 1 < hi {
            let k = partition(n, &mut a, m + 1, hi, some, fits);
            sort(n, &mut a, m + 1, hi, k, fits);
        }
    }
}

fn sort_native → Native(sort) { by read }

register native sort_native;

fn quicksort(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    if some: 0 < n {
        let k = partition(n.toNat(), &mut a, 0, n, some, by omega);
        sort(n.toNat(), &mut a, 0, n, k, by omega);
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* Put the words below the last one in front, and the last one after them. */
static size_t partition(uint32_t *xs, size_t lo, size_t hi) {
    uint32_t pivot = xs[hi - 1];
    size_t i = lo;
    for (size_t j = lo; j < hi - 1; j++) {
        uint32_t x = xs[j];
        if (x < pivot) {
            xs[j] = xs[i];
            xs[i] = x;
            i++;
        }
    }
    xs[hi - 1] = xs[i];
    xs[i] = pivot;
    return i;
}

static void sort(uint32_t *xs, size_t lo, size_t hi) {
    if (hi - lo < 2) return;
    size_t m = partition(xs, lo, hi);
    sort(xs, lo, m);
    sort(xs, m + 1, hi);
}

void quicksort(uint32_t *xs, size_t n) { sort(xs, 0, n); }
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
gcc -O2
       ·  mov rdx,rsi
       ·  xor esi,esi
       ·  jmp <sort>
          nop WORD PTR [rax+rax*1+0x0]
   89.39  in sort
```
