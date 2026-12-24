# kruskal: a whole algorithm: a sort, a union-find, and a buffer that nobody gets back

2026-12-24 22:33 UTC, commit 4b5743dd6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc within the noise, with 140 instructions more for a road. The heap has the most, 197 of the 350, and tests `2 * i + 1 < m` in three parts, as in heapsort. The walks to the root have 71, with two tests for places and one that ends the walk, which C does without. 30 of the 64 in the loop save words around its two calls. The first form is a list of roads, which the reader can't take yet, and gives back three words, and C can receive two. **This was written for older machine code, with 350.11 instructions.**

Cycles for one road: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 243.29 (237.86–247.48) | 230.23 (228.66–234.98) | 226.46 (220.87–228.68) | 206.61 (198.67–210.96) |
| 32,768 | 376.45 (368.49–383.67) | 356.01 (352.89–360.90) | 353.23 (344.51–359.68) | 317.63 (304.34–327.59) |
| 1,048,576 | 858.70 (835.78–881.15) | 849.86 (767.70–873.57) | 859.99 (800.45–881.81) | 747.91 (716.42–776.29) |
| instructions | 321.14 | 210.73 | 196.91 | 186.11 |
| bytes of code | 3089 | 415 | 1166 | 911 |

The compiler refuses `kruskal`:

```
`read` can't make code for `arg1`: this is matched on, but values of its type have others of the same type in them, and there is no form for that. Keep them in a buffer, and use places in it (in `read_index`, used by `at`, used by `Pass::when_bit`, used by `Loop::repeat`, used by `Loop::count_by`, used by `loop`, used by `kruskal`)
```

## Heather, `kruskal_lists` is measured

```heather
// The cheapest way to connect `n` towns, by Kruskal's algorithm: take the roads in the order
// of their cost, and leave out each one whose ends are connected already.
//
// What is connected is in `parents`. Each town has a parent, and whoever goes from parent to
// parent comes to the root of its part, which is its own parent. A road is sorted as one word,
// with its cost in the upper half and its place in the list in the lower one.
//
// `Weighted::spanning_forest` in `std::graph::kruskal` is the same algorithm on any type of towns,
// with a proof that nothing connects as much and costs less.
import std::word;
import native::native;
import native::forms;
import std::data::list::buffer;

// # Sorting
// One of the places below `m` that come after `start`.
struct Below(start, m: u64) {
    at: u64,
    after: start < at,
    before: at < m,
}

// Where the larger of the two words below the one at `i` is, or the only one.
fn larger(k: Nat, a: Buffer(u64, k), i, m: u64, some: 2 * i.toNat() + 1 < m.toNat(), fits: m.toNat() <= k) → Below(i, m) {
    let left = 2 * i + 1;
    if two: left + 1 < m {
        if a[left] < a[left + 1] { Below::mk(left + 1, by omega, two) } else { Below::mk(left, by omega, by omega) }
    } else { Below::mk(left, by omega, by omega) }
}

// Let the word at `start` sink below the larger ones, among the first `m`.
fn sink(k: Nat, a: &mut Buffer(u64, k), start, m: u64, fits: m.toNat() <= k) → Unit {
    let mut i = start;
    while 2 * i.toNat() + 1 < m.toNat() decreases m.toNat() - i.toNat() {
        let next = larger(k, a, i, m, by omega, fits);
        have after := next.after;
        have before := next.before;
        let x = a[i];
        if x < a[next.at] {
            a[i] := a[next.at];
            a[next.at] := x;
            i := next.at;
        } else {
            i := m;
        }
    }
}

// Functions that others call need these two lines to be compiled.
fn sink::native → Native(sink) { by read }

register native sink::native;

fn sort(k: Nat, a: &mut Buffer(u64, k), n: u64, fits: n.toNat() <= k) → Unit {
    let mut i = n >> 1;
    while 0 < i {
        i := i - 1;
        sink(k, &mut a, i, n, fits);
    }
    let mut m = n;
    while 1 < m && m <= n {
        m := m - 1;
        let x = a[0];
        a[0] := a[m];
        a[m] := x;
        sink(k, &mut a, 0, m, by omega);
    }
}

fn sort::native → Native(sort) { by read }

register native sort::native;

// # Union-find
// The root of `x`. Each town on the way gets the parent of its parent, so the next way is shorter.
// `left` ends the walk even if the parents go in a circle, which they never do.
fn root(k: Nat, parents: &mut Buffer(u32, k), n, x: u64, fits: n.toNat() <= k) → u64 {
    let mut at = x;
    let mut left = n;
    while 0 < left && at < n decreases left.toNat() {
        let up = parents[at].resize(64);
        if up < n && up != at {
            parents[at] := parents[up];
            at := up;
            left := left - 1;
        } else {
            left := 0;
        }
    }
    at
}

fn root::native → Native(root) { by read }

register native root::native;

// # The algorithm
struct Road {
    cost: u32,
    a: u32,
    b: u32,
}

// The places of the roads to keep are in front in the list, and the number says how many they are.
fn kruskal(roads: List<Road>, parents: List<u32>, keys: List<u64>, m, n: u64,
    roads_fit: m.toNat() <= len(roads), parents_fit: n.toNat() <= len(parents), keys_fit: m.toNat() <= len(keys)) → Pair<u64, List<u64>>
{
    let mut parents = Buffer::mk(parents, parents_fit);
    let mut keys = Buffer::mk(keys, keys_fit);
    for i in m {
        keys[i] := roads[i].cost.resize(64) << 32 | i;
    }
    sort(m.toNat(), &mut keys, m, by omega);
    for i in n {
        parents[i] := i.resize(32);
    }
    let mut count = 0;
    for i in m {
        let road = keys[i] & 0xffffffff;
        if road < m {
            let x = root(n.toNat(), &mut parents, n, roads[road].a.resize(64), by omega);
            let y = root(n.toNat(), &mut parents, n, roads[road].b.resize(64), by omega);
            if x < n && y < n && x != y && count < m {
                parents[x] := y.resize(32);
                keys[count] := road;
                count := count + 1;
            }
        }
    }
    (count, keys.items)
}

// The same with a list for each field, and with the number in the word after the last key.
fn kruskal_lists(cost, a, b, parents: List<u32>, keys: List<u64>, m, n: u64,
    cost_fits: m.toNat() <= len(cost), a_fits: m.toNat() <= len(a), b_fits: m.toNat() <= len(b), parents_fit: n.toNat() <= len(parents), keys_fit: m.toNat() < len(keys)) → List<u64>
{
    let mut parents = Buffer::mk(parents, parents_fit);
    let mut keys: Buffer(u64, Succ(m.toNat())) = Buffer::mk(keys, keys_fit);
    for i in m {
        keys[i] := cost[i].resize(64) << 32 | i;
    }
    sort(Succ(m.toNat()), &mut keys, m, by omega);
    for i in n {
        parents[i] := i.resize(32);
    }
    let mut count = 0;
    for i in m {
        let road = keys[i] & 0xffffffff;
        if road < m {
            let x = root(n.toNat(), &mut parents, n, a[road].resize(64), by omega);
            let y = root(n.toNat(), &mut parents, n, b[road].resize(64), by omega);
            if x < n && y < n && x != y && count < m {
                parents[x] := y.resize(32);
                keys[count] := road;
                count := count + 1;
            }
        }
    }
    keys[m] := count;
    keys.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* Let the word at `i` sink below the larger ones, among the first `m`. */
static void sink(uint64_t *xs, size_t i, size_t m) {
    while (2 * i + 1 < m) {
        size_t k = 2 * i + 1;
        if (k + 1 < m && xs[k] < xs[k + 1]) k++;
        uint64_t x = xs[i];
        if (x >= xs[k]) return;
        xs[i] = xs[k];
        xs[k] = x;
        i = k;
    }
}

static void sort(uint64_t *xs, size_t n) {
    for (size_t i = n >> 1; i > 0;) sink(xs, --i, n);
    for (size_t m = n; m > 1;) {
        m--;
        uint64_t x = xs[0];
        xs[0] = xs[m];
        xs[m] = x;
        sink(xs, 0, m);
    }
}

static uint32_t root(uint32_t *parents, uint32_t x) {
    while (parents[x] != x) {
        uint32_t up = parents[x];
        parents[x] = parents[up];
        x = up;
    }
    return x;
}

size_t kruskal(const uint32_t *restrict cost, const uint32_t *restrict a, const uint32_t *restrict b, uint32_t *restrict parents, uint64_t *restrict keys, size_t m, size_t n) {
    for (size_t i = 0; i < m; i++) keys[i] = (uint64_t)cost[i] << 32 | i;
    sort(keys, m);
    for (size_t i = 0; i < n; i++) parents[i] = i;
    size_t count = 0;
    for (size_t i = 0; i < m; i++) {
        uint32_t road = keys[i], x = root(parents, a[road]), y = root(parents, b[road]);
        if (x != y) {
            parents[x] = y;
            keys[count++] = road;
        }
    }
    return count;
}
```

## Machine code

In front of each instruction is how often it runs for one road. A dot stands for a few times in all, and nothing for never.

```
Heather                                        gcc -O2
L1:                                                   ·  push r15
    1.50  lea rax,[rcx-0x2]                           ·  push r14
    1.50  movabs r8,0x7fffffffffffffff                ·  mov r14,r9
    1.50  cmp rdx,r8                                  ·  push r13
    1.50  ja L8                                       ·  mov r13,r8
L2:                                                   ·  push r12
    7.99  cmp rcx,0x2                                 ·  mov r12,rcx
    7.99  jb L7                                       ·  push rbp
    7.99  mov r8,rdx                                  ·  mov rbp,rdx
    7.99  shl r8,1                                    ·  push rbx
    7.99  cmp r8,rax                                  ·  mov rbx,rsi
    7.99  ja L6                                       ·  test r9,r9
    6.50  lea r9,[r8+0x1]                             ·  je L15
    6.50  add r8,0x2                                  ·  xor edx,edx
    6.50  cmp r8,rcx                                  ·  nop DWORD PTR [rax+0x0]
    6.50  jae L3                               L1:
    6.46  mov r10,QWORD PTR [rdi+r9*8]             1.00  mov eax,DWORD PTR [rdi+rdx*4]
    6.46  mov r11,QWORD PTR [rdi+r8*8]             1.00  shl rax,0x20
    6.46  cmp r10,r11                              1.00  or rax,rdx
    6.46  jb L4                                    1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    3.40  mov r8,r9                                1.00  add rdx,0x1
    3.40  jmp L4                                   1.00  cmp r14,rdx
L3:                                                1.00  jne L1
    0.03  mov r8,r9                                   ·  mov r15,r14
L4:                                                   ·  shr r15,1
    6.50  mov r9,QWORD PTR [rdi+rdx*8]                ·  je L4
    6.50  mov r10,QWORD PTR [rdi+r8*8]                ·  nop DWORD PTR [rax+rax*1+0x0]
    6.50  cmp r9,r10                           L2:
    6.50  jae L5                                   0.50  sub r15,0x1
    6.11  mov QWORD PTR [rdi+rdx*8],r10            0.50  mov rdi,r13
    6.11  mov QWORD PTR [rdi+r8*8],r9              0.50  mov rsi,r15
    6.11  mov rdx,r8                               0.50  call <sink>
    6.11  movabs r8,0x7fffffffffffffff             0.50  test r15,r15
    6.11  cmp rdx,r8                               0.50  jne L2
    6.11  jbe L2                                      ·  nop DWORD PTR [rax+0x0]
          jmp L8                               L3:
L5:                                                1.00  sub rdx,0x1
    0.39  mov rdx,rcx                              1.00  mov rax,QWORD PTR [r13+0x0]
    0.39  movabs r8,0x7fffffffffffffff             1.00  xor esi,esi
    0.39  cmp rdx,r8                               1.00  mov rdi,r13
    0.39  jbe L2                                   1.00  mov rcx,QWORD PTR [r13+rdx*8+0x0]
          jmp L8                                   1.00  mov QWORD PTR [r13+0x0],rcx
L6:                                                1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    1.49  mov rax,rdi                              1.00  call <sink>
    1.49  mov rdx,rsi                              1.00  cmp rdx,0x1
    1.49  jmp L9                                   1.00  jne L3
L7:                                            L4:
       ·  mov rax,rdi                                 ·  cmp QWORD PTR [rsp+0x38],0x0
       ·  mov rdx,rsi                                 ·  je L8
       ·  jmp L9                               L5:
L8:                                                   ·  mov rax,QWORD PTR [rsp+0x38]
          mov rax,rdi                                 ·  mov DWORD PTR [r12],0x0
          mov rdx,rsi                                 ·  sub rax,0x1
L9:                                                   ·  and eax,0x1
    1.50  ret                                         ·  mov rdx,rax
          int3                                        ·  mov eax,0x1
          int3                                        ·  cmp rax,QWORD PTR [rsp+0x38]
          int3                                        ·  jae L7
          int3                                        ·  test rdx,rdx
          int3                                        ·  je L6
          int3                                           mov DWORD PTR [r12+rax*4],0x1
          int3                                           mov eax,0x2
          int3                                           cmp rax,QWORD PTR [rsp+0x38]
          int3                                           jae L7
          int3                                           nop WORD PTR [rax+rax*1+0x0]
          int3                                 L6:
          int3                                     0.12  lea rdx,[rax+0x1]
          int3                                     0.12  mov DWORD PTR [r12+rax*4],eax
          int3                                     0.12  add rax,0x2
          int3                                     0.12  mov DWORD PTR [r12+rdx*4],edx
          int3                                     0.12  cmp rax,QWORD PTR [rsp+0x38]
          int3                                     0.12  jb L6
          int3                                 L7:
          int3                                        ·  test r14,r14
          int3                                        ·  je L16
          int3                                 L8:
          int3                                        ·  mov r8,r13
          int3                                        ·  lea r11,[r13+r14*8+0x0]
          int3                                        ·  xor r10d,r10d
          int3                                        ·  nop DWORD PTR [rax+rax*1+0x0]
          int3                                 L9:
          int3                                     1.00  mov r9d,DWORD PTR [r8]
          int3                                     1.00  mov eax,DWORD PTR [rbx+r9*4]
          int3                                     1.00  lea rdx,[r12+rax*4]
          int3                                     1.00  mov rdi,rax
          int3                                     1.00  mov eax,DWORD PTR [rdx]
          int3                                     1.00  cmp edi,eax
          int3                                     1.00  je L11
          int3                                     0.82  nop DWORD PTR [rax+0x0]
          int3                                 L10:
          int3                                     1.29  mov rcx,rdx
          int3                                     1.29  mov edx,eax
          int3                                     1.29  mov edi,eax
          int3                                     1.29  lea rdx,[r12+rdx*4]
          int3                                     1.29  mov eax,DWORD PTR [rdx]
          int3                                     1.29  mov DWORD PTR [rcx],eax
          int3                                     1.29  cmp eax,edi
L10:                                               1.29  jne L10
    2.00  mov rax,rdx                          L11:
    2.00  cmp rdx,0x0                              1.00  mov eax,DWORD PTR [rbp+r9*4+0x0]
    2.00  je L14                                   1.00  lea rcx,[r12+rax*4]
L11:                                               1.00  mov rsi,rax
    4.51  cmp rcx,rax                              1.00  mov eax,DWORD PTR [rcx]
    4.51  jae L15                                  1.00  cmp esi,eax
    4.51  mov r8d,DWORD PTR [rdi+rcx*4]            1.00  je L13
    4.51  cmp r8,rax                               0.83  nop DWORD PTR [rax]
    4.51  jae L13                              L12:
    4.51  cmp r8,rcx                               1.22  mov r14,rcx
    4.51  jne L12                                  1.22  mov ecx,eax
    2.00  mov edx,0x0                              1.22  mov esi,eax
    2.00  cmp rdx,0x0                              1.22  lea rcx,[r12+rcx*4]
    2.00  je L14                                   1.22  mov eax,DWORD PTR [rcx]
          jmp L11                                  1.22  mov DWORD PTR [r14],eax
L12:                                               1.22  cmp eax,esi
    2.51  mov r9d,DWORD PTR [rdi+r8*4]             1.22  jne L12
    2.51  mov DWORD PTR [rdi+rcx*4],r9d        L13:
    2.51  sub rdx,0x1                              1.00  cmp esi,edi
    2.51  mov rcx,r8                               1.00  je L14
    2.51  cmp rdx,0x0                              0.25  mov DWORD PTR [rdx],esi
    2.51  je L14                                   0.25  mov QWORD PTR [r13+r10*8+0x0],r9
    2.51  jmp L11                                  0.25  add r10,0x1
L13:                                           L14:
          mov edx,0x0                              1.00  add r8,0x8
          cmp rdx,0x0                              1.00  cmp r11,r8
          jne L11                                  1.00  jne L9
L14:                                                  ·  pop rbx
    2.00  mov rax,rcx                                 ·  mov rax,r10
    2.00  mov rdx,rdi                                 ·  pop rbp
    2.00  mov rcx,rsi                                 ·  pop r12
    2.00  jmp L16                                     ·  pop r13
L15:                                                  ·  pop r14
          mov rax,rcx                                 ·  pop r15
          mov rdx,rdi                                 ·  ret
          mov rcx,rsi                          L15:
L16:                                                     cmp QWORD PTR [rsp+0x38],0x0
    2.00  ret                                            jne L5
L17:                                           L16:
       ·  mov rax,QWORD PTR [rsp+0x38]                   xor r10d,r10d
       ·  mov r10d,0x0                                   pop rbx
       ·  cmp rax,QWORD PTR [rsp+0x18]                   pop rbp
       ·  setbe r10b                                     mov rax,r10
       ·  mov r11,QWORD PTR [rsp+0x30]                   pop r12
       ·  mov eax,0x0                                    pop r13
       ·  cmp r11,QWORD PTR [rsp+0x28]                   pop r14
       ·  setb al                                        pop r15
       ·  and r10d,eax                                   ret
       ·  mov eax,0x0                                    nop
       ·  cmp r11,r9                             149.35  in sink
       ·  setbe al
       ·  and eax,r10d
       ·  mov r10d,0x0
       ·  cmp r11,rcx
       ·  setbe r10b
       ·  and r10d,eax
       ·  mov eax,0x0
       ·  cmp r11,rsi
       ·  setbe al
       ·  and eax,r10d
       ·  ret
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
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L18:
       ·  sub rsp,0x20
       ·  mov rax,rdx
       ·  shr rax,1
       ·  mov QWORD PTR [rsp],r12
       ·  mov QWORD PTR [rsp+0x8],r13
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov QWORD PTR [rsp+0x18],r15
       ·  mov r12,rax
       ·  mov r13,rdx
       ·  cmp r12,0x0
       ·  je L20
L19:
    0.50  sub r12,0x1
    0.50  mov rdx,r12
    0.50  mov rcx,r13
    0.50  call L1
    0.50  mov rdi,rax
    0.50  mov rsi,rdx
    0.50  cmp r12,0x0
    0.50  jne L19
L20:
       ·  cmp r13,0x1
       ·  jbe L22
L21:
    1.00  mov rax,QWORD PTR [rdi+r12*8]
    1.00  sub r13,0x1
    1.00  mov rcx,QWORD PTR [rdi+r13*8]
    1.00  mov QWORD PTR [rdi+r12*8],rcx
    1.00  mov QWORD PTR [rdi+r13*8],rax
    1.00  mov rdx,r12
    1.00  mov rcx,r13
    1.00  call L1
    1.00  mov rdi,rax
    1.00  mov rsi,rdx
    1.00  cmp r13,0x1
    1.00  ja L21
L22:
       ·  mov r12,QWORD PTR [rsp]
       ·  mov r13,QWORD PTR [rsp+0x8]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x18]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x20
       ·  ret
          int3
          int3
          int3
          int3
L23:
       ·  sub rsp,0x50
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  mov QWORD PTR [rsp+0x8],r8
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x78]
       ·  mov rcx,QWORD PTR [rsp+0x68]
       ·  mov rdx,QWORD PTR [rsp+0x70]
       ·  cmp rax,r15
       ·  jae L25
L24:
    1.00  mov esi,DWORD PTR [rdi+rax*4]
    1.00  shl rsi,0x20
    1.00  or rsi,rax
    1.00  mov QWORD PTR [rcx+rax*8],rsi
    1.00  add rax,0x1
    1.00  cmp rax,r15
    1.00  jb L24
L25:
       ·  mov rdi,rcx
       ·  mov rsi,rdx
       ·  mov rdx,r15
       ·  call L18
       ·  mov rcx,rdx
       ·  mov edx,0x0
       ·  mov QWORD PTR [rsp+0x18],rax
       ·  mov QWORD PTR [rsp+0x20],r13
       ·  mov QWORD PTR [rsp+0x28],r14
       ·  mov QWORD PTR [rsp+0x30],rcx
       ·  mov r13,QWORD PTR [rsp+0x80]
       ·  mov rax,QWORD PTR [rsp+0x58]
       ·  mov rcx,QWORD PTR [rsp+0x60]
       ·  cmp rdx,r13
       ·  jae L27
L26:
    0.25  mov DWORD PTR [rax+rdx*4],edx
    0.25  add rdx,0x1
    0.25  cmp rdx,r13
    0.25  jb L26
L27:
       ·  mov edx,0x0
       ·  mov esi,0x0
       ·  mov QWORD PTR [rsp+0x38],r13
       ·  mov QWORD PTR [rsp+0x40],r12
       ·  mov rdx,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp+0x48],rdx
       ·  mov rdx,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x8],rdx
       ·  mov QWORD PTR [rsp],r15
       ·  mov r12,rsi
       ·  mov r13,QWORD PTR [rsp+0x30]
       ·  mov QWORD PTR [rsp+0x30],rbp
       ·  mov rbp,QWORD PTR [rsp+0x18]
       ·  mov QWORD PTR [rsp+0x18],rbx
       ·  mov rbx,rsi
       ·  cmp rbx,QWORD PTR [rsp]
       ·  jae L34
L28:
    1.00  mov rdx,QWORD PTR [rbp+rbx*8+0x0]
    1.00  mov esi,0xffffffff
    1.00  and rdx,rsi
    1.00  cmp rdx,QWORD PTR [rsp]
    1.00  jae L33
    1.00  mov rsi,QWORD PTR [rsp+0x8]
    1.00  mov esi,DWORD PTR [rsi+rdx*4]
    1.00  mov rdi,rax
    1.00  mov r14,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x38]
    1.00  mov rax,rsi
    1.00  mov rsi,rcx
    1.00  mov rcx,rax
    1.00  call L10
    1.00  mov rsi,rax
    1.00  mov rax,rdx
    1.00  mov rdx,r14
    1.00  mov rdi,QWORD PTR [rsp+0x48]
    1.00  mov edi,DWORD PTR [rdi+rdx*4]
    1.00  mov r14,rsi
    1.00  mov rsi,rcx
    1.00  mov rcx,rdi
    1.00  mov rdi,rax
    1.00  mov r15,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x38]
    1.00  call L10
    1.00  mov rsi,r14
    1.00  mov rdi,rcx
    1.00  mov rcx,rdx
    1.00  mov rdx,r15
    1.00  cmp rsi,QWORD PTR [rsp+0x38]
    1.00  jae L32
    1.00  cmp rax,QWORD PTR [rsp+0x38]
    1.00  jae L31
    1.00  cmp rsi,rax
    1.00  jne L29
    0.75  add rbx,0x1
    0.75  mov rax,rcx
    0.75  mov rcx,rdi
    0.75  cmp rbx,QWORD PTR [rsp]
    0.75  jb L28
       ·  jmp L34
L29:
    0.25  cmp r12,QWORD PTR [rsp]
    0.25  jae L30
    0.25  mov DWORD PTR [rcx+rsi*4],eax
    0.25  mov QWORD PTR [rbp+r12*8+0x0],rdx
    0.25  add rbx,0x1
    0.25  add r12,0x1
    0.25  mov rax,rcx
    0.25  mov rcx,rdi
    0.25  cmp rbx,QWORD PTR [rsp]
    0.25  jb L28
          jmp L34
L30:
          add rbx,0x1
          mov rax,rcx
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L28
          jmp L34
L31:
          add rbx,0x1
          mov rax,rcx
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L28
          jmp L34
L32:
          add rbx,0x1
          mov rax,rcx
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L28
          jmp L34
L33:
          add rbx,0x1
          cmp rbx,QWORD PTR [rsp]
          jb L28
L34:
       ·  mov rax,QWORD PTR [rsp]
       ·  mov QWORD PTR [rbp+rax*8+0x0],r12
       ·  mov rbx,QWORD PTR [rsp+0x18]
       ·  mov r12,QWORD PTR [rsp+0x40]
       ·  mov r14,QWORD PTR [rsp+0x28]
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  mov rax,rbp
       ·  mov rbp,QWORD PTR [rsp+0x30]
       ·  mov rdx,r13
       ·  mov r13,QWORD PTR [rsp+0x20]
       ·  add rsp,0x50
       ·  ret
L35:
       ·  sub rsp,0x48
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L36
          mov QWORD PTR [rsp],rcx
          mov QWORD PTR [rsp+0x8],r8
          mov QWORD PTR [rsp+0x10],r9
          mov rax,QWORD PTR [rsp+0x58]
          mov QWORD PTR [rsp+0x18],rax
          mov r10,QWORD PTR [rsp+0x60]
          mov QWORD PTR [rsp+0x20],r10
          mov r11,QWORD PTR [rsp+0x68]
          mov QWORD PTR [rsp+0x28],r11
          mov rax,QWORD PTR [rsp+0x70]
          mov QWORD PTR [rsp+0x30],rax
          mov rax,rdi
          mov r10,rsi
          mov r11,rdx
          jmp L40
L36:
       ·  mov r10,QWORD PTR [rsp+0x60]
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L37
          mov QWORD PTR [rsp],rcx
          mov QWORD PTR [rsp+0x8],r8
          mov QWORD PTR [rsp+0x10],r9
          mov rax,QWORD PTR [rsp+0x58]
          mov QWORD PTR [rsp+0x18],rax
          mov r10,QWORD PTR [rsp+0x60]
          mov QWORD PTR [rsp+0x20],r10
          mov r11,QWORD PTR [rsp+0x68]
          mov QWORD PTR [rsp+0x28],r11
          mov rax,QWORD PTR [rsp+0x70]
          mov QWORD PTR [rsp+0x30],rax
          mov rax,rdi
          mov r10,rsi
          mov r11,rdx
          jmp L40
L37:
       ·  mov r11,QWORD PTR [rsp+0x58]
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L39
       ·  mov rax,rdi
       ·  sub rax,QWORD PTR [rsp+0x58]
       ·  cmp r10,rax
       ·  ja L38
       ·  mov QWORD PTR [rsp],rcx
       ·  mov QWORD PTR [rsp+0x8],r8
       ·  mov QWORD PTR [rsp+0x10],r9
       ·  mov rax,QWORD PTR [rsp+0x58]
       ·  mov QWORD PTR [rsp+0x18],rax
       ·  mov r10,QWORD PTR [rsp+0x60]
       ·  mov QWORD PTR [rsp+0x20],r10
       ·  mov r11,QWORD PTR [rsp+0x68]
       ·  mov QWORD PTR [rsp+0x28],r11
       ·  mov rax,QWORD PTR [rsp+0x70]
       ·  mov QWORD PTR [rsp+0x30],rax
       ·  mov rax,rdi
       ·  mov r10,rsi
       ·  mov r11,rdx
       ·  jmp L40
L38:
          mov eax,0x0
          jmp L56
L39:
          mov eax,0x0
          jmp L56
L40:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L44
       ·  mov QWORD PTR [rsp+0x38],r15
       ·  mov r15,QWORD PTR [rsp+0x70]
       ·  shl r15,0x3
       ·  cmp r15,0x0
       ·  jne L41
          mov r15,QWORD PTR [rsp+0x38]
          jmp L44
L41:
       ·  mov QWORD PTR [rsp+0x40],r8
       ·  mov r8,QWORD PTR [rsp+0x68]
       ·  sub r8,rdi
       ·  cmp rsi,r8
       ·  ja L43
       ·  sub rdi,QWORD PTR [rsp+0x68]
       ·  cmp r15,rdi
       ·  ja L42
       ·  mov r8,QWORD PTR [rsp+0x40]
       ·  mov r15,QWORD PTR [rsp+0x38]
       ·  jmp L44
L42:
          mov ecx,0x0
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x38]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L43:
          mov ecx,0x0
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x38]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L44:
       ·  mov rsi,rcx
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L47
       ·  mov rdi,QWORD PTR [rsp+0x60]
       ·  shl rdi,0x2
       ·  cmp rdi,0x0
       ·  je L47
       ·  mov QWORD PTR [rsp+0x38],r8
       ·  mov r8,QWORD PTR [rsp+0x58]
       ·  sub r8,rdx
       ·  cmp rsi,r8
       ·  ja L46
       ·  mov rsi,rdx
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rdi,rsi
       ·  ja L45
       ·  mov r8,QWORD PTR [rsp+0x38]
       ·  jmp L47
L45:
          mov ecx,0x0
          cmp rdi,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L46:
          mov ecx,0x0
          cmp rdi,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L47:
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L49
       ·  mov rsi,QWORD PTR [rsp+0x70]
       ·  shl rsi,0x3
       ·  cmp rsi,0x0
       ·  je L49
       ·  mov rdi,QWORD PTR [rsp+0x68]
       ·  sub rdi,rdx
       ·  cmp rcx,rdi
       ·  ja L48
       ·  sub rdx,QWORD PTR [rsp+0x68]
       ·  cmp rsi,rdx
       ·  jbe L49
          mov ecx,0x0
          cmp rsi,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L48:
          mov ecx,0x0
          cmp rsi,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L49:
       ·  mov rcx,r9
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L51
       ·  mov rdx,QWORD PTR [rsp+0x60]
       ·  shl rdx,0x2
       ·  cmp rdx,0x0
       ·  je L51
       ·  mov rsi,QWORD PTR [rsp+0x58]
       ·  sub rsi,r8
       ·  cmp rcx,rsi
       ·  ja L50
       ·  mov rcx,r8
       ·  sub rcx,QWORD PTR [rsp+0x58]
       ·  cmp rdx,rcx
       ·  jbe L51
          mov ecx,0x0
          cmp rdx,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L50:
          mov ecx,0x0
          cmp rdx,0x0
          sete cl
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L51:
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L53
       ·  mov rcx,QWORD PTR [rsp+0x70]
       ·  shl rcx,0x3
       ·  cmp rcx,0x0
       ·  je L53
       ·  mov rdx,QWORD PTR [rsp+0x68]
       ·  sub rdx,r8
       ·  cmp r9,rdx
       ·  ja L52
       ·  sub r8,QWORD PTR [rsp+0x68]
       ·  cmp rcx,r8
       ·  jbe L53
          mov edx,0x0
          cmp rcx,0x0
          sete dl
          mov rcx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rcx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rcx,QWORD PTR [rsp]
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rdx
          mov rdx,r11
          jmp L56
L52:
          mov edx,0x0
          cmp rcx,0x0
          sete dl
          mov rcx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rcx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rcx,QWORD PTR [rsp]
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rdx
          mov rdx,r11
          jmp L56
L53:
       ·  mov rcx,QWORD PTR [rsp+0x60]
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L55
       ·  mov rdx,QWORD PTR [rsp+0x70]
       ·  shl rdx,0x3
       ·  cmp rdx,0x0
       ·  je L55
       ·  mov rsi,QWORD PTR [rsp+0x68]
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rcx,rsi
       ·  ja L54
       ·  mov rcx,QWORD PTR [rsp+0x58]
       ·  sub rcx,QWORD PTR [rsp+0x68]
       ·  cmp rdx,rcx
       ·  jbe L55
          mov ecx,0x0
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L54:
          mov ecx,0x0
          mov rdx,QWORD PTR [rsp+0x18]
          mov QWORD PTR [rsp+0x58],rdx
          mov rsi,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rsi
          mov rdi,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdi
          mov r8,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],r8
          mov rdi,rax
          mov rsi,r10
          mov rdx,r11
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,QWORD PTR [rsp]
          jmp L56
L55:
       ·  mov ecx,0x1
       ·  mov rdx,QWORD PTR [rsp+0x18]
       ·  mov QWORD PTR [rsp+0x58],rdx
       ·  mov rsi,QWORD PTR [rsp+0x20]
       ·  mov QWORD PTR [rsp+0x60],rsi
       ·  mov rdi,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x68],rdi
       ·  mov r8,QWORD PTR [rsp+0x30]
       ·  mov QWORD PTR [rsp+0x70],r8
       ·  mov rdi,rax
       ·  mov rsi,r10
       ·  mov rdx,r11
       ·  mov r8,QWORD PTR [rsp+0x8]
       ·  mov r9,QWORD PTR [rsp+0x10]
       ·  mov rax,rcx
       ·  mov rcx,QWORD PTR [rsp]
L56:
       ·  add rsp,0x48
       ·  ret
a call starts here:
       ·  call L35
       ·  cmp eax,0x0
       ·  jne L57
          ud2
L57:
       ·  call L17
       ·  cmp eax,0x0
       ·  jne L23
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 321.14 for this machine code.
