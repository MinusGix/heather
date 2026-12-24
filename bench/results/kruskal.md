# kruskal: a whole algorithm: a sort, a union-find, and a buffer that nobody gets back

2026-12-24 16:25 UTC, commit f5219e863 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc within the noise, with 140 instructions more for a road. The heap has the most, 197 of the 350, and tests `2 * i + 1 < m` in three parts, as in heapsort. The walks to the root have 71, with two tests for places and one that ends the walk, which C does without. 30 of the 64 in the loop save words around its two calls. The first form is a list of roads, which the reader can't take yet, and gives back three words, and C can receive two.

Cycles for one road: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 242.99 (261.31) | 224.40 (226.67) | 219.45 (271.76) | 203.47 (211.54) |
| 32,768 | 369.42 (371.39) | 343.19 (348.97) | 347.87 (428.25) | 312.93 (394.66) |
| 1,048,576 | 1018.47 (1089.40) | 787.14 (974.25) | 771.32 (987.60) | 774.92 (1148.13) |
| instructions | 350.11 | 210.73 | 196.91 | 186.11 |
| bytes of code | 3067 | 415 | 1166 | 911 |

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
fn sink_native → Native(sink) { by read }

register native sink_native;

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

fn sort_native → Native(sort) { by read }

register native sort_native;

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

fn root_native → Native(root) { by read }

register native root_native;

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
    1.50  sub rsp,0x8                                 ·  push r14
    1.50  lea rax,[rcx-0x2]                           ·  mov r14,r9
    1.50  mov QWORD PTR [rsp],r15                     ·  push r13
    1.50  movabs r8,0x7fffffffffffffff                ·  mov r13,r8
    1.50  cmp rdx,r8                                  ·  push r12
    1.50  ja L8                                       ·  mov r12,rcx
L2:                                                   ·  push rbp
    7.99  mov r8d,0x2                                 ·  mov rbp,rdx
    7.99  cmp r8,rcx                                  ·  push rbx
    7.99  ja L7                                       ·  mov rbx,rsi
    7.99  mov r8,rdx                                  ·  test r9,r9
    7.99  shl r8,1                                    ·  je L15
    7.99  cmp r8,rax                                  ·  xor edx,edx
    7.99  ja L6                                       ·  nop DWORD PTR [rax+0x0]
    6.50  lea r9,[r8+0x1]                      L1:
    6.50  add r8,0x2                               1.00  mov eax,DWORD PTR [rdi+rdx*4]
    6.50  cmp r8,rcx                               1.00  shl rax,0x20
    6.50  jae L3                                   1.00  or rax,rdx
    6.46  mov r10,QWORD PTR [rdi+r9*8]             1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    6.46  mov r11,QWORD PTR [rdi+r8*8]             1.00  add rdx,0x1
    6.46  cmp r10,r11                              1.00  cmp r14,rdx
    6.46  jb L4                                    1.00  jne L1
    3.40  mov r8,r9                                   ·  mov r15,r14
    3.40  jmp L4                                      ·  shr r15,1
L3:                                                   ·  je L4
    0.03  mov r8,r9                                   ·  nop DWORD PTR [rax+rax*1+0x0]
L4:                                            L2:
    6.50  mov r9,QWORD PTR [rdi+rdx*8]             0.50  sub r15,0x1
    6.50  mov r10,QWORD PTR [rdi+r8*8]             0.50  mov rdi,r13
    6.50  cmp r9,r10                               0.50  mov rsi,r15
    6.50  jae L5                                   0.50  call <sink>
    6.11  mov QWORD PTR [rdi+rdx*8],r10            0.50  test r15,r15
    6.11  mov QWORD PTR [rdi+r8*8],r9              0.50  jne L2
    6.11  mov rdx,r8                                  ·  nop DWORD PTR [rax+0x0]
    6.11  movabs r8,0x7fffffffffffffff         L3:
    6.11  cmp rdx,r8                               1.00  sub rdx,0x1
    6.11  jbe L2                                   1.00  mov rax,QWORD PTR [r13+0x0]
          jmp L8                                   1.00  xor esi,esi
L5:                                                1.00  mov rdi,r13
    0.39  mov rdx,rcx                              1.00  mov rcx,QWORD PTR [r13+rdx*8+0x0]
    0.39  movabs r8,0x7fffffffffffffff             1.00  mov QWORD PTR [r13+0x0],rcx
    0.39  cmp rdx,r8                               1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    0.39  jbe L2                                   1.00  call <sink>
          jmp L8                                   1.00  cmp rdx,0x1
L6:                                                1.00  jne L3
    1.49  mov r15,QWORD PTR [rsp]              L4:
    1.49  mov rax,rdi                                 ·  cmp QWORD PTR [rsp+0x38],0x0
    1.49  mov rdx,rsi                                 ·  je L8
    1.49  jmp L9                               L5:
L7:                                                   ·  mov rax,QWORD PTR [rsp+0x38]
       ·  mov r15,QWORD PTR [rsp]                     ·  mov DWORD PTR [r12],0x0
       ·  mov rax,rdi                                 ·  sub rax,0x1
       ·  mov rdx,rsi                                 ·  and eax,0x1
       ·  jmp L9                                      ·  mov rdx,rax
L8:                                                   ·  mov eax,0x1
          mov r15,QWORD PTR [rsp]                     ·  cmp rax,QWORD PTR [rsp+0x38]
          mov rax,rdi                                 ·  jae L7
          mov rdx,rsi                                 ·  test rdx,rdx
L9:                                                   ·  je L6
    1.50  add rsp,0x8                                    mov DWORD PTR [r12+rax*4],0x1
    1.50  ret                                            mov eax,0x2
L10:                                                     cmp rax,QWORD PTR [rsp+0x38]
    2.00  mov rax,rdx                                    jae L7
    2.00  cmp rdx,0x0                                    nop WORD PTR [rax+rax*1+0x0]
    2.00  je L14                               L6:
L11:                                               0.12  lea rdx,[rax+0x1]
    4.51  cmp rcx,rax                              0.12  mov DWORD PTR [r12+rax*4],eax
    4.51  jae L15                                  0.12  add rax,0x2
    4.51  mov r8d,DWORD PTR [rdi+rcx*4]            0.12  mov DWORD PTR [r12+rdx*4],edx
    4.51  cmp r8,rax                               0.12  cmp rax,QWORD PTR [rsp+0x38]
    4.51  jae L13                                  0.12  jb L6
    4.51  cmp r8,rcx                           L7:
    4.51  jne L12                                     ·  test r14,r14
    2.00  mov edx,0x0                                 ·  je L16
    2.00  cmp rdx,0x0                          L8:
    2.00  je L14                                      ·  mov r8,r13
          jmp L11                                     ·  lea r11,[r13+r14*8+0x0]
L12:                                                  ·  xor r10d,r10d
    2.51  mov r9d,DWORD PTR [rdi+r8*4]                ·  nop DWORD PTR [rax+rax*1+0x0]
    2.51  mov DWORD PTR [rdi+rcx*4],r9d        L9:
    2.51  sub rdx,0x1                              1.00  mov r9d,DWORD PTR [r8]
    2.51  mov rcx,r8                               1.00  mov eax,DWORD PTR [rbx+r9*4]
    2.51  cmp rdx,0x0                              1.00  lea rdx,[r12+rax*4]
    2.51  je L14                                   1.00  mov rdi,rax
    2.51  jmp L11                                  1.00  mov eax,DWORD PTR [rdx]
L13:                                               1.00  cmp edi,eax
          mov edx,0x0                              1.00  je L11
          cmp rdx,0x0                              0.82  nop DWORD PTR [rax+0x0]
          jne L11                              L10:
L14:                                               1.29  mov rcx,rdx
    2.00  mov rax,rcx                              1.29  mov edx,eax
    2.00  mov rdx,rdi                              1.29  mov edi,eax
    2.00  mov rcx,rsi                              1.29  lea rdx,[r12+rdx*4]
    2.00  jmp L16                                  1.29  mov eax,DWORD PTR [rdx]
L15:                                               1.29  mov DWORD PTR [rcx],eax
          mov rax,rcx                              1.29  cmp eax,edi
          mov rdx,rdi                              1.29  jne L10
          mov rcx,rsi                          L11:
L16:                                               1.00  mov eax,DWORD PTR [rbp+r9*4+0x0]
    2.00  ret                                      1.00  lea rcx,[r12+rax*4]
L17:                                               1.00  mov rsi,rax
       ·  mov rax,QWORD PTR [rsp+0x38]             1.00  mov eax,DWORD PTR [rcx]
       ·  mov r10d,0x0                             1.00  cmp esi,eax
       ·  cmp rax,QWORD PTR [rsp+0x18]             1.00  je L13
       ·  setbe r10b                               0.83  nop DWORD PTR [rax]
       ·  mov rax,QWORD PTR [rsp+0x30]         L12:
       ·  mov r11d,0x0                             1.22  mov r14,rcx
       ·  cmp rax,QWORD PTR [rsp+0x28]             1.22  mov ecx,eax
       ·  setb r11b                                1.22  mov esi,eax
       ·  and r10d,r11d                            1.22  lea rcx,[r12+rcx*4]
       ·  mov r11d,0x0                             1.22  mov eax,DWORD PTR [rcx]
       ·  cmp rax,r9                               1.22  mov DWORD PTR [r14],eax
       ·  setbe r11b                               1.22  cmp eax,esi
       ·  and r11d,r10d                            1.22  jne L12
       ·  mov r10d,0x0                         L13:
       ·  cmp rax,rcx                              1.00  cmp esi,edi
       ·  setbe r10b                               1.00  je L14
       ·  and r10d,r11d                            0.25  mov DWORD PTR [rdx],esi
       ·  mov r11d,0x0                             0.25  mov QWORD PTR [r13+r10*8+0x0],r9
       ·  cmp rax,rsi                              0.25  add r10,0x1
       ·  setbe r11b                           L14:
       ·  and r11d,r10d                            1.00  add r8,0x8
       ·  mov rax,r11                              1.00  cmp r11,r8
       ·  ret                                      1.00  jne L9
L18:                                                  ·  pop rbx
       ·  sub rsp,0x20                                ·  mov rax,r10
       ·  mov rax,rdx                                 ·  pop rbp
       ·  shr rax,1                                   ·  pop r12
       ·  mov QWORD PTR [rsp],r12                     ·  pop r13
       ·  mov QWORD PTR [rsp+0x8],r13                 ·  pop r14
       ·  mov QWORD PTR [rsp+0x10],r14                ·  pop r15
       ·  mov QWORD PTR [rsp+0x18],r15                ·  ret
       ·  mov r12,rax                          L15:
       ·  mov r13,rdx                                    cmp QWORD PTR [rsp+0x38],0x0
       ·  cmp r12,0x0                                    jne L5
       ·  je L20                               L16:
L19:                                                     xor r10d,r10d
    0.50  sub r12,0x1                                    pop rbx
    0.50  mov rdx,r12                                    pop rbp
    0.50  mov rcx,r13                                    mov rax,r10
    0.50  call L1                                        pop r12
    0.50  mov rdi,rax                                    pop r13
    0.50  mov rsi,rdx                                    pop r14
    0.50  cmp r12,0x0                                    pop r15
    0.50  jne L19                                        ret
L20:                                                     nop
       ·  mov eax,0x1                            149.35  in sink
       ·  cmp rax,r13
       ·  jae L22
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
    1.00  mov eax,0x1
    1.00  cmp rax,r13
    1.00  jb L21
L22:
       ·  mov r12,QWORD PTR [rsp]
       ·  mov r13,QWORD PTR [rsp+0x8]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x18]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x20
       ·  ret
L23:
       ·  sub rsp,0x58
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rbx
       ·  mov QWORD PTR [rsp+0x8],rbp
       ·  mov QWORD PTR [rsp+0x10],r12
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov QWORD PTR [rsp+0x20],r14
       ·  mov QWORD PTR [rsp+0x28],r15
       ·  mov rbx,QWORD PTR [rsp+0x80]
       ·  mov rcx,QWORD PTR [rsp+0x70]
       ·  mov rbp,QWORD PTR [rsp+0x88]
       ·  mov r12,QWORD PTR [rsp+0x60]
       ·  mov r13,rdx
       ·  mov rdx,QWORD PTR [rsp+0x78]
       ·  mov r14,QWORD PTR [rsp+0x68]
       ·  mov r15,r8
       ·  cmp rax,rbx
       ·  jae L25
L24:
    1.00  mov esi,DWORD PTR [rdi+rax*4]
    1.00  shl rsi,0x20
    1.00  or rsi,rax
    1.00  mov QWORD PTR [rcx+rax*8],rsi
    1.00  add rax,0x1
    1.00  cmp rax,rbx
    1.00  jb L24
L25:
       ·  mov rdi,rcx
       ·  mov rsi,rdx
       ·  mov rdx,rbx
       ·  call L18
       ·  mov rcx,rdx
       ·  mov edx,0x0
       ·  cmp rdx,rbp
       ·  jae L27
L26:
    0.25  mov DWORD PTR [r12+rdx*4],edx
    0.25  add rdx,0x1
    0.25  cmp rdx,rbp
    0.25  jb L26
L27:
       ·  mov edx,0x0
       ·  mov esi,0x0
       ·  mov rdx,r15
       ·  mov r15,rsi
       ·  mov rsi,rcx
       ·  mov rcx,rbp
       ·  mov rbp,rbx
       ·  mov rbx,r15
       ·  mov rdi,r13
       ·  mov r13,rax
       ·  mov rax,rdi
       ·  cmp rbx,rbp
       ·  jae L34
L28:
    1.00  mov rdi,QWORD PTR [r13+rbx*8+0x0]
    1.00  mov r8d,0xffffffff
    1.00  and rdi,r8
    1.00  cmp rdi,rbp
    1.00  jae L33
    1.00  mov r8d,DWORD PTR [rax+rdi*4]
    1.00  mov QWORD PTR [rsp+0x30],rdx
    1.00  mov QWORD PTR [rsp+0x38],rdi
    1.00  mov QWORD PTR [rsp+0x40],rcx
    1.00  mov QWORD PTR [rsp+0x48],rax
    1.00  mov QWORD PTR [rsp+0x50],rsi
    1.00  mov rdi,r12
    1.00  mov rsi,r14
    1.00  mov rdx,rcx
    1.00  mov rcx,r8
    1.00  call L10
    1.00  mov rdi,QWORD PTR [rsp+0x38]
    1.00  mov r8,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x30]
    1.00  mov r9,rcx
    1.00  mov rcx,QWORD PTR [rsp+0x40]
    1.00  mov r10,rax
    1.00  mov rax,QWORD PTR [rsp+0x48]
    1.00  mov rsi,QWORD PTR [rsp+0x50]
    1.00  mov r11d,DWORD PTR [rdx+rdi*4]
    1.00  mov QWORD PTR [rsp+0x30],rax
    1.00  mov QWORD PTR [rsp+0x38],rdx
    1.00  mov QWORD PTR [rsp+0x40],rdi
    1.00  mov QWORD PTR [rsp+0x48],rsi
    1.00  mov rdi,r8
    1.00  mov rsi,r9
    1.00  mov rdx,rcx
    1.00  mov rcx,r11
    1.00  mov r12,r10
    1.00  mov r14,rdx
    1.00  call L10
    1.00  mov r10,r12
    1.00  mov r8,rax
    1.00  mov rax,QWORD PTR [rsp+0x30]
    1.00  mov r12,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x38]
    1.00  mov rdi,QWORD PTR [rsp+0x40]
    1.00  mov rsi,QWORD PTR [rsp+0x48]
    1.00  mov r9,rcx
    1.00  mov rcx,r14
    1.00  mov r14,r9
    1.00  cmp r10,rcx
    1.00  jae L32
    1.00  cmp r8,rcx
    1.00  jae L31
    1.00  cmp r10,r8
    1.00  jne L29
    0.75  add rbx,0x1
    0.75  cmp rbx,rbp
    0.75  jb L28
       ·  jmp L34
L29:
    0.25  cmp r15,rbp
    0.25  jae L30
    0.25  mov DWORD PTR [r12+r10*4],r8d
    0.25  mov QWORD PTR [r13+r15*8+0x0],rdi
    0.25  add rbx,0x1
    0.25  add r15,0x1
    0.25  cmp rbx,rbp
    0.25  jb L28
          jmp L34
L30:
          add rbx,0x1
          cmp rbx,rbp
          jb L28
          jmp L34
L31:
          add rbx,0x1
          cmp rbx,rbp
          jb L28
          jmp L34
L32:
          add rbx,0x1
          cmp rbx,rbp
          jb L28
          jmp L34
L33:
          add rbx,0x1
          cmp rbx,rbp
          jb L28
L34:
       ·  mov QWORD PTR [r13+rbp*8+0x0],r15
       ·  mov rbx,QWORD PTR [rsp]
       ·  mov rbp,QWORD PTR [rsp+0x8]
       ·  mov r12,QWORD PTR [rsp+0x10]
       ·  mov r14,QWORD PTR [rsp+0x20]
       ·  mov r15,QWORD PTR [rsp+0x28]
       ·  mov rax,r13
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov rdx,rsi
       ·  add rsp,0x58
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
          mov rax,QWORD PTR [rsp+0x60]
          mov QWORD PTR [rsp+0x20],rax
          mov rax,QWORD PTR [rsp+0x68]
          mov QWORD PTR [rsp+0x28],rax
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
          mov rax,QWORD PTR [rsp+0x60]
          mov QWORD PTR [rsp+0x20],rax
          mov rax,QWORD PTR [rsp+0x68]
          mov QWORD PTR [rsp+0x28],rax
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
       ·  mov rax,QWORD PTR [rsp+0x60]
       ·  mov QWORD PTR [rsp+0x20],rax
       ·  mov rax,QWORD PTR [rsp+0x68]
       ·  mov QWORD PTR [rsp+0x28],rax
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rcx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rcx
          mov rcx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rcx
          mov rcx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rcx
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
          mov rcx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rcx
          mov rcx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rcx
          mov rcx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rcx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
          mov rdx,QWORD PTR [rsp+0x20]
          mov QWORD PTR [rsp+0x60],rdx
          mov rdx,QWORD PTR [rsp+0x28]
          mov QWORD PTR [rsp+0x68],rdx
          mov rdx,QWORD PTR [rsp+0x30]
          mov QWORD PTR [rsp+0x70],rdx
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
       ·  mov rdx,QWORD PTR [rsp+0x20]
       ·  mov QWORD PTR [rsp+0x60],rdx
       ·  mov rdx,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x68],rdx
       ·  mov rdx,QWORD PTR [rsp+0x30]
       ·  mov QWORD PTR [rsp+0x70],rdx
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
       ·  cld
       ·  call L35
       ·  cmp eax,0x0
       ·  jne L57
          ud2
L57:
       ·  call L17
       ·  cmp eax,0x0
       ·  jne L23
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 350.11 for this machine code.
