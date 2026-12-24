# kruskal: a whole algorithm: a sort, a union-find, and a buffer that nobody gets back

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc within the noise, with 140 instructions more for a road. The heap has the most, 197 of the 350, and tests `2 * i + 1 < m` in three parts, as in heapsort. The walks to the root have 71, with two tests for places and one that ends the walk, which C does without. 30 of the 64 in the loop save words around its two calls. The first form is a list of roads, which the reader can't take yet, and gives back three words, and C can receive two. **This was written for older machine code, with 350.11 instructions.**

Cycles for one road: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 238.64 (232.38–243.33) | 232.44 (223.37–234.92) | 223.84 (220.55–227.74) | 211.50 (201.18–228.62) |
| 32,768 | 370.24 (353.14–374.76) | 357.17 (351.70–361.04) | 353.17 (344.93–399.89) | 322.77 (315.91–329.26) |
| 1,048,576 | 868.27 (809.35–883.97) | 812.86 (741.68–1028.84) | 814.11 (729.68–870.50) | 679.05 (669.21–728.08) |
| instructions | 287.60 | 210.73 | 196.91 | 186.11 |
| bytes of code | 3201 | 415 | 1166 | 911 |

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
       ·  sub rsp,0x10                                ·  push r14
       ·  lea rax,[rdx-0x2]                           ·  mov r14,r9
       ·  mov rcx,rdx                                 ·  push r13
       ·  shr rcx,1                                   ·  mov r13,r8
       ·  mov QWORD PTR [rsp],r14                     ·  push r12
       ·  mov QWORD PTR [rsp+0x8],r15                 ·  mov r12,rcx
       ·  cmp rcx,0x0                                 ·  push rbp
       ·  je L10                                      ·  mov rbp,rdx
L2:                                                   ·  push rbx
    0.50  sub rcx,0x1                                 ·  mov rbx,rsi
    0.50  mov r8,rcx                                  ·  test r9,r9
    0.50  movabs r9,0x7fffffffffffffff                ·  je L15
    0.50  cmp rcx,r9                                  ·  xor edx,edx
    0.50  ja L9                                       ·  nop DWORD PTR [rax+0x0]
L3:                                            L1:
    1.42  cmp rdx,0x2                              1.00  mov eax,DWORD PTR [rdi+rdx*4]
    1.42  jb L8                                    1.00  shl rax,0x20
    1.42  mov r9,rcx                               1.00  or rax,rdx
    1.42  shl r9,1                                 1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    1.42  cmp r9,rax                               1.00  add rdx,0x1
    1.42  ja L7                                    1.00  cmp r14,rdx
    0.92  lea r10,[r9+0x1]                         1.00  jne L1
    0.92  add r9,0x2                                  ·  mov r15,r14
    0.92  cmp r9,rdx                                  ·  shr r15,1
    0.92  jae L4                                      ·  je L4
    0.91  mov r11,QWORD PTR [rdi+r10*8]               ·  nop DWORD PTR [rax+rax*1+0x0]
    0.91  mov r14,QWORD PTR [rdi+r9*8]         L2:
    0.91  cmp r11,r14                              0.50  sub r15,0x1
    0.91  jb L5                                    0.50  mov rdi,r13
    0.53  mov r9,r10                               0.50  mov rsi,r15
    0.53  jmp L5                                   0.50  call <sink>
L4:                                                0.50  test r15,r15
    0.01  mov r9,r10                               0.50  jne L2
L5:                                                   ·  nop DWORD PTR [rax+0x0]
    0.92  mov r10,QWORD PTR [rdi+rcx*8]        L3:
    0.92  mov r11,QWORD PTR [rdi+r9*8]             1.00  sub rdx,0x1
    0.92  cmp r10,r11                              1.00  mov rax,QWORD PTR [r13+0x0]
    0.92  jae L6                                   1.00  xor esi,esi
    0.68  mov QWORD PTR [rdi+rcx*8],r11            1.00  mov rdi,r13
    0.68  mov QWORD PTR [rdi+r9*8],r10             1.00  mov rcx,QWORD PTR [r13+rdx*8+0x0]
    0.68  mov rcx,r9                               1.00  mov QWORD PTR [r13+0x0],rcx
    0.68  movabs r9,0x7fffffffffffffff             1.00  mov QWORD PTR [r13+rdx*8+0x0],rax
    0.68  cmp rcx,r9                               1.00  call <sink>
    0.68  jbe L3                                   1.00  cmp rdx,0x1
          jmp L9                                   1.00  jne L3
L6:                                            L4:
    0.24  mov rcx,rdx                                 ·  cmp QWORD PTR [rsp+0x38],0x0
    0.24  movabs r9,0x7fffffffffffffff                ·  je L8
    0.24  cmp rcx,r9                           L5:
    0.24  jbe L3                                      ·  mov rax,QWORD PTR [rsp+0x38]
          jmp L9                                      ·  mov DWORD PTR [r12],0x0
L7:                                                   ·  sub rax,0x1
    0.50  mov rcx,r8                                  ·  and eax,0x1
    0.50  cmp rcx,0x0                                 ·  mov rdx,rax
    0.50  je L10                                      ·  mov eax,0x1
    0.50  jmp L2                                      ·  cmp rax,QWORD PTR [rsp+0x38]
L8:                                                   ·  jae L7
          mov rcx,r8                                  ·  test rdx,rdx
          cmp rcx,0x0                                 ·  je L6
          je L10                                         mov DWORD PTR [r12+rax*4],0x1
          jmp L2                                         mov eax,0x2
L9:                                                      cmp rax,QWORD PTR [rsp+0x38]
          mov rcx,r8                                     jae L7
          cmp rcx,0x0                                    nop WORD PTR [rax+rax*1+0x0]
          jne L2                               L6:
L10:                                               0.12  lea rdx,[rax+0x1]
       ·  cmp rdx,0x1                              0.12  mov DWORD PTR [r12+rax*4],eax
       ·  jbe L19                                  0.12  add rax,0x2
L11:                                               0.12  mov DWORD PTR [r12+rdx*4],edx
    1.00  mov rax,QWORD PTR [rdi+rcx*8]            0.12  cmp rax,QWORD PTR [rsp+0x38]
    1.00  lea r8,[rdx-0x1]                         0.12  jb L6
    1.00  mov r9,QWORD PTR [rdi+r8*8]          L7:
    1.00  mov QWORD PTR [rdi+rcx*8],r9                ·  test r14,r14
    1.00  mov QWORD PTR [rdi+r8*8],rax                ·  je L16
    1.00  lea rax,[rdx-0x3]                    L8:
    1.00  mov r9,rcx                                  ·  mov r8,r13
    1.00  movabs r10,0x7fffffffffffffff               ·  lea r11,[r13+r14*8+0x0]
    1.00  cmp rcx,r10                                 ·  xor r10d,r10d
    1.00  ja L18                                      ·  nop DWORD PTR [rax+rax*1+0x0]
L12:                                           L9:
    6.57  cmp rdx,0x2                              1.00  mov r9d,DWORD PTR [r8]
    6.57  je L16                                   1.00  mov eax,DWORD PTR [rbx+r9*4]
    6.57  mov r10,rcx                              1.00  lea rdx,[r12+rax*4]
    6.57  shl r10,1                                1.00  mov rdi,rax
    6.57  cmp r10,rax                              1.00  mov eax,DWORD PTR [rdx]
    6.57  ja L17                                   1.00  cmp edi,eax
    5.57  lea r11,[r10+0x1]                        1.00  je L11
    5.57  add r10,0x2                              0.82  nop DWORD PTR [rax+0x0]
    5.57  cmp r10,r8                           L10:
    5.57  jae L13                                  1.29  mov rcx,rdx
    5.55  mov r14,QWORD PTR [rdi+r11*8]            1.29  mov edx,eax
    5.55  mov r15,QWORD PTR [rdi+r10*8]            1.29  mov edi,eax
    5.55  cmp r14,r15                              1.29  lea rdx,[r12+rdx*4]
    5.55  jb L14                                   1.29  mov eax,DWORD PTR [rdx]
    2.87  mov r10,r11                              1.29  mov DWORD PTR [rcx],eax
    2.87  jmp L14                                  1.29  cmp eax,edi
L13:                                               1.29  jne L10
    0.02  mov r10,r11                          L11:
L14:                                               1.00  mov eax,DWORD PTR [rbp+r9*4+0x0]
    5.57  mov r11,QWORD PTR [rdi+rcx*8]            1.00  lea rcx,[r12+rax*4]
    5.57  mov r14,QWORD PTR [rdi+r10*8]            1.00  mov rsi,rax
    5.57  cmp r11,r14                              1.00  mov eax,DWORD PTR [rcx]
    5.57  jae L15                                  1.00  cmp esi,eax
    5.43  mov QWORD PTR [rdi+rcx*8],r14            1.00  je L13
    5.43  mov QWORD PTR [rdi+r10*8],r11            0.83  nop DWORD PTR [rax]
    5.43  mov rcx,r10                          L12:
    5.43  movabs r10,0x7fffffffffffffff            1.22  mov r14,rcx
    5.43  cmp rcx,r10                              1.22  mov ecx,eax
    5.43  jbe L12                                  1.22  mov esi,eax
          jmp L18                                  1.22  lea rcx,[r12+rcx*4]
L15:                                               1.22  mov eax,DWORD PTR [rcx]
    0.14  mov rcx,r8                               1.22  mov DWORD PTR [r14],eax
    0.14  movabs r10,0x7fffffffffffffff            1.22  cmp eax,esi
    0.14  cmp rcx,r10                              1.22  jne L12
    0.14  jbe L12                              L13:
          jmp L18                                  1.00  cmp esi,edi
L16:                                               1.00  je L14
       ·  mov rdx,r8                               0.25  mov DWORD PTR [rdx],esi
       ·  mov rcx,r9                               0.25  mov QWORD PTR [r13+r10*8+0x0],r9
       ·  cmp rdx,0x1                              0.25  add r10,0x1
       ·  ja L11                               L14:
       ·  jmp L19                                  1.00  add r8,0x8
L17:                                               1.00  cmp r11,r8
    0.99  mov rdx,r8                               1.00  jne L9
    0.99  mov rcx,r9                                  ·  pop rbx
    0.99  cmp rdx,0x1                                 ·  mov rax,r10
    0.99  ja L11                                      ·  pop rbp
          jmp L19                                     ·  pop r12
L18:                                                  ·  pop r13
          mov rdx,r8                                  ·  pop r14
          mov rcx,r9                                  ·  pop r15
          cmp rdx,0x1                                 ·  ret
          ja L11                               L15:
L19:                                                     cmp QWORD PTR [rsp+0x38],0x0
       ·  mov r14,QWORD PTR [rsp]                        jne L5
       ·  mov r15,QWORD PTR [rsp+0x8]          L16:
       ·  mov rax,rdi                                    xor r10d,r10d
       ·  mov rdx,rsi                                    pop rbx
       ·  add rsp,0x10                                   pop rbp
       ·  ret                                            mov rax,r10
L20:                                                     pop r12
       ·  mov rax,QWORD PTR [rsp+0x38]                   pop r13
       ·  mov r10d,0x0                                   pop r14
       ·  cmp rax,QWORD PTR [rsp+0x18]                   pop r15
       ·  setbe r10b                                     ret
       ·  mov r11,QWORD PTR [rsp+0x30]                   nop
       ·  mov eax,0x0                            149.35  in sink
       ·  cmp r11,QWORD PTR [rsp+0x28]
       ·  setb al
       ·  and r10d,eax
       ·  mov eax,0x0
       ·  cmp r11,r9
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
L21:
       ·  sub rsp,0x48
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  mov QWORD PTR [rsp+0x8],r8
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov QWORD PTR [rsp+0x18],r15
       ·  mov r14,QWORD PTR [rsp+0x70]
       ·  mov rcx,QWORD PTR [rsp+0x60]
       ·  mov rdx,QWORD PTR [rsp+0x68]
       ·  cmp rax,r14
       ·  jae L23
L22:
    1.00  mov esi,DWORD PTR [rdi+rax*4]
    1.00  shl rsi,0x20
    1.00  or rsi,rax
    1.00  mov QWORD PTR [rcx+rax*8],rsi
    1.00  add rax,0x1
    1.00  cmp rax,r14
    1.00  jb L22
L23:
       ·  mov rdi,rcx
       ·  mov rsi,rdx
       ·  mov rdx,r14
       ·  call L1
       ·  mov rcx,rdx
       ·  mov edx,0x0
       ·  mov QWORD PTR [rsp+0x20],r13
       ·  mov QWORD PTR [rsp+0x28],rcx
       ·  mov rcx,QWORD PTR [rsp+0x78]
       ·  mov rsi,QWORD PTR [rsp+0x50]
       ·  cmp rdx,rcx
       ·  jae L25
L24:
    0.25  mov DWORD PTR [rsi+rdx*4],edx
    0.25  add rdx,0x1
    0.25  cmp rdx,rcx
    0.25  jb L24
L25:
       ·  mov edx,0x0
       ·  mov edi,0x0
       ·  mov QWORD PTR [rsp+0x30],rbx
       ·  mov QWORD PTR [rsp+0x38],rbp
       ·  mov QWORD PTR [rsp+0x40],r12
       ·  mov r8,QWORD PTR [rsp]
       ·  mov r9,QWORD PTR [rsp+0x8]
       ·  mov r10,QWORD PTR [rsp+0x28]
       ·  cmp rdx,r14
       ·  jae L44
L26:
    1.00  mov r11,QWORD PTR [rax+rdx*8]
    1.00  mov ebx,0xffffffff
    1.00  and r11,rbx
    1.00  cmp r11,r14
    1.00  jae L43
    1.00  mov ebx,DWORD PTR [r8+r11*4]
    1.00  mov rbp,rcx
    1.00  cmp rcx,0x0
    1.00  je L30
L27:
    2.29  cmp rbx,rbp
    2.29  jae L31
    2.29  mov r12d,DWORD PTR [rsi+rbx*4]
    2.29  cmp r12,rbp
    2.29  jae L29
    2.29  cmp r12,rbx
    2.29  jne L28
    1.00  mov ecx,0x0
    1.00  cmp rcx,0x0
    1.00  je L30
          jmp L27
L28:
    1.29  mov r13d,DWORD PTR [rsi+r12*4]
    1.29  mov DWORD PTR [rsi+rbx*4],r13d
    1.29  sub rcx,0x1
    1.29  mov rbx,r12
    1.29  cmp rcx,0x0
    1.29  je L30
    1.29  jmp L27
L29:
          mov ecx,0x0
          cmp rcx,0x0
          jne L27
L30:
    1.00  mov rcx,rbp
    1.00  mov rbp,rsi
    1.00  mov rsi,rbx
    1.00  mov rbx,rbp
    1.00  jmp L32
L31:
          mov rcx,rbp
          mov rbp,rsi
          mov rsi,rbx
          mov rbx,rbp
L32:
    1.00  mov ebp,DWORD PTR [r9+r11*4]
    1.00  mov r12,rcx
    1.00  cmp rcx,0x0
    1.00  je L36
L33:
    2.22  cmp rbp,r12
    2.22  jae L37
    2.22  mov r13d,DWORD PTR [rbx+rbp*4]
    2.22  cmp r13,r12
    2.22  jae L35
    2.22  cmp r13,rbp
    2.22  jne L34
    1.00  mov ecx,0x0
    1.00  cmp rcx,0x0
    1.00  je L36
          jmp L33
L34:
    1.22  mov r15d,DWORD PTR [rbx+r13*4]
    1.22  mov DWORD PTR [rbx+rbp*4],r15d
    1.22  sub rcx,0x1
    1.22  mov rbp,r13
    1.22  cmp rcx,0x0
    1.22  je L36
    1.22  jmp L33
L35:
          mov ecx,0x0
          cmp rcx,0x0
          jne L33
L36:
    1.00  mov rcx,r12
    1.00  mov r12,rbx
    1.00  mov rbx,rbp
    1.00  mov rbp,r12
    1.00  jmp L38
L37:
          mov rcx,r12
          mov r12,rbx
          mov rbx,rbp
          mov rbp,r12
L38:
    1.00  cmp rsi,rcx
    1.00  jae L42
    1.00  cmp rbx,rcx
    1.00  jae L41
    1.00  cmp rsi,rbx
    1.00  jne L39
    0.75  add rdx,0x1
    0.75  mov rsi,rbp
    0.75  cmp rdx,r14
    0.75  jb L26
       ·  jmp L44
L39:
    0.25  cmp rdi,r14
    0.25  jae L40
    0.25  mov DWORD PTR [rbp+rsi*4+0x0],ebx
    0.25  mov QWORD PTR [rax+rdi*8],r11
    0.25  add rdx,0x1
    0.25  add rdi,0x1
    0.25  mov rsi,rbp
    0.25  cmp rdx,r14
    0.25  jb L26
          jmp L44
L40:
          add rdx,0x1
          mov rsi,rbp
          cmp rdx,r14
          jb L26
          jmp L44
L41:
          add rdx,0x1
          mov rsi,rbp
          cmp rdx,r14
          jb L26
          jmp L44
L42:
          add rdx,0x1
          mov rsi,rbp
          cmp rdx,r14
          jb L26
          jmp L44
L43:
          add rdx,0x1
          cmp rdx,r14
          jb L26
L44:
       ·  mov QWORD PTR [rax+r14*8],rdi
       ·  mov rbx,QWORD PTR [rsp+0x30]
       ·  mov rbp,QWORD PTR [rsp+0x38]
       ·  mov r12,QWORD PTR [rsp+0x40]
       ·  mov r13,QWORD PTR [rsp+0x20]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x18]
       ·  mov rdx,r10
       ·  add rsp,0x48
       ·  ret
L45:
       ·  sub rsp,0x48
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L46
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
          jmp L50
L46:
       ·  mov r10,QWORD PTR [rsp+0x60]
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L47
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
          jmp L50
L47:
       ·  mov r11,QWORD PTR [rsp+0x58]
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L49
       ·  mov rax,rdi
       ·  sub rax,QWORD PTR [rsp+0x58]
       ·  cmp r10,rax
       ·  ja L48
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
       ·  jmp L50
L48:
          mov eax,0x0
          jmp L66
L49:
          mov eax,0x0
          jmp L66
L50:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L54
       ·  mov QWORD PTR [rsp+0x38],r15
       ·  mov r15,QWORD PTR [rsp+0x70]
       ·  shl r15,0x3
       ·  cmp r15,0x0
       ·  jne L51
          mov r15,QWORD PTR [rsp+0x38]
          jmp L54
L51:
       ·  mov QWORD PTR [rsp+0x40],r8
       ·  mov r8,QWORD PTR [rsp+0x68]
       ·  sub r8,rdi
       ·  cmp rsi,r8
       ·  ja L53
       ·  sub rdi,QWORD PTR [rsp+0x68]
       ·  cmp r15,rdi
       ·  ja L52
       ·  mov r8,QWORD PTR [rsp+0x40]
       ·  mov r15,QWORD PTR [rsp+0x38]
       ·  jmp L54
L52:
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
          jmp L66
L53:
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
          jmp L66
L54:
       ·  mov rsi,rcx
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L57
       ·  mov rdi,QWORD PTR [rsp+0x60]
       ·  shl rdi,0x2
       ·  cmp rdi,0x0
       ·  je L57
       ·  mov QWORD PTR [rsp+0x38],r8
       ·  mov r8,QWORD PTR [rsp+0x58]
       ·  sub r8,rdx
       ·  cmp rsi,r8
       ·  ja L56
       ·  mov rsi,rdx
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rdi,rsi
       ·  ja L55
       ·  mov r8,QWORD PTR [rsp+0x38]
       ·  jmp L57
L55:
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
          jmp L66
L56:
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
          jmp L66
L57:
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L59
       ·  mov rsi,QWORD PTR [rsp+0x70]
       ·  shl rsi,0x3
       ·  cmp rsi,0x0
       ·  je L59
       ·  mov rdi,QWORD PTR [rsp+0x68]
       ·  sub rdi,rdx
       ·  cmp rcx,rdi
       ·  ja L58
       ·  sub rdx,QWORD PTR [rsp+0x68]
       ·  cmp rsi,rdx
       ·  jbe L59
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
          jmp L66
L58:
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
          jmp L66
L59:
       ·  mov rcx,r9
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L61
       ·  mov rdx,QWORD PTR [rsp+0x60]
       ·  shl rdx,0x2
       ·  cmp rdx,0x0
       ·  je L61
       ·  mov rsi,QWORD PTR [rsp+0x58]
       ·  sub rsi,r8
       ·  cmp rcx,rsi
       ·  ja L60
       ·  mov rcx,r8
       ·  sub rcx,QWORD PTR [rsp+0x58]
       ·  cmp rdx,rcx
       ·  jbe L61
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
          jmp L66
L60:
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
          jmp L66
L61:
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L63
       ·  mov rcx,QWORD PTR [rsp+0x70]
       ·  shl rcx,0x3
       ·  cmp rcx,0x0
       ·  je L63
       ·  mov rdx,QWORD PTR [rsp+0x68]
       ·  sub rdx,r8
       ·  cmp r9,rdx
       ·  ja L62
       ·  sub r8,QWORD PTR [rsp+0x68]
       ·  cmp rcx,r8
       ·  jbe L63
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
          jmp L66
L62:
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
          jmp L66
L63:
       ·  mov rcx,QWORD PTR [rsp+0x60]
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L65
       ·  mov rdx,QWORD PTR [rsp+0x70]
       ·  shl rdx,0x3
       ·  cmp rdx,0x0
       ·  je L65
       ·  mov rsi,QWORD PTR [rsp+0x68]
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rcx,rsi
       ·  ja L64
       ·  mov rcx,QWORD PTR [rsp+0x58]
       ·  sub rcx,QWORD PTR [rsp+0x68]
       ·  cmp rdx,rcx
       ·  jbe L65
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
          jmp L66
L64:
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
          jmp L66
L65:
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
L66:
       ·  add rsp,0x48
       ·  ret
a call starts here:
       ·  call L45
       ·  cmp eax,0x0
       ·  jne L67
          ud2
L67:
       ·  call L20
       ·  cmp eax,0x0
       ·  jne L21
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 287.60 for this machine code.
