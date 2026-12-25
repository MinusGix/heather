# kruskal: a whole algorithm: a sort, a union-find, and a buffer that nobody gets back

2026-12-25 02:33 UTC, commit ffca562f7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc within the noise, with 86 instructions more for a road. The heap has the most, and tests `2 * i + 1 < m` in three parts, as in heapsort. The walks to the root have two tests for places and one that ends the walk, which C does without. The first form is a list of roads, which the reader can't take yet, and gives back three words, and C can receive two. **This was written for older machine code, with 297.10 instructions.**

Cycles for one road: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 244.42 (239.36–248.04) | 232.15 (229.94–233.49) | 226.04 (220.23–227.56) | 208.29 (206.29–213.29) |
| 32,768 | 378.04 (366.38–382.82) | 353.55 (352.52–360.45) | 352.53 (346.13–356.65) | 320.97 (315.47–325.61) |
| 1,048,576 | 789.09 (729.77–853.24) | 769.31 (735.08–778.38) | 733.74 (713.91–805.72) | 693.97 (645.84–718.66) |
| instructions | 309.64 | 210.73 | 196.91 | 186.11 |
| bytes of code | 3211 | 415 | 1166 | 911 |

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
          int3                                           pop r12
          int3                                           pop r13
          int3                                           pop r14
          int3                                           pop r15
          int3                                           ret
          int3                                           nop
          int3                                   149.35  in sink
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
L20:
    2.00  mov rax,rdx
    2.00  cmp rdx,0x0
    2.00  je L24
L21:
    4.51  cmp rcx,rax
    4.51  jae L25
    4.51  mov r8d,DWORD PTR [rdi+rcx*4]
    4.51  cmp r8,rax
    4.51  jae L23
    4.51  cmp r8,rcx
    4.51  jne L22
    2.00  mov edx,0x0
    2.00  cmp rdx,0x0
    2.00  je L24
          jmp L21
L22:
    2.51  mov r9d,DWORD PTR [rdi+r8*4]
    2.51  mov DWORD PTR [rdi+rcx*4],r9d
    2.51  sub rdx,0x1
    2.51  mov rcx,r8
    2.51  cmp rdx,0x0
    2.51  je L24
    2.51  jmp L21
L23:
          mov edx,0x0
          cmp rdx,0x0
          jne L21
L24:
    2.00  mov rax,rcx
    2.00  mov rdx,rdi
    2.00  mov rcx,rsi
    2.00  jmp L26
L25:
          mov rax,rcx
          mov rdx,rdi
          mov rcx,rsi
L26:
    2.00  ret
L27:
       ·  mov rax,QWORD PTR [rsp+0x38]
       ·  mov r10d,0x0
       ·  cmp rax,QWORD PTR [rsp+0x18]
       ·  setbe r10b
       ·  mov r11,QWORD PTR [rsp+0x30]
       ·  mov eax,0x0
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
L28:
       ·  sub rsp,0x50
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rdx
       ·  mov QWORD PTR [rsp+0x8],r8
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x78]
       ·  mov rcx,QWORD PTR [rsp+0x68]
       ·  mov rdx,QWORD PTR [rsp+0x70]
       ·  cmp rax,r15
       ·  jae L30
L29:
    1.00  mov esi,DWORD PTR [rdi+rax*4]
    1.00  shl rsi,0x20
    1.00  or rsi,rax
    1.00  mov QWORD PTR [rcx+rax*8],rsi
    1.00  add rax,0x1
    1.00  cmp rax,r15
    1.00  jb L29
L30:
       ·  mov rdi,rcx
       ·  mov rsi,rdx
       ·  mov rdx,r15
       ·  call L1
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
       ·  jae L32
L31:
    0.25  mov DWORD PTR [rax+rdx*4],edx
    0.25  add rdx,0x1
    0.25  cmp rdx,r13
    0.25  jb L31
L32:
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
       ·  jae L39
L33:
    1.00  mov rdx,QWORD PTR [rbp+rbx*8+0x0]
    1.00  mov esi,0xffffffff
    1.00  and rdx,rsi
    1.00  cmp rdx,QWORD PTR [rsp]
    1.00  jae L38
    1.00  mov rsi,QWORD PTR [rsp+0x8]
    1.00  mov esi,DWORD PTR [rsi+rdx*4]
    1.00  mov rdi,rax
    1.00  mov r14,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x38]
    1.00  mov rax,rsi
    1.00  mov rsi,rcx
    1.00  mov rcx,rax
    1.00  call L20
    1.00  mov rdi,rdx
    1.00  mov rdx,r14
    1.00  mov rsi,rcx
    1.00  mov rcx,QWORD PTR [rsp+0x48]
    1.00  mov ecx,DWORD PTR [rcx+rdx*4]
    1.00  mov r14,rax
    1.00  mov r15,rdx
    1.00  mov rdx,QWORD PTR [rsp+0x38]
    1.00  call L20
    1.00  mov rsi,rdx
    1.00  mov rdi,rcx
    1.00  mov rcx,rax
    1.00  mov rax,r14
    1.00  mov rdx,r15
    1.00  cmp rax,QWORD PTR [rsp+0x38]
    1.00  jae L37
    1.00  cmp rcx,QWORD PTR [rsp+0x38]
    1.00  jae L36
    1.00  cmp rax,rcx
    1.00  jne L34
    0.75  add rbx,0x1
    0.75  mov rax,rsi
    0.75  mov rcx,rdi
    0.75  cmp rbx,QWORD PTR [rsp]
    0.75  jb L33
       ·  jmp L39
L34:
    0.25  cmp r12,QWORD PTR [rsp]
    0.25  jae L35
    0.25  mov DWORD PTR [rsi+rax*4],ecx
    0.25  mov QWORD PTR [rbp+r12*8+0x0],rdx
    0.25  add rbx,0x1
    0.25  add r12,0x1
    0.25  mov rax,rsi
    0.25  mov rcx,rdi
    0.25  cmp rbx,QWORD PTR [rsp]
    0.25  jb L33
          jmp L39
L35:
          add rbx,0x1
          mov rax,rsi
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L33
          jmp L39
L36:
          add rbx,0x1
          mov rax,rsi
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L33
          jmp L39
L37:
          add rbx,0x1
          mov rax,rsi
          mov rcx,rdi
          cmp rbx,QWORD PTR [rsp]
          jb L33
          jmp L39
L38:
          add rbx,0x1
          cmp rbx,QWORD PTR [rsp]
          jb L33
L39:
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
L40:
       ·  sub rsp,0x48
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L41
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
          jmp L45
L41:
       ·  mov r10,QWORD PTR [rsp+0x60]
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L42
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
          jmp L45
L42:
       ·  mov r11,QWORD PTR [rsp+0x58]
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L44
       ·  mov rax,rdi
       ·  sub rax,QWORD PTR [rsp+0x58]
       ·  cmp r10,rax
       ·  ja L43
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
       ·  jmp L45
L43:
          mov eax,0x0
          jmp L61
L44:
          mov eax,0x0
          jmp L61
L45:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L49
       ·  mov QWORD PTR [rsp+0x38],r15
       ·  mov r15,QWORD PTR [rsp+0x70]
       ·  shl r15,0x3
       ·  cmp r15,0x0
       ·  jne L46
          mov r15,QWORD PTR [rsp+0x38]
          jmp L49
L46:
       ·  mov QWORD PTR [rsp+0x40],r8
       ·  mov r8,QWORD PTR [rsp+0x68]
       ·  sub r8,rdi
       ·  cmp rsi,r8
       ·  ja L48
       ·  sub rdi,QWORD PTR [rsp+0x68]
       ·  cmp r15,rdi
       ·  ja L47
       ·  mov r8,QWORD PTR [rsp+0x40]
       ·  mov r15,QWORD PTR [rsp+0x38]
       ·  jmp L49
L47:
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
          jmp L61
L48:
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
          jmp L61
L49:
       ·  mov rsi,rcx
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L52
       ·  mov rdi,QWORD PTR [rsp+0x60]
       ·  shl rdi,0x2
       ·  cmp rdi,0x0
       ·  je L52
       ·  mov QWORD PTR [rsp+0x38],r8
       ·  mov r8,QWORD PTR [rsp+0x58]
       ·  sub r8,rdx
       ·  cmp rsi,r8
       ·  ja L51
       ·  mov rsi,rdx
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rdi,rsi
       ·  ja L50
       ·  mov r8,QWORD PTR [rsp+0x38]
       ·  jmp L52
L50:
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
          jmp L61
L51:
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
          jmp L61
L52:
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L54
       ·  mov rsi,QWORD PTR [rsp+0x70]
       ·  shl rsi,0x3
       ·  cmp rsi,0x0
       ·  je L54
       ·  mov rdi,QWORD PTR [rsp+0x68]
       ·  sub rdi,rdx
       ·  cmp rcx,rdi
       ·  ja L53
       ·  sub rdx,QWORD PTR [rsp+0x68]
       ·  cmp rsi,rdx
       ·  jbe L54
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
          jmp L61
L53:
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
          jmp L61
L54:
       ·  mov rcx,r9
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L56
       ·  mov rdx,QWORD PTR [rsp+0x60]
       ·  shl rdx,0x2
       ·  cmp rdx,0x0
       ·  je L56
       ·  mov rsi,QWORD PTR [rsp+0x58]
       ·  sub rsi,r8
       ·  cmp rcx,rsi
       ·  ja L55
       ·  mov rcx,r8
       ·  sub rcx,QWORD PTR [rsp+0x58]
       ·  cmp rdx,rcx
       ·  jbe L56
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
          jmp L61
L55:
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
          jmp L61
L56:
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L58
       ·  mov rcx,QWORD PTR [rsp+0x70]
       ·  shl rcx,0x3
       ·  cmp rcx,0x0
       ·  je L58
       ·  mov rdx,QWORD PTR [rsp+0x68]
       ·  sub rdx,r8
       ·  cmp r9,rdx
       ·  ja L57
       ·  sub r8,QWORD PTR [rsp+0x68]
       ·  cmp rcx,r8
       ·  jbe L58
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
          jmp L61
L57:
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
          jmp L61
L58:
       ·  mov rcx,QWORD PTR [rsp+0x60]
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L60
       ·  mov rdx,QWORD PTR [rsp+0x70]
       ·  shl rdx,0x3
       ·  cmp rdx,0x0
       ·  je L60
       ·  mov rsi,QWORD PTR [rsp+0x68]
       ·  sub rsi,QWORD PTR [rsp+0x58]
       ·  cmp rcx,rsi
       ·  ja L59
       ·  mov rcx,QWORD PTR [rsp+0x58]
       ·  sub rcx,QWORD PTR [rsp+0x68]
       ·  cmp rdx,rcx
       ·  jbe L60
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
          jmp L61
L59:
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
          jmp L61
L60:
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
L61:
       ·  add rsp,0x48
       ·  ret
a call starts here:
       ·  call L40
       ·  cmp eax,0x0
       ·  jne L62
          ud2
L62:
       ·  call L27
       ·  cmp eax,0x0
       ·  jne L28
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 309.64 for this machine code.
