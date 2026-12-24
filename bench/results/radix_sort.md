# radix_sort: counting, places that come from the data, and two buffers that change roles

2026-12-24 22:33 UTC, commit 4b5743dd6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2 with more instructions. The counter of the last loop is a `u32`, and each round copies it to look at it as a `u64`.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 16.72 (15.23–18.54) | 17.05 (16.49–17.46) | 15.20 (13.92–16.52) | 12.64 (12.18–15.25) |
| 131,072 | 19.07 (18.94–19.10) | 20.11 (19.81–20.47) | 17.83 (17.66–25.20) | 15.99 (15.64–16.96) |
| 1,048,576 | 30.29 (29.62–30.62) | 32.94 (29.17–36.53) | 28.34 (27.58–35.16) | 25.43 (24.83–28.55) |
| instructions | 106.32 | 90.64 | 74.18 | 66.75 |
| bytes of code | 1454 | 90 | 114 | 977 |

## Heather

```heather
// Sort words by their bytes, from the lowest to the highest. Each pass counts how often every byte is
// there, turns the counts into places, and moves the words to the other list.
import std::word;
import std::data::list::buffer;
import native::native;
import native::forms;

fn byte_of(x: u32, shift: u32) → u8 { (x >> shift).resize(8) }

fn pass(n: Nat, to: &mut Buffer(u32, n), from: Buffer(u32, n), places: &mut Buffer(u32, 256), shift: u32, m: u32, fits: m.toNat() <= n) → Unit {
    for b in 256 {
        places[b] := 0;
    }
    for i in m {
        let b = byte_of(from[i], shift);
        places[b] := places[b] + 1;
    }
    let mut sum: u32 = 0;
    for b in 256 {
        let count = places[b];
        places[b] := sum;
        sum := sum + count;
    }
    for i in m {
        let x = from[i];
        let b = byte_of(x, shift);
        let at = places[b];
        if at < m {
            to[at] := x;
        }
        places[b] := at + 1;
    }
}

// workaround: [[optimizer-chooses-what-is-a-routine]]. With all in one, the proof takes more steps than it may.
fn pass::native → Native(pass) { by read }

register native pass::native;

fn radix_sort(xs, other, counts: List<u32>, n: u32, fits: n.toNat() <= len(xs), room: n.toNat() <= len(other), bytes: 256 <= len(counts)) → List<u32> {
    let mut a: Buffer(u32, n.toNat()) = Buffer::mk(xs, fits);
    let mut b: Buffer(u32, n.toNat()) = Buffer::mk(other, room);
    let mut places = Buffer::mk(counts, bytes);
    pass(n.toNat(), &mut b, a, &mut places, 0, n, by omega);
    pass(n.toNat(), &mut a, b, &mut places, 8, n, by omega);
    pass(n.toNat(), &mut b, a, &mut places, 16, n, by omega);
    pass(n.toNat(), &mut a, b, &mut places, 24, n, by omega);
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static void pass(uint32_t *to, const uint32_t *from, uint32_t *places, unsigned shift, size_t n) {
    memset(places, 0, 256 * sizeof *places);
    for (size_t i = 0; i < n; i++) places[(uint8_t)(from[i] >> shift)]++;
    uint32_t sum = 0;
    for (int b = 0; b < 256; b++) {
        uint32_t count = places[b];
        places[b] = sum;
        sum += count;
    }
    for (size_t i = 0; i < n; i++) to[places[(uint8_t)(from[i] >> shift)]++] = from[i];
}

void radix_sort(uint32_t *xs, uint32_t *other, uint32_t *places, size_t n) {
    pass(other, xs, places, 0, n);
    pass(xs, other, places, 8, n);
    pass(other, xs, places, 16, n);
    pass(xs, other, places, 24, n);
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
          int3                                     ·  push r12
          int3                                     ·  mov r8,rcx
          int3                                     ·  mov r12,rdx
          int3                                     ·  xor ecx,ecx
          int3                                     ·  push rbp
          int3                                     ·  mov rbp,rsi
          int3                                     ·  mov rsi,rdi
          int3                                     ·  push rbx
          int3                                     ·  mov rbx,rdi
          int3                                     ·  mov rdi,rbp
          int3                                     ·  call <pass>
          int3                                     ·  mov rdx,r12
          int3                                     ·  mov rsi,rbp
          int3                                     ·  mov rdi,rbx
          int3                                     ·  mov ecx,0x8
          int3                                     ·  call <pass>
          int3                                     ·  mov rdx,r12
          int3                                     ·  mov rsi,rbx
          int3                                     ·  mov rdi,rbp
          int3                                     ·  mov ecx,0x10
          int3                                     ·  call <pass>
          int3                                     ·  mov rdx,r12
          int3                                     ·  mov rsi,rbp
          int3                                     ·  mov rdi,rbx
          int3                                     ·  mov ecx,0x18
          int3                                     ·  pop rbx
          int3                                     ·  pop rbp
          int3                                     ·  pop r12
          int3                                     ·  jmp <pass>
          int3                                        nop WORD PTR [rax+rax*1+0x0]
          int3                                 90.61  in pass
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
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rsi
       ·  mov rcx,QWORD PTR [rsp+0x20]
       ·  cmp rax,0x100
       ·  jae L3
L2:
    1.00  mov DWORD PTR [r8+rax*4],0x0
    1.00  add rax,0x1
    1.00  cmp rax,0x100
    1.00  jb L2
L3:
       ·  mov eax,ecx
       ·  cmp rax,0x20
       ·  jae L6
       ·  mov eax,DWORD PTR [rsp+0x28]
       ·  mov esi,0x0
       ·  mov r10d,esi
       ·  cmp r10,rax
       ·  jae L5
L4:
    4.00  mov r10d,DWORD PTR [rdx+r10*4]
    4.00  shr r10d,cl
    4.00  movzx r10d,r10b
    4.00  mov r11d,DWORD PTR [r8+r10*4]
    4.00  add r11d,0x1
    4.00  mov DWORD PTR [r8+r10*4],r11d
    4.00  add esi,0x1
    4.00  mov r10d,esi
    4.00  cmp r10,rax
    4.00  jb L4
L5:
       ·  mov rax,r8
       ·  mov rsi,r9
       ·  jmp L9
L6:
          mov eax,DWORD PTR [rsp+0x28]
          mov esi,0x0
          mov r10d,esi
          cmp r10,rax
          jae L8
L7:
          mov r10d,0x0
          movzx r10d,r10b
          mov r11d,DWORD PTR [r8+r10*4]
          add r11d,0x1
          mov DWORD PTR [r8+r10*4],r11d
          add esi,0x1
          mov r10d,esi
          cmp r10,rax
          jb L7
L8:
          mov rax,r8
          mov rsi,r9
L9:
       ·  mov r8d,0x0
       ·  mov r9d,0x0
       ·  cmp r8,0x100
       ·  jae L11
L10:
    1.00  mov r10d,DWORD PTR [rax+r8*4]
    1.00  mov DWORD PTR [rax+r8*4],r9d
    1.00  add r8,0x1
    1.00  add r9d,r10d
    1.00  cmp r8,0x100
    1.00  jb L10
L11:
       ·  mov r8d,ecx
       ·  cmp r8,0x20
       ·  jae L15
       ·  mov r8d,DWORD PTR [rsp+0x28]
       ·  mov r9d,0x0
       ·  mov QWORD PTR [rsp+0x8],r14
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r10,QWORD PTR [rsp+0x28]
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp],r13
       ·  mov r13d,r9d
       ·  cmp r13,r8
       ·  jae L14
L12:
    4.00  mov r13d,DWORD PTR [rdx+r13*4]
    4.00  mov r14,r13
    4.00  shr r14d,cl
    4.00  movzx r14d,r14b
    4.00  mov r15d,DWORD PTR [rax+r14*4]
    4.00  cmp r15d,r10d
    4.00  jae L13
    4.00  mov DWORD PTR [rdi+r15*4],r13d
    4.00  add r15d,0x1
    4.00  mov DWORD PTR [rax+r14*4],r15d
    4.00  add r9d,0x1
    4.00  mov r13d,r9d
    4.00  cmp r13,r8
    4.00  jb L12
       ·  jmp L14
L13:
          add r15d,0x1
          mov DWORD PTR [rax+r14*4],r15d
          add r9d,0x1
          mov r13d,r9d
          cmp r13,r8
          jb L12
L14:
       ·  mov r13,QWORD PTR [rsp]
       ·  mov r14,QWORD PTR [rsp+0x8]
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  mov rdx,r11
       ·  mov rcx,rax
       ·  mov rax,rdi
       ·  jmp L19
L15:
          mov ecx,DWORD PTR [rsp+0x28]
          mov r8d,0x0
          mov QWORD PTR [rsp+0x8],r14
          mov QWORD PTR [rsp+0x10],r15
          mov r9,QWORD PTR [rsp+0x28]
          mov r10,QWORD PTR [rsp]
          mov r11d,r8d
          cmp r11,rcx
          jae L18
L16:
          mov r11d,DWORD PTR [rdx+r11*4]
          mov r14d,0x0
          movzx r14d,r14b
          mov r15d,DWORD PTR [rax+r14*4]
          cmp r15d,r9d
          jae L17
          mov DWORD PTR [rdi+r15*4],r11d
          add r15d,0x1
          mov DWORD PTR [rax+r14*4],r15d
          add r8d,0x1
          mov r11d,r8d
          cmp r11,rcx
          jb L16
          jmp L18
L17:
          add r15d,0x1
          mov DWORD PTR [rax+r14*4],r15d
          add r8d,0x1
          mov r11d,r8d
          cmp r11,rcx
          jb L16
L18:
          mov r14,QWORD PTR [rsp+0x8]
          mov r15,QWORD PTR [rsp+0x10]
          mov rdx,r10
          mov rcx,rax
          mov rax,rdi
L19:
       ·  add rsp,0x18
       ·  ret
L20:
       ·  mov eax,DWORD PTR [rsp+0x10]
       ·  mov r10d,0x0
       ·  cmp rax,rcx
       ·  setbe r10b
       ·  mov r11d,0x0
       ·  cmp r9,0xff
       ·  seta r11b
       ·  and r10d,r11d
       ·  mov r11d,0x0
       ·  cmp rax,rsi
       ·  setbe r11b
       ·  and r11d,r10d
       ·  mov rax,r11
       ·  ret
L21:
       ·  sub rsp,0x20
       ·  mov eax,0x0
       ·  mov QWORD PTR [rsp],rax
       ·  mov rax,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x8],rax
       ·  mov QWORD PTR [rsp+0x10],rdi
       ·  mov QWORD PTR [rsp+0x18],rsi
       ·  mov rdi,rdx
       ·  mov rsi,rcx
       ·  mov rdx,QWORD PTR [rsp+0x10]
       ·  mov rcx,QWORD PTR [rsp+0x18]
       ·  call L1
       ·  mov rdi,QWORD PTR [rsp+0x10]
       ·  mov r8,rsi
       ·  mov rsi,QWORD PTR [rsp+0x18]
       ·  mov r9,rcx
       ·  mov rcx,rdx
       ·  mov rdx,r9
       ·  mov r9d,0x8
       ·  mov QWORD PTR [rsp],r9
       ·  mov r10,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x8],r10
       ·  mov QWORD PTR [rsp+0x10],rax
       ·  mov QWORD PTR [rsp+0x18],rcx
       ·  mov r9,r8
       ·  mov r8,rdx
       ·  mov rdx,rax
       ·  call L1
       ·  mov rdi,rcx
       ·  mov rcx,QWORD PTR [rsp+0x18]
       ·  mov r8,rsi
       ·  mov rsi,rdx
       ·  mov rdx,rax
       ·  mov rax,QWORD PTR [rsp+0x10]
       ·  mov r9d,0x10
       ·  mov QWORD PTR [rsp],r9
       ·  mov r10,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x8],r10
       ·  mov QWORD PTR [rsp+0x10],rdx
       ·  mov QWORD PTR [rsp+0x18],rsi
       ·  mov rsi,rcx
       ·  mov rcx,QWORD PTR [rsp+0x18]
       ·  mov r9,r8
       ·  mov r8,rdi
       ·  mov rdi,rax
       ·  call L1
       ·  mov rdi,rcx
       ·  mov rcx,rdx
       ·  mov rdx,QWORD PTR [rsp+0x10]
       ·  mov r8,rsi
       ·  mov rsi,QWORD PTR [rsp+0x18]
       ·  mov r9d,0x18
       ·  mov QWORD PTR [rsp],r9
       ·  mov r10,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x8],r10
       ·  mov r9,r8
       ·  mov r8,rdi
       ·  mov rdi,rdx
       ·  mov rdx,rax
       ·  call L1
       ·  add rsp,0x20
       ·  ret
L22:
       ·  sub rsp,0x28
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L23
          mov QWORD PTR [rsp],rdx
          mov QWORD PTR [rsp+0x8],r8
          mov QWORD PTR [rsp+0x10],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,rcx
          jmp L27
L23:
       ·  mov r10,rcx
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L24
          mov QWORD PTR [rsp],rdx
          mov QWORD PTR [rsp+0x8],r8
          mov QWORD PTR [rsp+0x10],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,rcx
          jmp L27
L24:
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L26
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  ja L25
       ·  mov QWORD PTR [rsp],rdx
       ·  mov QWORD PTR [rsp+0x8],r8
       ·  mov QWORD PTR [rsp+0x10],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,rcx
       ·  jmp L27
L25:
          mov eax,0x0
          jmp L34
L26:
          mov eax,0x0
          jmp L34
L27:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L31
       ·  mov QWORD PTR [rsp+0x18],r15
       ·  mov r15,r9
       ·  shl r15,0x2
       ·  cmp r15,0x0
       ·  jne L28
          mov r15,QWORD PTR [rsp+0x18]
          jmp L31
L28:
       ·  mov QWORD PTR [rsp+0x20],r14
       ·  mov r14,r8
       ·  sub r14,r10
       ·  cmp rsi,r14
       ·  ja L30
       ·  sub r10,r8
       ·  cmp r15,r10
       ·  ja L29
       ·  mov r14,QWORD PTR [rsp+0x20]
       ·  mov r15,QWORD PTR [rsp+0x18]
       ·  jmp L31
L29:
          mov ecx,0x0
          mov rsi,rax
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x18]
          mov rax,rcx
          mov rcx,r11
          jmp L34
L30:
          mov ecx,0x0
          mov rsi,rax
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x18]
          mov rax,rcx
          mov rcx,r11
          jmp L34
L31:
       ·  shl rcx,0x2
       ·  cmp rcx,0x0
       ·  je L33
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L33
       ·  mov rsi,r8
       ·  sub rsi,QWORD PTR [rsp]
       ·  cmp rcx,rsi
       ·  ja L32
       ·  mov rcx,QWORD PTR [rsp]
       ·  sub rcx,r8
       ·  cmp r9,rcx
       ·  jbe L33
          mov ecx,0x0
          mov rsi,rax
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,r11
          jmp L34
L32:
          mov ecx,0x0
          mov rsi,rax
          mov r8,QWORD PTR [rsp+0x8]
          mov r9,QWORD PTR [rsp+0x10]
          mov rax,rcx
          mov rcx,r11
          jmp L34
L33:
       ·  mov ecx,0x1
       ·  mov rsi,rax
       ·  mov r8,QWORD PTR [rsp+0x8]
       ·  mov r9,QWORD PTR [rsp+0x10]
       ·  mov rax,rcx
       ·  mov rcx,r11
L34:
       ·  add rsp,0x28
       ·  ret
a call starts here:
       ·  call L22
       ·  cmp eax,0x0
       ·  jne L35
          ud2
L35:
       ·  call L20
       ·  cmp eax,0x0
       ·  jne L21
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 106.32 for this machine code.
