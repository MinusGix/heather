# interpreter: one of ten things in each round, and nobody knows which

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)). gcc jumps through a table. One after the other it was 10.3 cycles. **This was written for older machine code, with 24.63 instructions.**

Cycles for one instruction: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 7.40 (7.18–8.23) | 7.14 (6.82–7.64) | 7.14 (6.69–8.64) | 6.73 (6.55–6.84) |
| 65,536 | 7.60 (7.37–8.45) | 7.44 (7.12–7.96) | 7.37 (6.95–9.19) | 6.88 (6.81–7.12) |
| 1,048,576 | 7.98 (7.58–8.75) | 7.57 (7.41–8.43) | 7.67 (7.51–10.43) | 7.14 (6.98–7.27) |
| instructions | 24.26 | 23.23 | 23.23 | 18.65 |
| bytes of code | 880 | 288 | 288 | 233 |

## Heather

```heather
// A machine with 256 registers. An instruction is a word: what to do in the lowest byte, and then
// three registers, or one and a number.
import std::word;
import std::data::list::buffer;

fn interpreter(
    code: List<u32>,
    registers: List<u64>,
    n, steps: u64,
    fits: n.toNat() <= code.len(),
    all: 256 <= registers.len(),
) → List<u64> {
    let mut r := Buffer::mk(registers, all);
    let mut at: u64 := 0;
    let mut left := steps;
    // workaround: [[loop-with-two-tests-and-many-arms]]. Without the `decreases`, Heather looks for it too long.
    while at < n && 0 < left decreases left.toNat() {
        let i := code[at];
        let what: u8 := i.resize(8);
        let a: u8 := (i >> 8).resize(8);
        let b: u8 := (i >> 16).resize(8);
        let c: u8 := (i >> 24).resize(8);
        at := at + 1;
        left := left - 1;
        if what == 0 {
            at := n;
        } else if what == 1 {
            r[a] := (i >> 16).resize(64);
        } else if what == 2 {
            r[a] := r[b] + r[c];
        } else if what == 3 {
            r[a] := r[b] - r[c];
        } else if what == 4 {
            r[a] := r[b] * r[c];
        } else if what == 5 {
            r[a] := r[b] ⊕ r[c];
        } else if what == 6 {
            r[a] := r[b] >>(r[c] & 63);
        } else if what == 7 {
            if r[a] < r[b] {
                at := c.resize(64);
            }
        } else if what == 8 {
            if r[a] == 0 {
                at := c.resize(64);
            }
        } else {
            at := c.resize(64);
        }
    }
    r.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void interpreter(const uint32_t *code, uint64_t *r, size_t n, uint64_t steps) {
    size_t at = 0;
    for (; at < n && steps; steps--) {
        uint32_t i = code[at++];
        uint8_t a = i >> 8, b = i >> 16, c = i >> 24;
        switch ((uint8_t)i) {
        case 0: return;
        case 1: r[a] = i >> 16; break;
        case 2: r[a] = r[b] + r[c]; break;
        case 3: r[a] = r[b] - r[c]; break;
        case 4: r[a] = r[b] * r[c]; break;
        case 5: r[a] = r[b] ^ r[c]; break;
        case 6: r[a] = r[b] >> (r[c] & 63); break;
        case 7: if (r[a] < r[b]) at = c; break;
        case 8: if (r[a] == 0) at = c; break;
        default: at = c;
        }
    }
}
```

## Machine code

In front of each instruction is how often it runs for one instruction. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
L1:                                               ·  test rdx,rdx
       ·  sub rsp,0x8                             ·  je L6
       ·  mov eax,0x0                             ·  mov r9,rsi
       ·  mov QWORD PTR [rsp],r15                 ·  mov rsi,rcx
       ·  mov rsi,rcx                             ·  test rcx,rcx
       ·  cmp rax,r8                              ·  je L6
       ·  jae L15                                 ·  push rbx
L2:                                               ·  mov r8,rdi
    1.00  cmp r9,0x0                              ·  mov r10,rdx
    1.00  je L14                                  ·  xor edi,edi
    1.00  mov ecx,DWORD PTR [rdi+rax*4]           ·  nop DWORD PTR [rax+0x0]
    1.00  cmp cl,0x5                       L1:
    1.00  jae L7                               1.00  mov eax,DWORD PTR [r8+rdi*4]
    0.26  cmp cl,0x3                           1.00  mov ecx,eax
    0.26  jae L5                               1.00  mov ebx,eax
    0.16  cmp cl,0x2                           1.00  mov r11d,eax
    0.16  jae L4                               1.00  movzx edx,al
          cmp cl,0x0                           1.00  shr ecx,0x8
          jne L3                               1.00  shr ebx,0x10
          sub r9,0x1                           1.00  shr r11d,0x18
          mov rax,r8                           1.00  cmp al,0x8
          cmp rax,r8                           1.00  ja L5
          jb L2                                0.90  mov eax,edx
          jmp L15                              0.90  jmp QWORD PTR [rax*8+0x496150]
L3:                                                  nop DWORD PTR [rax]
          mov r10,rcx                          0.11  movzx ebx,bl
          shr r10d,0x8                         0.11  movzx ecx,cl
          movzx r10d,r10b                      0.11  mov rax,QWORD PTR [r9+rbx*8]
          shr ecx,0x10                         0.11  imul rax,QWORD PTR [r9+r11*8]
          mov QWORD PTR [rdx+r10*8],rcx        0.11  mov QWORD PTR [r9+rcx*8],rax
          add rax,0x1                          0.11  nop DWORD PTR [rax+rax*1+0x0]
          sub r9,0x1                       L2:
          cmp rax,r8                           0.74  add rdi,0x1
          jb L2                            L3:
          jmp L15                              1.00  sub rsi,0x1
L4:                                            1.00  cmp rdi,r10
    0.16  mov r10,rcx                          1.00  jae L4
    0.16  shr r10d,0x10                        1.00  test rsi,rsi
    0.16  movzx r10d,r10b                      1.00  jne L1
    0.16  mov r10,QWORD PTR [rdx+r10*8]    L4:
    0.16  mov r11,rcx                             ·  pop rbx
    0.16  shr r11d,0x18                           ·  ret
    0.16  movzx r11d,r11b                            nop DWORD PTR [rax+0x0]
    0.16  mov r11,QWORD PTR [rdx+r11*8]        0.11  movzx ecx,cl
    0.16  shr ecx,0x8                          0.11  cmp QWORD PTR [r9+rcx*8],0x0
    0.16  movzx ecx,cl                         0.11  jne L2
    0.16  add r10,r11                      L5:
    0.16  mov QWORD PTR [rdx+rcx*8],r10        0.16  mov edi,r11d
    0.16  add rax,0x1                          0.16  jmp L3
    0.16  sub r9,0x1                                 nop
    0.16  cmp rax,r8                           0.11  movzx ebx,bl
    0.16  jb L2                                0.11  movzx ecx,cl
          jmp L15                              0.11  mov rax,QWORD PTR [r9+rbx*8]
L5:                                            0.11  cmp QWORD PTR [r9+rcx*8],rax
    0.11  cmp cl,0x4                           0.11  jae L2
    0.11  jae L6                               0.11  mov edi,r11d
          mov r10,rcx                          0.11  jmp L3
          shr r10d,0x10                              nop DWORD PTR [rax]
          movzx r10d,r10b                            movzx ebx,bl
          mov r10,QWORD PTR [rdx+r10*8]              movzx ecx,cl
          mov r11,rcx                                mov rax,QWORD PTR [r9+rbx*8]
          shr r11d,0x18                              sub rax,QWORD PTR [r9+r11*8]
          movzx r11d,r11b                            mov QWORD PTR [r9+rcx*8],rax
          mov r11,QWORD PTR [rdx+r11*8]              jmp L2
          shr ecx,0x8                                nop DWORD PTR [rax+0x0]
          movzx ecx,cl                         0.16  movzx ebx,bl
          sub r10,r11                          0.16  mov rax,QWORD PTR [r9+r11*8]
          mov QWORD PTR [rdx+rcx*8],r10        0.16  movzx ecx,cl
          add rax,0x1                          0.16  add rax,QWORD PTR [r9+rbx*8]
          sub r9,0x1                           0.16  mov QWORD PTR [r9+rcx*8],rax
          cmp rax,r8                           0.16  jmp L2
          jb L2                                      nop DWORD PTR [rax+0x0]
          jmp L15                                    movzx ecx,cl
L6:                                                  mov eax,ebx
    0.11  mov r10,rcx                                mov QWORD PTR [r9+rcx*8],rax
    0.11  shr r10d,0x10                              jmp L2
    0.11  movzx r10d,r10b                            nop DWORD PTR [rax+rax*1+0x0]
    0.11  mov r10,QWORD PTR [rdx+r10*8]        0.21  movzx ebx,bl
    0.11  mov r11,rcx                          0.21  movzx eax,cl
    0.11  shr r11d,0x18                        0.21  mov rcx,QWORD PTR [r9+r11*8]
    0.11  movzx r11d,r11b                      0.21  mov rdx,QWORD PTR [r9+rbx*8]
    0.11  mov r11,QWORD PTR [rdx+r11*8]        0.21  shr rdx,cl
    0.11  shr ecx,0x8                          0.21  mov QWORD PTR [r9+rax*8],rdx
    0.11  movzx ecx,cl                         0.21  jmp L2
    0.11  imul r10,r11                               nop WORD PTR [rax+rax*1+0x0]
    0.11  mov QWORD PTR [rdx+rcx*8],r10        0.21  movzx ebx,bl
    0.11  add rax,0x1                          0.21  movzx ecx,cl
    0.11  sub r9,0x1                           0.21  mov rax,QWORD PTR [r9+rbx*8]
    0.11  cmp rax,r8                           0.21  xor rax,QWORD PTR [r9+r11*8]
    0.11  jb L2                                0.21  mov QWORD PTR [r9+rcx*8],rax
          jmp L15                              0.21  jmp L2
L7:                                        L6:
    0.74  cmp cl,0x7                                 ret
    0.74  jae L9
    0.42  cmp cl,0x6
    0.42  jae L8
    0.21  mov r10,rcx
    0.21  shr r10d,0x10
    0.21  movzx r10d,r10b
    0.21  mov r10,QWORD PTR [rdx+r10*8]
    0.21  mov r11,rcx
    0.21  shr r11d,0x18
    0.21  movzx r11d,r11b
    0.21  mov r11,QWORD PTR [rdx+r11*8]
    0.21  shr ecx,0x8
    0.21  movzx ecx,cl
    0.21  xor r10,r11
    0.21  mov QWORD PTR [rdx+rcx*8],r10
    0.21  add rax,0x1
    0.21  sub r9,0x1
    0.21  cmp rax,r8
    0.21  jb L2
          jmp L15
L8:
    0.21  mov r10,rcx
    0.21  shr r10d,0x18
    0.21  movzx r10d,r10b
    0.21  mov r10,QWORD PTR [rdx+r10*8]
    0.21  mov r11,rcx
    0.21  shr r11d,0x10
    0.21  movzx r11d,r11b
    0.21  mov r11,QWORD PTR [rdx+r11*8]
    0.21  shr ecx,0x8
    0.21  movzx ecx,cl
    0.21  and r10,0x3f
    0.21  mov r15,rcx
    0.21  mov rcx,r10
    0.21  shr r11,cl
    0.21  mov QWORD PTR [rdx+r15*8],r11
    0.21  add rax,0x1
    0.21  sub r9,0x1
    0.21  cmp rax,r8
    0.21  jb L2
          jmp L15
L9:
    0.32  cmp cl,0x8
    0.32  jae L11
    0.11  mov r10,rcx
    0.11  shr r10d,0x8
    0.11  movzx r10d,r10b
    0.11  mov r10,QWORD PTR [rdx+r10*8]
    0.11  mov r11,rcx
    0.11  shr r11d,0x10
    0.11  movzx r11d,r11b
    0.11  mov r11,QWORD PTR [rdx+r11*8]
    0.11  cmp r10,r11
    0.11  jae L10
    0.11  shr ecx,0x18
    0.11  movzx eax,cl
    0.11  sub r9,0x1
    0.11  cmp rax,r8
    0.11  jb L2
          jmp L15
L10:
          add rax,0x1
          sub r9,0x1
          cmp rax,r8
          jb L2
          jmp L15
L11:
    0.21  cmp cl,0x8
    0.21  jne L13
    0.11  mov r10,rcx
    0.11  shr r10d,0x8
    0.11  movzx r10d,r10b
    0.11  mov r10,QWORD PTR [rdx+r10*8]
    0.11  cmp r10,0x0
    0.11  jne L12
    0.05  shr ecx,0x18
    0.05  movzx eax,cl
    0.05  sub r9,0x1
    0.05  cmp rax,r8
    0.05  jb L2
          jmp L15
L12:
    0.05  add rax,0x1
    0.05  sub r9,0x1
    0.05  cmp rax,r8
    0.05  jb L2
          jmp L15
L13:
    0.10  shr ecx,0x18
    0.10  movzx eax,cl
    0.10  sub r9,0x1
    0.10  cmp rax,r8
    0.10  jb L2
          jmp L15
L14:
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdx
       ·  mov rdx,rsi
       ·  jmp L16
L15:
          mov r15,QWORD PTR [rsp]
          mov rax,rdx
          mov rdx,rsi
L16:
       ·  add rsp,0x8
       ·  ret
L17:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp rcx,0xff
       ·  seta r10b
       ·  and eax,r10d
       ·  ret
L18:
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  je L20
       ·  mov r10,rcx
       ·  shl r10,0x3
       ·  cmp r10,0x0
       ·  je L20
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L19
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  jbe L20
          mov eax,0x0
          jmp L21
L19:
          mov eax,0x0
          jmp L21
L20:
       ·  mov eax,0x1
L21:
       ·  ret
a call starts here:
       ·  call L18
       ·  cmp eax,0x0
       ·  jne L22
          ud2
L22:
       ·  call L17
       ·  cmp eax,0x0
       ·  jne L1
          ud2
```

`instructions` in bench/programs.toml is 24.26 for this machine code.
