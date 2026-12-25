# grep_count: a search for a pattern, whose table the compiler makes

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

How many lines have `[0-9]+\.[0-9]+` in them. The program only has the pattern. The compiler makes the table of the automaton from it, and the theorem says that the count is that of the lines with the pattern in them. C has a table that was written by hand, and Rust a `match`. Each byte waits for the load before it, so the chain decides: an addition and a load here, and only a load for gcc, which puts the address of the table into the instruction. Code that runs at any address can't do that. Two more tests in each round, whether the row is the last one and whether the place is inside the table, cost little.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 6.10 (6.09–6.11) | 5.14 (4.95–5.21) | 5.22 (5.00–5.23) | 4.48 (4.37–4.49) |
| 524,288 | 6.15 (6.00–6.18) | 5.22 (5.13–5.28) | 5.23 (5.14–5.27) | 4.89 (4.82–5.02) |
| 16,777,216 | 6.29 (6.26–6.35) | 5.42 (5.38–5.43) | 5.38 (5.31–5.43) | 5.29 (5.25–5.48) |
| instructions | 11.24 | 9.30 | 9.30 | 17.40 |
| bytes of code | 718 | 86 | 86 | 155 |

## Heather

```heather
// How many lines have a number with a point in them, as `grep -cE '[0-9]+\.[0-9]+'` says.
import std::text::regex::grep;

fn digits → Regex { Regex::Seq(Regex::Range(48, 57), Regex::Star(Regex::Range(48, 57))) }

fn number → Pattern { Pattern::Plain(Regex::Seq(digits, Regex::Seq(Regex::Range(46, 46), digits))) }

// The compiler makes the table, from the pattern.
fn class → List<u8> { number.table().class }

fn next → List<u16> { number.table().next }

fn grep_count(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()) → u64 { count_lines(class, next, 4, xs, n, fits) }

// The lines are those with the pattern in them, and no other: `Pattern::grep_iff`.
theorem grep_count_is(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()):
    grep_count(xs, n, fits).toNat() = number.grep(xs.take(n.toNat())).len()
{
    number.count_is(Refl(), 4, Refl(), xs, n, fits)
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* The automaton of [0-9]+\.[0-9]+ by hand: what kind of byte each is, and where each state goes. */
enum { OTHER, NEWLINE, POINT, DIGIT, KINDS };
enum { START, NUMBER, AFTER_POINT, FOUND, STATES };
static const uint8_t kind[256] = { ['\n'] = NEWLINE, ['.'] = POINT, ['0' ... '9'] = DIGIT };
static const uint8_t next[STATES][KINDS] = {
    [START] = { START, START, START, NUMBER },
    [NUMBER] = { START, START, AFTER_POINT, NUMBER },
    [AFTER_POINT] = { START, START, START, FOUND },
    [FOUND] = { FOUND, START, FOUND, FOUND },
};

size_t grep_count(const uint8_t *xs, size_t n) {
    size_t count = 0;
    uint8_t state = START;
    for (size_t i = 0; i < n; i++) {
        uint8_t k = kind[xs[i]];
        if (state == FOUND && k == NEWLINE) count++;
        state = next[state][k];
    }
    return state == FOUND ? count + 1 : count;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                       gcc -O2
          add eax,DWORD PTR [rbx]                    ·  test rsi,rsi
          add eax,DWORD PTR [rbx]                    ·  je L3
          add eax,DWORD PTR [rbx]                    ·  add rsi,rdi
          add eax,DWORD PTR [rbx]                    ·  xor eax,eax
          add eax,DWORD PTR [rbx]                    ·  xor ecx,ecx
          add BYTE PTR [rbx],al                      ·  nop DWORD PTR [rax+0x0]
          add eax,DWORD PTR [rbx]             L1:
          add eax,DWORD PTR [rbx]                 1.00  movzx edx,BYTE PTR [rdi]
          add eax,DWORD PTR [rbx]                 1.00  movzx edx,BYTE PTR [rdx+0x496040]
          add eax,DWORD PTR [rbx]                 1.00  cmp al,0x3
          add eax,DWORD PTR [rbx]                 1.00  jne L2
          add eax,DWORD PTR [rbx]                 0.32  cmp dl,0x1
          add eax,DWORD PTR [rbx]                 0.32  sete r8b
          add eax,DWORD PTR [rbx]                 0.32  cmp r8b,0x1
          add eax,DWORD PTR [rbx]                 0.32  sbb rcx,0xffffffffffffffff
          add eax,DWORD PTR [rbx]             L2:
          add eax,DWORD PTR [rbx]                 1.00  add rdi,0x1
          add eax,DWORD PTR [rbx]                 1.00  movzx eax,BYTE PTR [rdx+rax*4+0x496020]
          add eax,DWORD PTR [rbx]                 1.00  cmp rsi,rdi
          add eax,DWORD PTR [rbx]                 1.00  jne L1
          add eax,DWORD PTR [rbx]                    ·  cmp al,0x3
          add eax,DWORD PTR [rbx]                    ·  sete al
          add eax,DWORD PTR [rbx]                    ·  movzx eax,al
          add DWORD PTR [rbx],eax                    ·  add rcx,rax
          add al,BYTE PTR [rdx]                      ·  mov rax,rcx
          add al,BYTE PTR [rdx]                      ·  ret
          add al,BYTE PTR [rdx]                         nop DWORD PTR [rax]
          add al,BYTE PTR [rdx]               L3:
          add al,BYTE PTR [rdx]                         xor ecx,ecx
          add eax,DWORD PTR [rbx]                       mov rax,rcx
          add eax,DWORD PTR [rbx]                       ret
          add eax,DWORD PTR [rbx]                       cs nop WORD PTR [rax+rax*1+0x0]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add al,0x0
          add al,0x0
          or BYTE PTR [rax],al
          add al,0x0
          add al,0x0
          or al,0x0
          or BYTE PTR [rax],al
          add al,0x0
          add al,0x0
          add al,0x0
          adc BYTE PTR [rax],al
          add al,0x0
          add BYTE PTR [rax],al
          adc al,0x0
          adc al,0x0
          adc al,0x0
          add BYTE PTR [rax],al
          adc al,0x0
          adc al,0x0
          adc al,0x0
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
L1:
       ·  lea rax,[rip+0xffffffffffffffad]
       ·  lea rcx,[rip+0xfffffffffffffea6]
       ·  mov esi,0x0
       ·  mov r8d,0x0
       ·  cmp rsi,rdx
       ·  jae L17
L2:
    0.01  mov r9d,0x4
    0.01  mov r10,rsi
    0.01  cmp rsi,rdx
    0.01  jae L6
L3:
    1.01  cmp r9,0x0
    1.01  je L5
    1.00  movzx r11d,BYTE PTR [rdi+rsi*1]
    1.00  movzx r11d,BYTE PTR [rcx+r11*1]
    1.00  add r9,r11
    1.00  cmp r9,0x18
    1.00  jae L4
    1.00  movzx r9d,WORD PTR [rax+r9*2]
    1.00  add rsi,0x1
    1.00  cmp rsi,rdx
    1.00  jb L3
       ·  jmp L6
L4:
          add rsi,0x1
          mov r9d,0x0
          cmp rsi,rdx
          jb L3
          jmp L6
L5:
    0.01  mov r11,rsi
    0.01  mov rsi,r10
    0.01  mov r10,r11
    0.01  jmp L7
L6:
       ·  mov r11,rsi
       ·  mov rsi,r10
       ·  mov r10,r11
L7:
    0.01  cmp r9,0x0
    0.01  jne L8
    0.01  mov r9,r10
    0.01  jmp L14
L8:
       ·  cmp rsi,r10
       ·  jae L13
       ·  cmp r10,rdx
       ·  ja L12
       ·  lea r11,[r10-0x1]
       ·  movzx r11d,BYTE PTR [rdi+r11*1]
       ·  cmp r11b,0xa
       ·  jne L9
          mov r9,rsi
          jmp L14
L9:
       ·  movzx r11d,BYTE PTR [rcx+0xa]
       ·  add r9,r11
       ·  cmp r9,0x18
       ·  jae L11
       ·  movzx r9d,WORD PTR [rax+r9*2]
       ·  cmp r9,0x0
       ·  jne L10
          mov r9,r10
          jmp L14
L10:
       ·  mov r9,rsi
       ·  jmp L14
L11:
          mov r9,r10
          jmp L14
L12:
          mov r9,rsi
          jmp L14
L13:
          mov r9,rsi
L14:
    0.01  cmp rsi,r9
    0.01  jae L16
    0.01  cmp r9,rdx
    0.01  ja L15
    0.01  add r8,0x1
    0.01  mov rsi,r9
    0.01  cmp rsi,rdx
    0.01  jb L2
          jmp L17
L15:
          mov rsi,rdx
          cmp rsi,rdx
          jb L2
          jmp L17
L16:
       ·  mov rsi,rdx
       ·  cmp rsi,rdx
       ·  jb L2
L17:
       ·  mov rax,r8
       ·  ret
L18:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L18
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 11.24 for this machine code.
