# grep_word: a search for a pattern with a word in it

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

How many lines have the word `cat` in them, as `grep -cw cat` says, where `cats` is another word. The program only has the pattern, `\bcat\b`. The search looks for `cat` with vector registers, 64 places in a round, and where it is, two automata look at the letters around it, whose tables the compiler makes. The theorem says that the count is that of the lines with the pattern in them. C has `memmem` of its library, `memchr`, and tests for the letters that were written by hand, and takes about twice as long. Rust goes through all words of all lines. **This was written for older machine code, with 3.43 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.73 (0.71–0.77) | 1.31 (1.24–1.36) | 1.35 (1.34–1.38) | 5.14 (4.36–6.00) |
| 524,288 | 1.07 (1.06–1.09) | 1.86 (1.84–1.89) | 1.85 (1.82–1.88) | 9.29 (8.98–9.34) |
| 16,777,216 | 1.34 (1.29–1.34) | 2.10 (2.07–2.22) | 2.21 (2.18–2.27) | 9.46 (8.82–9.61) |
| instructions | 8.33 | 6.62 | 6.62 | 27.71 |
| bytes of code | 4238 | 198 | 190 | 367 |

## Heather

```heather
// How many lines have the word `cat` in them, as `grep -cw cat` says. `cats` is another word.
import std::text::regex::near_tables;
import std::text::regex::spelling;
import native::find;

fn cat → Pattern { Pattern::of("\\bcat\\b").utf8() }

// The search looks for two letters of a match at 64 places in a round. Where they are, two automata look at the letters around
// them. The compiler chooses the letters from the pattern, and makes the tables.
fn grep_word(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()) → u64 { cat.count_near(Refl(), xs, n, fits) }

// The lines are those with the pattern in them, and no other: `Pattern::grep_iff`.
theorem grep_word_is(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()):
    grep_word(xs, n, fits).toNat() = cat.grep(xs.take(n.toNat())).len()
{
    cat.count_near_is(Refl(), xs, n, fits)
}

// It looks for the `c` and the `a` beside it, and then no letter before them has to be read but one.
theorem looks_for_ca: cat.plan().cut = 0 ∧ cat.marks().gap.toNat() = 1 { ⟨Refl(), Refl()⟩ }
```

## C

```c
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static int in_word(uint8_t x) { return (x >= '0' && x <= '9') || (x >= 'A' && x <= 'Z') || x == '_' || (x >= 'a' && x <= 'z'); }

/* Lines with \bcat\b in them. */
size_t grep_word(const uint8_t *xs, size_t n) {
    const uint8_t *at = xs, *end = xs + n;
    size_t count = 0;
    while ((at = memmem(at, end - at, "cat", 3))) {
        if ((at == xs || !in_word(at[-1])) && (at + 3 == end || !in_word(at[3]))) {
            count++;
            at = memchr(at, '\n', end - at);
            if (!at) break;
        } else at++;
    }
    return count;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
          add DWORD PTR [rcx],eax                            ·  push r13
          add DWORD PTR [rcx],eax                            ·  movabs r13,0x3ffffff43ffffff
          add DWORD PTR [rcx],eax                            ·  push r12
          add DWORD PTR [rcx],eax                            ·  xor r12d,r12d
          add DWORD PTR [rcx],eax                            ·  push rbp
          add BYTE PTR [rcx],al                              ·  mov rbp,rdi
          add DWORD PTR [rcx],eax                            ·  push rbx
          add DWORD PTR [rcx],eax                            ·  lea rbx,[rdi+rsi*1]
          add DWORD PTR [rcx],eax                            ·  sub rsp,0x8
          add DWORD PTR [rcx],eax                            ·  xchg ax,ax
          add DWORD PTR [rcx],eax                     L1:
          add DWORD PTR [rcx],eax                         0.01  mov rsi,rbx
          add DWORD PTR [rcx],eax                         0.01  mov ecx,0x3
          add DWORD PTR [rcx],eax                         0.01  mov edx,0x490050
          add DWORD PTR [rcx],eax                         0.01  sub rsi,rdi
          add DWORD PTR [rcx],eax                         0.01  call <__memmem>
          add DWORD PTR [rcx],eax                         0.01  mov rdi,rax
          add DWORD PTR [rcx],eax                         0.01  test rax,rax
          add DWORD PTR [rcx],eax                         0.01  je L6
          add DWORD PTR [rcx],eax                         0.01  cmp rbp,rdi
          add DWORD PTR [rcx],eax                         0.01  je L4
          add DWORD PTR [rcx],eax                         0.01  movzx eax,BYTE PTR [rdi-0x1]
          add DWORD PTR [rcx],eax                         0.01  cmp al,0x39
          add DWORD PTR [rcx],eax                         0.01  jbe L3
          add DWORD PTR [rcx],eax                            ·  sub eax,0x41
          add DWORD PTR [rcx],eax                            ·  cmp al,0x39
          add DWORD PTR [rcx],eax                            ·  ja L4
          add DWORD PTR [rcx],eax                            ·  bt r13,rax
          add DWORD PTR [rcx],eax                            ·  jae L4
          add DWORD PTR [rcx],eax                     L2:
          add DWORD PTR [rcx],eax                            ·  add rdi,0x1
          add DWORD PTR [rcx],eax                            ·  jmp L1
          add DWORD PTR [rcx],eax                               nop DWORD PTR [rax]
          add DWORD PTR [rcx],eax                     L3:
          add DWORD PTR [rcx],eax                            ·  cmp al,0x2f
          add DWORD PTR [rcx],eax                            ·  ja L2
          add DWORD PTR [rcx],eax                     L4:
          add DWORD PTR [rcx],eax                            ·  lea rax,[rdi+0x3]
          add DWORD PTR [rcx],eax                            ·  cmp rbx,rax
          add DWORD PTR [rcx],eax                            ·  je L5
          add DWORD PTR [rcx],eax                            ·  movzx eax,BYTE PTR [rdi+0x3]
          add DWORD PTR [rcx],eax                            ·  cmp al,0x39
          add DWORD PTR [rcx],eax                            ·  jbe L7
          add DWORD PTR [rcx],eax                            ·  sub eax,0x41
          add DWORD PTR [rcx],eax                            ·  cmp al,0x39
          add DWORD PTR [rcx],eax                            ·  ja L5
          add DWORD PTR [rcx],eax                            ·  bt r13,rax
          add DWORD PTR [rcx],eax                            ·  jb L2
          add DWORD PTR [rcx],eax                               nop WORD PTR [rax+rax*1+0x0]
          add DWORD PTR [rcx],eax                     L5:
          add DWORD PTR [rcx],eax                            ·  mov rdx,rbx
          add DWORD PTR [rcx],eax                            ·  mov esi,0xa
          add DWORD PTR [rcx],eax                            ·  add r12,0x1
          add DWORD PTR [rcx],eax                            ·  sub rdx,rdi
          add DWORD PTR [rcx],eax                            ·  call <_init+0x60>
          add DWORD PTR [rcx],eax                            ·  mov rdi,rax
          add DWORD PTR [rcx],eax                            ·  test rax,rax
          add DWORD PTR [rcx],eax                            ·  jne L1
          add DWORD PTR [rcx],eax                     L6:
          add DWORD PTR [rcx],eax                            ·  add rsp,0x8
          add DWORD PTR [rcx],eax                            ·  mov rax,r12
          add DWORD PTR [rcx],eax                            ·  pop rbx
          add DWORD PTR [rcx],eax                            ·  pop rbp
          add DWORD PTR [rcx],eax                            ·  pop r12
          add DWORD PTR [rcx],eax                            ·  pop r13
          add DWORD PTR [rcx],eax                            ·  ret
          add DWORD PTR [rcx],eax                               cs nop WORD PTR [rax+rax*1+0x0]
          add DWORD PTR [rcx],eax                     L7:
          add DWORD PTR [rcx],eax                            ·  cmp al,0x2f
          add DWORD PTR [rcx],eax                            ·  jbe L5
          add DWORD PTR [rcx],eax                               jmp L2
          add DWORD PTR [rcx],eax                               cs nop WORD PTR [rax+rax*1+0x0]
          add DWORD PTR [rcx],eax                         0.01  in .plt
          add DWORD PTR [rcx],eax                         6.22  in __memmem
          add DWORD PTR [rcx],eax                         0.05  in __memchr_evex_rtm
          add DWORD PTR [rcx],eax                         0.15  in __memcmp_evex_movbe
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add DWORD PTR [rcx],eax
          add BYTE PTR [rax],al
          add BYTE PTR [rax],al
          add al,BYTE PTR [rax]
          add al,BYTE PTR [rax]
          add eax,0x5050505
          add eax,0x5050505
          add BYTE PTR [rip+0x5050505],al
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x3030305
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rip+0x5050505]
          add eax,0x3030305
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
          add eax,DWORD PTR [rip+0x3050505]
          add eax,0x3010304
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rdx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,DWORD PTR [rbx]
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x5050505
          add eax,0x505
          add BYTE PTR [rax],al
          (bad)
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],bl
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],bl
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rax+rax*1],ah
          (bad)
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rdx],ch
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rax],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rsi],al
          add BYTE PTR [rax],al
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax],bl
          add BYTE PTR [rax+rax*1],cl
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          adc al,BYTE PTR [rax]
          sbb BYTE PTR [rax],al
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          adc al,BYTE PTR [rax]
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
          sbb BYTE PTR [rax],al
L1:
    0.04  sub rsp,0x20
    0.04  mov rax,QWORD PTR [rsp+0x40]
    0.04  sub rax,0x40
    0.04  movq xmm0,rdi
    0.04  punpcklbw xmm0,xmm0
    0.04  punpcklwd xmm0,xmm0
    0.04  pshufd xmm0,xmm0,0x0
    0.04  movq xmm1,rsi
    0.04  punpcklbw xmm1,xmm1
    0.04  punpcklwd xmm1,xmm1
    0.04  pshufd xmm1,xmm1,0x0
    0.04  movq xmm2,rdx
    0.04  punpcklbw xmm2,xmm2
    0.04  punpcklwd xmm2,xmm2
    0.04  pshufd xmm2,xmm2,0x0
    0.04  movq xmm3,rcx
    0.04  punpcklbw xmm3,xmm3
    0.04  punpcklwd xmm3,xmm3
    0.04  pshufd xmm3,xmm3,0x0
    0.04  movq xmm4,r8
    0.04  punpcklbw xmm4,xmm4
    0.04  punpcklwd xmm4,xmm4
    0.04  pshufd xmm4,xmm4,0x0
    0.04  movq xmm5,r9
    0.04  punpcklbw xmm5,xmm5
    0.04  punpcklwd xmm5,xmm5
    0.04  pshufd xmm5,xmm5,0x0
    0.04  mov QWORD PTR [rsp],rdx
    0.04  mov QWORD PTR [rsp+0x8],rcx
    0.04  mov QWORD PTR [rsp+0x10],r8
    0.04  mov QWORD PTR [rsp+0x18],r9
    0.04  mov rcx,QWORD PTR [rsp+0x40]
    0.04  mov rdx,QWORD PTR [rsp+0x48]
    0.04  mov r8,QWORD PTR [rsp+0x28]
    0.04  mov r9,QWORD PTR [rsp+0x30]
    0.04  cmp rcx,0x40
    0.04  jb L6
L2:
    0.05  cmp rdx,rax
    0.05  ja L5
    0.02  mov r10,rax
    0.02  sub r10,rdx
    0.02  cmp r8,r10
    0.02  ja L4
    0.02  movdqu xmm6,XMMWORD PTR [r9+rdx*1]
    0.02  movdqu xmm7,XMMWORD PTR [r9+rdx*1+0x10]
    0.02  movdqu xmm8,XMMWORD PTR [r9+rdx*1+0x20]
    0.02  movdqu xmm9,XMMWORD PTR [r9+rdx*1+0x30]
    0.02  lea r10,[rdx+r8*1]
    0.02  movdqu xmm10,XMMWORD PTR [r9+r10*1]
    0.02  movdqu xmm11,XMMWORD PTR [r9+r10*1+0x10]
    0.02  movdqu xmm12,XMMWORD PTR [r9+r10*1+0x20]
    0.02  movdqu xmm13,XMMWORD PTR [r9+r10*1+0x30]
    0.02  pand xmm6,xmm0
    0.02  pand xmm7,xmm0
    0.02  pand xmm8,xmm0
    0.02  pand xmm9,xmm0
    0.02  paddb xmm6,xmm1
    0.02  paddb xmm7,xmm1
    0.02  paddb xmm8,xmm1
    0.02  paddb xmm9,xmm1
    0.02  movdqa xmm14,xmm2
    0.02  pcmpgtb xmm14,xmm6
    0.02  movdqa xmm6,xmm2
    0.02  pcmpgtb xmm6,xmm7
    0.02  movdqa xmm7,xmm2
    0.02  pcmpgtb xmm7,xmm8
    0.02  movdqa xmm8,xmm2
    0.02  pcmpgtb xmm8,xmm9
    0.02  pand xmm10,xmm3
    0.02  pand xmm11,xmm3
    0.02  pand xmm12,xmm3
    0.02  pand xmm13,xmm3
    0.02  paddb xmm10,xmm4
    0.02  paddb xmm11,xmm4
    0.02  paddb xmm12,xmm4
    0.02  paddb xmm13,xmm4
    0.02  movdqa xmm9,xmm5
    0.02  pcmpgtb xmm9,xmm10
    0.02  movdqa xmm10,xmm5
    0.02  pcmpgtb xmm10,xmm11
    0.02  movdqa xmm11,xmm5
    0.02  pcmpgtb xmm11,xmm12
    0.02  movdqa xmm12,xmm5
    0.02  pcmpgtb xmm12,xmm13
    0.02  pand xmm14,xmm9
    0.02  pand xmm6,xmm10
    0.02  pand xmm7,xmm11
    0.02  pand xmm8,xmm12
    0.02  por xmm14,xmm6
    0.02  por xmm14,xmm7
    0.02  por xmm14,xmm8
    0.02  pmovmskb r10d,xmm14
    0.02  cmp r10d,0x0
    0.02  jne L3
    0.01  add rdx,0x40
    0.01  cmp rcx,0x40
    0.01  jae L2
          jmp L6
L3:
    0.01  mov QWORD PTR [rsp+0x40],rcx
    0.01  mov QWORD PTR [rsp+0x28],r8
    0.01  mov QWORD PTR [rsp+0x30],r9
    0.01  mov rax,rdx
    0.01  mov rdx,QWORD PTR [rsp]
    0.01  mov rcx,QWORD PTR [rsp+0x8]
    0.01  mov r8,QWORD PTR [rsp+0x10]
    0.01  mov r9,QWORD PTR [rsp+0x18]
    0.01  jmp L7
L4:
          mov QWORD PTR [rsp+0x40],rcx
          mov QWORD PTR [rsp+0x28],r8
          mov QWORD PTR [rsp+0x30],r9
          mov rax,rdx
          mov rdx,QWORD PTR [rsp]
          mov rcx,QWORD PTR [rsp+0x8]
          mov r8,QWORD PTR [rsp+0x10]
          mov r9,QWORD PTR [rsp+0x18]
          jmp L7
L5:
    0.03  mov QWORD PTR [rsp+0x40],rcx
    0.03  mov QWORD PTR [rsp+0x28],r8
    0.03  mov QWORD PTR [rsp+0x30],r9
    0.03  mov rax,rdx
    0.03  mov rdx,QWORD PTR [rsp]
    0.03  mov rcx,QWORD PTR [rsp+0x8]
    0.03  mov r8,QWORD PTR [rsp+0x10]
    0.03  mov r9,QWORD PTR [rsp+0x18]
    0.03  jmp L7
L6:
          mov QWORD PTR [rsp+0x40],rcx
          mov QWORD PTR [rsp+0x28],r8
          mov QWORD PTR [rsp+0x30],r9
          mov rax,rdx
          mov rdx,QWORD PTR [rsp]
          mov rcx,QWORD PTR [rsp+0x8]
          mov r8,QWORD PTR [rsp+0x10]
          mov r9,QWORD PTR [rsp+0x18]
L7:
    0.04  mov r10,QWORD PTR [rsp+0x40]
    0.04  cmp r10,0x40
    0.04  jb L8
    0.04  sub r10,0x40
    0.04  cmp rax,r10
    0.04  ja L8
    0.01  sub r10,rax
    0.01  mov r11,QWORD PTR [rsp+0x28]
    0.01  cmp r11,r10
    0.01  ja L8
    0.01  mov r10,QWORD PTR [rsp+0x30]
    0.01  movdqu xmm0,XMMWORD PTR [r10+rax*1]
    0.01  movdqu xmm1,XMMWORD PTR [r10+rax*1+0x10]
    0.01  movdqu xmm2,XMMWORD PTR [r10+rax*1+0x20]
    0.01  movdqu xmm3,XMMWORD PTR [r10+rax*1+0x30]
    0.01  add r11,rax
    0.01  movdqu xmm4,XMMWORD PTR [r10+r11*1]
    0.01  movdqu xmm5,XMMWORD PTR [r10+r11*1+0x10]
    0.01  movdqu xmm6,XMMWORD PTR [r10+r11*1+0x20]
    0.01  movdqu xmm7,XMMWORD PTR [r10+r11*1+0x30]
    0.01  movq xmm8,rdi
    0.01  punpcklbw xmm8,xmm8
    0.01  punpcklwd xmm8,xmm8
    0.01  pshufd xmm8,xmm8,0x0
    0.01  pand xmm0,xmm8
    0.01  pand xmm1,xmm8
    0.01  pand xmm2,xmm8
    0.01  pand xmm3,xmm8
    0.01  movq xmm8,rsi
    0.01  punpcklbw xmm8,xmm8
    0.01  punpcklwd xmm8,xmm8
    0.01  pshufd xmm8,xmm8,0x0
    0.01  paddb xmm0,xmm8
    0.01  paddb xmm1,xmm8
    0.01  paddb xmm2,xmm8
    0.01  paddb xmm3,xmm8
    0.01  movq xmm8,rdx
    0.01  punpcklbw xmm8,xmm8
    0.01  punpcklwd xmm8,xmm8
    0.01  pshufd xmm8,xmm8,0x0
    0.01  movdqa xmm9,xmm8
    0.01  pcmpgtb xmm9,xmm0
    0.01  movdqa xmm0,xmm8
    0.01  pcmpgtb xmm0,xmm1
    0.01  movdqa xmm1,xmm8
    0.01  pcmpgtb xmm1,xmm2
    0.01  pcmpgtb xmm8,xmm3
    0.01  movq xmm2,rcx
    0.01  punpcklbw xmm2,xmm2
    0.01  punpcklwd xmm2,xmm2
    0.01  pshufd xmm2,xmm2,0x0
    0.01  pand xmm4,xmm2
    0.01  pand xmm5,xmm2
    0.01  pand xmm6,xmm2
    0.01  pand xmm7,xmm2
    0.01  movq xmm2,r8
    0.01  punpcklbw xmm2,xmm2
    0.01  punpcklwd xmm2,xmm2
    0.01  pshufd xmm2,xmm2,0x0
    0.01  paddb xmm4,xmm2
    0.01  paddb xmm5,xmm2
    0.01  paddb xmm6,xmm2
    0.01  paddb xmm7,xmm2
    0.01  movq xmm2,r9
    0.01  punpcklbw xmm2,xmm2
    0.01  punpcklwd xmm2,xmm2
    0.01  pshufd xmm2,xmm2,0x0
    0.01  movdqa xmm3,xmm2
    0.01  pcmpgtb xmm3,xmm4
    0.01  movdqa xmm4,xmm2
    0.01  pcmpgtb xmm4,xmm5
    0.01  movdqa xmm5,xmm2
    0.01  pcmpgtb xmm5,xmm6
    0.01  pcmpgtb xmm2,xmm7
    0.01  pand xmm9,xmm3
    0.01  pand xmm0,xmm4
    0.01  pand xmm1,xmm5
    0.01  pand xmm8,xmm2
    0.01  pmovmskb ecx,xmm9
    0.01  pmovmskb edx,xmm0
    0.01  shl rdx,0x10
    0.01  or rcx,rdx
    0.01  pmovmskb edx,xmm1
    0.01  shl rdx,0x20
    0.01  or rcx,rdx
    0.01  pmovmskb edx,xmm8
    0.01  shl rdx,0x30
    0.01  or rcx,rdx
    0.01  mov edx,0x40
    0.01  bsf rdx,rcx
    0.01  add rax,rdx
L8:
    0.04  add rsp,0x20
    0.04  ret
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
L9:
    0.04  sub rsp,0x8
    0.04  mov QWORD PTR [rsp],r15
    0.04  mov rax,QWORD PTR [rsp+0x28]
    0.04  mov r10,QWORD PTR [rsp+0x20]
    0.04  mov r11,QWORD PTR [rsp+0x10]
    0.04  cmp rax,r10
    0.04  jae L14
L10:
    0.09  cmp r8,r9
    0.09  jae L13
    0.05  movzx r15d,BYTE PTR [r11+rax*1]
    0.05  cmp r15,rsi
    0.05  jae L12
    0.05  movzx r15d,BYTE PTR [rdi+r15*1]
    0.05  add r9,r15
    0.05  cmp r9,rcx
    0.05  jae L11
    0.05  movzx r9d,WORD PTR [rdx+r9*2]
    0.05  add rax,0x1
    0.05  cmp rax,r10
    0.05  jb L10
       ·  jmp L14
L11:
          add rax,0x1
          mov r9d,0x0
          cmp rax,r10
          jb L10
          jmp L14
L12:
          add rax,0x1
          mov r9d,0x0
          cmp rax,r10
          jb L10
          jmp L14
L13:
    0.04  mov rax,r9
    0.04  mov r15,QWORD PTR [rsp]
    0.04  jmp L15
L14:
       ·  mov rax,r9
       ·  mov r15,QWORD PTR [rsp]
L15:
    0.04  cmp r8,rax
    0.04  jae L18
          cmp rsi,0xa
          jbe L17
          movzx edi,BYTE PTR [rdi+0xa]
          add rax,rdi
          cmp rax,rcx
          jae L16
          movzx edx,WORD PTR [rdx+rax*2]
          mov eax,0x0
          cmp rdx,0x0
          sete al
          jmp L19
L16:
          mov eax,0x1
          jmp L19
L17:
          mov eax,0x1
          jmp L19
L18:
    0.04  mov ecx,0x0
    0.04  cmp rax,0x0
    0.04  sete cl
    0.04  mov rax,rcx
L19:
    0.04  add rsp,0x8
    0.04  ret
L20:
    0.04  sub rsp,0x8
    0.04  mov QWORD PTR [rsp],r15
    0.04  mov rax,QWORD PTR [rsp+0x20]
    0.04  mov r10,QWORD PTR [rsp+0x28]
    0.04  mov r11,QWORD PTR [rsp+0x10]
    0.04  cmp rax,r10
    0.04  jae L25
L21:
    0.04  cmp r8,r9
    0.04  jae L24
          sub r10,0x1
          movzx r15d,BYTE PTR [r11+r10*1]
          cmp r15,rsi
          jae L23
          movzx r15d,BYTE PTR [rdi+r15*1]
          add r9,r15
          cmp r9,rcx
          jae L22
          movzx r9d,WORD PTR [rdx+r9*2]
          cmp rax,r10
          jb L21
          jmp L25
L22:
          mov r9d,0x0
          cmp rax,r10
          jb L21
          jmp L25
L23:
          mov r9d,0x0
          cmp rax,r10
          jb L21
          jmp L25
L24:
    0.04  mov rax,r9
    0.04  mov r15,QWORD PTR [rsp]
    0.04  jmp L26
L25:
          mov rax,r9
          mov r15,QWORD PTR [rsp]
L26:
    0.04  cmp r8,rax
    0.04  jae L29
          cmp rsi,0xa
          jbe L28
          movzx edi,BYTE PTR [rdi+0xa]
          add rax,rdi
          cmp rax,rcx
          jae L27
          movzx edx,WORD PTR [rdx+rax*2]
          mov eax,0x0
          cmp rdx,0x0
          sete al
          jmp L30
L27:
          mov eax,0x1
          jmp L30
L28:
          mov eax,0x1
          jmp L30
L29:
    0.04  mov ecx,0x0
    0.04  cmp rax,0x0
    0.04  sete cl
    0.04  mov rax,rcx
L30:
    0.04  add rsp,0x8
    0.04  ret
L31:
       ·  sub rsp,0x90
       ·  lea rax,[rip+0xfffffffffffff796]
       ·  lea rcx,[rip+0xfffffffffffff72f]
       ·  lea r8,[rip+0xfffffffffffff628]
       ·  lea r9,[rip+0xfffffffffffff411]
       ·  lea r10,[rip+0xfffffffffffff3fa]
       ·  lea r11,[rip+0xfffffffffffff2f3]
       ·  mov QWORD PTR [rsp+0x28],r10
       ·  mov r10d,0x0
       ·  mov QWORD PTR [rsp+0x30],r11
       ·  mov r11d,0x0
       ·  mov QWORD PTR [rsp+0x38],rbp
       ·  mov QWORD PTR [rsp+0x40],r12
       ·  mov QWORD PTR [rsp+0x48],rax
       ·  mov QWORD PTR [rsp+0x50],r13
       ·  mov QWORD PTR [rsp+0x58],r14
       ·  mov QWORD PTR [rsp+0x60],r8
       ·  mov QWORD PTR [rsp+0x68],r15
       ·  mov QWORD PTR [rsp+0x70],rcx
       ·  mov QWORD PTR [rsp+0x78],r9
       ·  mov rax,QWORD PTR [rsp+0x30]
       ·  mov QWORD PTR [rsp+0x80],rax
       ·  mov QWORD PTR [rsp+0x30],rbx
       ·  mov rax,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x88],rax
       ·  mov QWORD PTR [rsp+0x28],rsi
       ·  mov rbx,r10
       ·  mov rbp,rdx
       ·  mov r12,rdi
       ·  mov r13,r10
       ·  cmp rbx,rbp
       ·  jae L47
L32:
       ·  mov edi,0xff
       ·  mov esi,0x1d
       ·  mov edx,0x81
       ·  mov ecx,0xff
       ·  mov r8d,0x1f
       ·  mov r9d,0x81
       ·  mov eax,0x1
       ·  mov QWORD PTR [rsp],rax
       ·  mov QWORD PTR [rsp+0x8],r12
       ·  mov rax,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x10],rax
       ·  mov QWORD PTR [rsp+0x18],rbp
       ·  mov QWORD PTR [rsp+0x20],rbx
       ·  call L1
       ·  mov r14,QWORD PTR [rsp+0x48]
       ·  mov rcx,QWORD PTR [rsp+0x28]
       ·  mov QWORD PTR [rsp+0x48],rcx
       ·  mov QWORD PTR [rsp+0x28],r13
       ·  mov r13,rax
       ·  cmp r13,rbp
       ·  jae L37
L33:
    0.04  cmp rbx,r13
    0.04  jae L34
    0.04  lea rax,[r13-0x1]
    0.04  movzx eax,BYTE PTR [r12+rax*1]
    0.04  movzx r9d,WORD PTR [r14+rax*2]
    0.04  mov esi,0x100
    0.04  mov ecx,0x30
    0.04  mov r8d,0x6
    0.04  mov QWORD PTR [rsp],r12
    0.04  mov rax,QWORD PTR [rsp+0x48]
    0.04  mov QWORD PTR [rsp+0x8],rax
    0.04  mov QWORD PTR [rsp+0x10],rbp
    0.04  mov QWORD PTR [rsp+0x18],r13
    0.04  mov rdi,QWORD PTR [rsp+0x60]
    0.04  mov rdx,QWORD PTR [rsp+0x70]
    0.04  call L9
    0.04  jmp L35
L34:
          movzx r9d,WORD PTR [r14+0x14]
          mov esi,0x100
          mov ecx,0x30
          mov r8d,0x6
          mov QWORD PTR [rsp],r12
          mov rax,QWORD PTR [rsp+0x48]
          mov QWORD PTR [rsp+0x8],rax
          mov QWORD PTR [rsp+0x10],rbp
          mov QWORD PTR [rsp+0x18],r13
          mov rdi,QWORD PTR [rsp+0x60]
          mov rdx,QWORD PTR [rsp+0x70]
          call L9
L35:
    0.04  movzx ecx,BYTE PTR [r12+r13*1]
    0.04  mov rdx,QWORD PTR [rsp+0x78]
    0.04  movzx r9d,WORD PTR [rdx+rcx*2]
    0.04  mov esi,0x100
    0.04  mov ecx,0xa
    0.04  mov r8d,0x2
    0.04  mov QWORD PTR [rsp],r12
    0.04  mov r10,QWORD PTR [rsp+0x48]
    0.04  mov QWORD PTR [rsp+0x8],r10
    0.04  mov QWORD PTR [rsp+0x10],rbx
    0.04  mov QWORD PTR [rsp+0x18],r13
    0.04  mov rdi,QWORD PTR [rsp+0x80]
    0.04  mov rdx,QWORD PTR [rsp+0x88]
    0.04  mov r15,rax
    0.04  call L20
    0.04  mov rcx,rax
    0.04  mov rax,r15
    0.04  mov rdx,QWORD PTR [rsp+0x78]
    0.04  and eax,ecx
    0.04  cmp al,0x0
    0.04  jne L36
    0.03  add r13,0x1
    0.03  mov edi,0xff
    0.03  mov esi,0x1d
    0.03  mov eax,0x81
    0.03  mov ecx,0xff
    0.03  mov r8d,0x1f
    0.03  mov r9d,0x81
    0.03  mov r10d,0x1
    0.03  mov QWORD PTR [rsp],r10
    0.03  mov QWORD PTR [rsp+0x8],r12
    0.03  mov rax,QWORD PTR [rsp+0x48]
    0.03  mov QWORD PTR [rsp+0x10],rax
    0.03  mov QWORD PTR [rsp+0x18],rbp
    0.03  mov QWORD PTR [rsp+0x20],r13
    0.03  mov r15,rdx
    0.03  mov rdx,r9
    0.03  call L1
    0.03  mov r13,rax
    0.03  mov rdx,r15
    0.03  mov QWORD PTR [rsp+0x78],rdx
    0.03  cmp r13,rbp
    0.03  jb L33
       ·  jmp L37
L36:
       ·  mov QWORD PTR [rsp+0x78],rdx
       ·  mov rax,r13
       ·  mov r13,QWORD PTR [rsp+0x28]
       ·  mov rcx,QWORD PTR [rsp+0x48]
       ·  mov QWORD PTR [rsp+0x28],rcx
       ·  mov QWORD PTR [rsp+0x48],r14
       ·  jmp L38
L37:
       ·  mov rax,r13
       ·  mov r13,QWORD PTR [rsp+0x28]
       ·  mov rcx,QWORD PTR [rsp+0x48]
       ·  mov QWORD PTR [rsp+0x28],rcx
       ·  mov QWORD PTR [rsp+0x48],r14
L38:
       ·  mov rcx,rax
       ·  cmp rax,rbp
       ·  jae L41
L39:
    0.05  movzx edx,BYTE PTR [r12+rax*1]
    0.05  cmp dl,0xa
    0.05  je L40
    0.05  add rax,0x1
    0.05  cmp rax,rbp
    0.05  jb L39
          jmp L41
L40:
       ·  mov rdx,rcx
       ·  mov rcx,rax
       ·  mov rax,rdx
       ·  jmp L42
L41:
       ·  mov rdx,rcx
       ·  mov rcx,rax
       ·  mov rax,rdx
L42:
       ·  cmp rcx,rbp
       ·  jae L45
       ·  cmp rax,rbp
       ·  jae L44
       ·  add rcx,0x1
       ·  cmp rbx,rcx
       ·  jae L43
       ·  add r13,0x1
       ·  mov rbx,rcx
       ·  cmp rbx,rbp
       ·  jb L32
          jmp L47
L43:
          mov rbx,rbp
          cmp rbx,rbp
          jb L32
          jmp L47
L44:
          mov rbx,rbp
          cmp rbx,rbp
          jb L32
          jmp L47
L45:
       ·  cmp rax,rbp
       ·  jae L46
          add r13,0x1
          mov rbx,rbp
          cmp rbx,rbp
          jb L32
          jmp L47
L46:
       ·  mov rbx,rbp
       ·  cmp rbx,rbp
       ·  jb L32
L47:
       ·  mov rbx,QWORD PTR [rsp+0x30]
       ·  mov rbp,QWORD PTR [rsp+0x38]
       ·  mov r12,QWORD PTR [rsp+0x40]
       ·  mov r14,QWORD PTR [rsp+0x58]
       ·  mov r15,QWORD PTR [rsp+0x68]
       ·  mov rax,r13
       ·  mov r13,QWORD PTR [rsp+0x50]
       ·  add rsp,0x90
       ·  ret
L48:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L48
       ·  cmp eax,0x0
       ·  jne L31
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 8.33 for this machine code.
