# crc32: a table of constants, and a load that waits for another

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, since each byte waits for the load before it. The table comes from the caller, because the compiler refuses a table of constants.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 7.83 (8.00) | 7.79 (7.85) | 7.80 (7.86) | 7.41 (7.84) |
| 524,288 | 7.97 (8.12) | 7.94 (7.96) | 7.98 (8.23) | 7.96 (8.09) |
| 16,777,216 | 8.05 (8.49) | 8.06 (8.15) | 8.19 (8.29) | 8.07 (8.13) |
| instructions | 14.06 | 9.03 | 9.03 | 6.55 |
| bytes of code | 114 | 51 | 51 | 132 |

The compiler refuses `crc32`:

```
it has a table of constants
```

## Heather, `crc32_lent` is measured

```heather
// CRC-32 with a table of 256 words.
import std::word;
import std::data::list::list;

// One step of the polynomial. An entry of the table takes eight.
fn crc_step(c: u32) → u32 { if c & 1 == 0 { c >> 1 } else { (c >> 1) ⊕ 0xedb88320 } }

fn crc_entry(k: Nat) → u32 {
    let mut c = BitVec::ofNat(k);
    for _ in 8 {
        c := crc_step(c);
    }
    c
}

fn crc_table → List<u32> { map(range(256), crc_entry) }

fn crc32(xs: List<u8>) → u32 {
    let mut crc: u32 = BitVec::all_ones();
    for x in xs {
        crc := (crc >> 8) ⊕ crc_table()[crc.resize(8) ⊕ x];
    }
    crc.complement()
}

// The same with a table that the caller has.
fn crc32_lent(table: List<u32>, xs: List<u8>, full: 256 <= len(table)) → u32 {
    let mut crc: u32 = BitVec::all_ones();
    for x in xs {
        crc := (crc >> 8) ⊕ table[crc.resize(8) ⊕ x];
    }
    crc.complement()
}

// With the table that `crc_table` computes, the two are the same function.
theorem crc32_lent_same(xs: List<u8>, full: 256 <= len(crc_table())): crc32_lent(crc_table(), xs, full) == crc32(xs) { Refl() }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* One step of the polynomial. An entry of the table takes eight. */
#define STEP(c) ((c) >> 1 ^ ((c) & 1 ? 0xedb88320u : 0))
static uint32_t table[256];
__attribute__((constructor)) static void fill(void) {
    for (uint32_t k = 0; k < 256; k++) {
        uint32_t c = k;
        for (int i = 0; i < 8; i++) c = STEP(c);
        table[k] = c;
    }
}

uint32_t crc32(const uint8_t *xs, size_t n) {
    uint32_t crc = 0xffffffff;
    for (size_t i = 0; i < n; i++) crc = crc >> 8 ^ table[(crc ^ xs[i]) & 0xff];
    return ~crc;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  test rsi,rsi
       ·  mov rax,0x0                               ·  je L2
       ·  movabs rsi,0xffffffff                     ·  add rsi,rdi
L2:                                                 ·  mov eax,0xffffffff
    1.00  cmp rax,rcx                               ·  nop DWORD PTR [rax]
    1.00  jae L3                             L1:
    1.00  mov r8,rax                             1.00  mov edx,eax
    1.00  add r8,0x1                             1.00  xor al,BYTE PTR [rdi]
    1.00  movzx eax,BYTE PTR [rdx+rax*1]         1.00  add rdi,0x1
    1.00  mov r9,rsi                             1.00  movzx eax,al
    1.00  shr r9d,0x8                            1.00  shr edx,0x8
    1.00  xor esi,eax                            1.00  xor edx,DWORD PTR [rax*4+0x4e3d40]
    1.00  movzx eax,sil                          1.00  mov eax,edx
    1.00  mov eax,DWORD PTR [rdi+rax*4]          1.00  cmp rsi,rdi
    1.00  xor r9d,eax                            1.00  jne L1
    1.00  mov rax,r8                                ·  not eax
    1.00  mov rsi,r9                                ·  ret
    1.00  jmp L2                                       nop
L3:                                          L2:
       ·  mov rax,rsi                                  xor eax,eax
       ·  not eax                                      ret
       ·  ret                                          cs nop WORD PTR [rax+rax*1+0x0]
L4:                                                    nop DWORD PTR [rax]
       ·  mov rax,0xff
       ·  mov r10,0x0
       ·  cmp rax,rsi
       ·  setb r10b
       ·  mov rax,r10
       ·  ret
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `4ee52f779e2d50c2` for this machine code.
