# crc32: a table of constants, and a load that waits for another

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, since each byte waits for the load before it. The table is computed in the source, stands in front of the code, and is found once, before the loop. **This was written for older machine code, with 10.03 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 7.98 (7.50–8.01) | 7.68 (7.56–7.78) | 7.87 (7.53–8.01) | 7.84 (7.53–8.03) |
| 524,288 | 8.09 (8.07–8.10) | 8.11 (8.04–8.12) | 8.11 (7.65–8.12) | 7.97 (7.78–8.05) |
| 16,777,216 | 8.16 (8.15–8.16) | 8.18 (7.67–8.22) | 8.21 (8.18–8.24) | 8.25 (8.07–8.27) |
| instructions | 9.03 | 9.03 | 9.03 | 6.55 |
| bytes of code | 1091 | 51 | 51 | 132 |

## Heather, `crc32` is measured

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
Heather                                                       gcc -O2
          add BYTE PTR [rax],al                                      ·  test rsi,rsi
          add BYTE PTR [rax],al                                      ·  je L2
          xchg esi,eax                                               ·  add rsi,rdi
          xor BYTE PTR [rdi],al                                      ·  mov eax,0xffffffff
          ja <crc32.before+0x35>                                     ·  nop DWORD PTR [rax]
          (bad)                                               L1:
          (bad)                                                   1.00  mov edx,eax
          out dx,al                                               1.00  xor al,BYTE PTR [rdi]
          mov edx,0x19990951                                      1.00  add rdi,0x1
          (bad)                                                   1.00  movzx eax,al
          ins DWORD PTR es:[rdi],dx                               1.00  shr edx,0x8
          (bad)                                                   1.00  xor edx,DWORD PTR [rax*4+0x5e4de0]
          (bad)                                                   1.00  mov eax,edx
          hlt                                                     1.00  cmp rsi,rdi
          push 0x70                                               1.00  jne L1
          xor eax,0xa3e963a5                                         ·  not eax
          xchg ebp,eax                                               ·  ret
          fs sahf                                                       nop
          xor cl,BYTE PTR [rax-0x475bf125]                    L2:
          fdivr QWORD PTR [rcx+0x1e]                                    xor eax,eax
          jmp <_end+0xffffffffd96a607b>                                 ret
          rcl BYTE PTR [rdi+0x9b64c2b],cl                               cs nop WORD PTR [rax+rax*1+0x0]
          mov ebp,0x77eb17c                                             nop DWORD PTR [rax]
          sub eax,0x1d91e7b8
          mov edi,0xb7106490
          sbb eax,0x6ab020f2
          rex.W jno 402484 <crc32.before+0x4>
          repz fiadd WORD PTR [rcx-0x42]
          test BYTE PTR [rbp-0x2c],bh
          ficomp DWORD PTR [rdx]
          jmp <crc32.before+0x3a>
          (bad) [rbp+0x51]
          mov ch,0xd4
          hlt
          mov DWORD PTR [rbp-0x67a97c2d],0xa8c0136c
          imul esp,DWORD PTR [rdx+rdi*2-0x7],0x62
          std
          in al,dx
          leave
          mov cl,BYTE PTR gs:[rdi+0x5c]
          add DWORD PTR [rcx+rbx*8],edx
          ins BYTE PTR es:[rdi],dx
          (bad)
          movsxd esp,DWORD PTR [rbx+0x3d]
          psubd mm6,mm5
          or eax,0x20c88d08
          outs dx,BYTE PTR ds:[rsi]
          cmp ebx,DWORD PTR [rsi+0x10]
          imul ecx,DWORD PTR [rsp+riz*8+0x41],0x7172d560
          addr32 mov ds:0x3c03e4d1,al
          rex.RXB (bad)
          add al,0x4b
          std
          test DWORD PTR [rip+0xab56bd2],ecx
          movs DWORD PTR es:[rdi],DWORD PTR ds:[rsi]
          cli
          test al,0xb5
          xor eax,0x42b2986c
          (bad)
          leave
          mov ebx,0xbcf940db
          lods al,BYTE PTR ds:[rsi]
          jrcxz L1
          fdiv DWORD PTR [rdx]
          jne <crc32.before+0x112>
          fild WORD PTR [rbp-0x31]
          or eax,0x3d59dcd6
          shr DWORD PTR [rbx+0x26d930ac],1
          cmp al,BYTE PTR [rax]
          ficom WORD PTR [rcx-0x80]
          push rcx
          xlat BYTE PTR ds:[rbx]
          enter 0x6116,0xd0
          mov edi,0x21b4f4b5
          and eax,esp
          mov bl,0x56
          cdq
          xchg ebp,eax
          mov edx,0xbda50fcf
          mov eax,0x2802b89e
          or BYTE PTR [rax-0x264da0fb],cl
          or al,0xc6
          and al,0xe9
          or esi,DWORD PTR [rcx+0x2f6f7c87]
          adc DWORD PTR [rax+rbp*2+0x58],ecx
          stos DWORD PTR es:[rdi],eax
          sbb eax,0x2d3dc161
          data16 mov dh,0x90
          fdiv QWORD PTR [r14+0x6]
          jno <crc32.before+0xe2>
          add DWORD PTR [rax+riz*1+0x102a98d2],edi
          (bad)
          test DWORD PTR [rcx-0x494ae08f],esi
          (bad)
          movs DWORD PTR es:[rdi],DWORD PTR ds:[rsi]
          in al,0xbf
          lahf
          xor edx,esp
L1:
          mov eax,0x7c9a2e8
          js <crc32.before+0x159>
          stc
          add BYTE PTR [rdi],cl
          mov gs,WORD PTR [rax-0x67e769f7]
          (bad)
          loope 40256c <crc32.before+0xec>
          or eax,0x3d2d7f6a
          ins DWORD PTR es:[rdi],dx
          or BYTE PTR [rdi+0x191646c],dl
          pop rsp
          movsxd esp,esi
          hlt
          push rcx
          imul ebp,DWORD PTR [rbx+0x62],0x61
          ins BYTE PTR es:[rdi],dx
          sbb al,0xd8
          xor BYTE PTR [rbp-0x7b],ah
          rex.WRX add BYTE PTR [rdx-0xe],r12b
          in eax,dx
          xchg ebp,eax
          (bad)
          ins BYTE PTR es:[rdi],dx
          jnp <crc32.before+0xfb>
          add DWORD PTR [rbx],ebx
          shl esp,0x8
          (bad)
          push rdi
          (bad)
          pmaddwd mm0,mm6
          fnstenv [rax-0x4816af9b]
          adc ch,dl
          mov eax,0x887c8bbe
          mov ecx,0xdd1ddffc
          (bad)
          repz jl 4025ce <crc32.before+0x14e>
          mov WORD PTR [rbp+0x4c],fs
          (bad)
          sti
          pop rax
          (bad)
          mov dl,0x4d
          (bad)
          push rcx
          mov ch,0x3a
          je L2
L2:
          mov esp,0xbb30e2a3
          (bad)
          rex.B movs DWORD PTR es:[rdi],DWORD PTR ds:[rsi]
          fisttp WORD PTR [rdx-0x29]
          xchg ebp,eax
          fdivr DWORD PTR [rip+0xffffffffa4d1c46d]
          sti
          hlt
          (bad)
          shr DWORD PTR [rdx-0x17],cl
          imul eax,DWORD PTR [rbx-0x4],0x46346ed9
          mov BYTE PTR [rdi-0x53],ah
          sar BYTE PTR [rax+0x2d73da60],1
          add al,0x44
          in eax,0x1d
          add esi,DWORD PTR [rbx]
          pop rdi
          rex.WR or r13b,BYTE PTR [rdx-0x22f28337]
          cmp al,0x71
          add eax,0x241aa50
          (bad)
          adc BYTE PTR [rax],dl
          or edi,DWORD PTR [rsi-0x36f3df7a]
          and eax,0xb35768b5
          test DWORD PTR [rdi+0x20],ebp
          or esp,edx
          mov cx,0xe49f
          (bad)
          (bad)
          (bad)
          stc
          ficomp WORD PTR [rsi-0x68]
          leave
          fldcw WORD PTR [rcx]
          and bl,BYTE PTR [rax-0x574b4f30]
          xlat BYTE PTR ds:[rbx]
          (bad)
          (bad)
          cmp eax,0xd8159b3
          mov ah,0x2e
          cmp ebx,DWORD PTR [rbp+rdi*4-0x49]
          lods eax,DWORD PTR ds:[rsi]
          ins BYTE PTR es:[rdi],dx
          mov edx,0xb88320c0
          in eax,dx
          mov dh,0xb3
          mov edi,0xb6e20c9a
          add ebx,DWORD PTR [rdx+0x3974b1d2]
          rex.RXB
          {rex2 0xea} imul r22,QWORD PTR [rdi-0x2e]
          popf
          adc eax,0x8304db26
          (bad)
          fdiv QWORD PTR [rbx+0x12]
          or esp,DWORD PTR [rbx-0x1d]
          test BYTE PTR [rbx],bh
          fs xchg esp,eax
          ds push 0x6d
          or eax,0x7a6a5aa8
          or ecx,edi
          (bad)
          in al,0x9d
          dec DWORD PTR [rcx]
          xchg ebx,eax
          (bad)
          scas al,BYTE PTR es:[rdi]
          add BYTE PTR [rdx],cl
          mov cl,0x9e
          (bad)
          jge <crc32.before+0x285>
          xchg ebx,eax
          (bad)
          shl BYTE PTR [rbx-0xd9778f8],cl
          add DWORD PTR [rsi],ebx
          inc dl
          (bad)
          imul ebx,DWORD PTR [rbp+0x57],0x67cbf762
          xor BYTE PTR gs:[rcx+0x36],0x6c
          sbb edi,esp
          (bad)
          imul ebp,DWORD PTR [rsi+0x76],0x1b
          (bad)
          (bad)
          loopne 402711 <crc32.before+0x291>
          ror DWORD PTR [rcx+0x10da7a5a],cl
          int3
          rex.WX frstor [rdi+0x6f]
          fistp QWORD PTR [rcx-0x41100607]
          mov es,WORD PTR [rbx-0x42]
          mov bh,0x17
L3:
          {rex2 0x8e} cmpxchg BYTE PTR [rax-0x18],r12b
          movabs ds:0xc2c4a1d1937ed6d6,eax
          fdivr DWORD PTR [rax]
          push rdx
          repnz fisttp WORD PTR [rdi-0xf]
          addr32 mov ebx,0xbc5767d1
          cmps BYTE PTR ds:[rsi],BYTE PTR es:[rdi]
          fld QWORD PTR [rsi]
          mov ch,0x3f
          rex.WXB
          ss mov dl,0x48
          fisubr DWORD PTR [rbx]
          or eax,0xa1b4cd8
          scas eax,DWORD PTR es:[rdi]
          test BYTE PTR [rdx+0x3],0x36
          (bad)
          jp L4
          rex.B ret
          out dx,eax
          (bad)
L4:
          fist WORD PTR [rbp-0x21]
          addr32 test al,0xef
          mov gs,WORD PTR [rsi+0x31]
          jns L3
          imul eax,DWORD PTR [rsi-0x74],0x1acb61b3
          and DWORD PTR [rsi-0x44],0xffffffa0
          shr BYTE PTR [rdi+0x25],cl
          ss loop 4027b7 <crc32.before+0x337>
          push rdx
          xchg ebp,eax
          ja <crc32.before+0x2df>
          int3
          add eax,DWORD PTR [rdi+0xb]
          mov ebx,0x220216b9
          (bad)
          es add eax,0xba3bbe55
          (bad)
          mov ebp,0xb45a92b2
          sub eax,DWORD PTR [rdx+rbp*2]
          mov bl,0x5c
          cmps DWORD PTR ds:[rsi],DWORD PTR es:[rdi]
          call rdi
          ret 0xcf31
          shl BYTE PTR [rbp+0x2cd99e8b],1
          sbb eax,0xb05bdeae
          ret 0x9b64
          es repnz movsxd ebp,esp
          pushf
          movabs ds:0x6a9026d930a756a,eax
          or DWORD PTR [rdi+rdi*1-0x7a14f1ca],ebx
          addr32 (bad)
          jb <crc32.before+0x330>
          push rdi
          add BYTE PTR [rip+0xffffffff95bf4a82],al
          adc al,0x7a
          mov eax,0xb12baee2
          jnp <crc32.before+0x365>
          sbb esi,DWORD PTR [rsi-0x2d7164f4]
          xchg edx,eax
          or eax,0xb7e5d5be
          out dx,eax
          fdivr QWORD PTR [rcx+riz*1-0x21]
          fisttp DWORD PTR [rbx]
          (bad)
          rcl bl,cl
          xchg BYTE PTR [rdx-0x1e],al
          (bad)
          int1
          clc
          mov bl,0xdd
          push 0x1fda836e
          int 0x16
          mov esi,0xb9265b81
          mul cl
          ja <crc32.before+0x30b>
          outs dx,DWORD PTR ds:[rsi]
          ja <crc32.before+0x3a5>
          mov bh,0x18
          out 0x5a,al
          or BYTE PTR [rax-0xf09590],cl
          retf 0x63b
          pop sp
          or eax,DWORD PTR [rcx]
          adc edi,edi
          sahf
          (bad)
          clc
          sar edi,cl
          imul esp,DWORD PTR [rcx+0x45],0xffffffcf
          ins BYTE PTR es:[rdi],dx
          (bad)
          js <crc32.before+0x364>
          or ah,BYTE PTR [rax-0x28f22d12]
          push rsp
          add DWORD PTR [rsi+rcx*2],0xffffffc2
          mov bl,0x3
          cmp DWORD PTR [rcx+0x26],esp
          cmps DWORD PTR ds:[esi],DWORD PTR es:[edi]
          not DWORD PTR [rsi]
          (bad)
          ror BYTE PTR [rbp+0x47],1
          imul ecx,DWORD PTR [rcx-0x25],0x4a3e6e77
          push 0xffffffffffffffd1
          scas al,BYTE PTR es:[rdi]
          fcomp QWORD PTR [rdx-0x2a]
          fldenv [rsi+0xb]
          fild WORD PTR [rax-0x10]
          cmp ebx,eax
          (bad)
          push rbx
          scas al,BYTE PTR es:[rdi]
          mov esp,0xbb9ec5a9
          fidivr WORD PTR [rdi-0x31]
          mov dl,0x47
          jmp <_end+0x1c123938>
          repnz mov ebp,0xbac28abd
          retf 0x9330
          mov bl,0x53
          cmps BYTE PTR ds:[rsi],BYTE PTR es:[rdi]
          movabs ds:0x693bad0360524b4,eax
          xlat BYTE PTR ds:[rbx]
          int 0x29
          push rdi
          ficom WORD PTR [rdi+rdi*4+0x67]
          fldenv [rbx]
          cs jp 4028c9 <crc32+0x49>
          mov bl,0xb8
          rex.WX (bad)
          (bad)
          pop rbp
          xchg esp,eax
          sub ebp,DWORD PTR [rdi+0x2a]
          (bad)
          mov esi,0x8ea1b40b
          or al,0xc3
          sbb ebx,edi
          add eax,0x2ef8d5a
          .byte 0x2d
a call starts here:
       ·  lea rax,[rip+0xfffffffffffffbf9]
       ·  mov ecx,0x0
       ·  mov edx,0xffffffff
       ·  cmp rcx,rsi
       ·  jae L6
L5:
    1.00  movzx r8d,BYTE PTR [rdi+rcx*1]
    1.00  xor r8d,edx
    1.00  movzx r8d,r8b
    1.00  mov r8d,DWORD PTR [rax+r8*4]
    1.00  add rcx,0x1
    1.00  shr edx,0x8
    1.00  xor edx,r8d
    1.00  cmp rcx,rsi
    1.00  jb L5
L6:
       ·  not edx
       ·  mov rax,rdx
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 9.03 for this machine code.
