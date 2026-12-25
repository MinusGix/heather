# The program that `heather processor` starts, but for the loops, which come from profiles/loops.txt. driver.hex has these
# bytes, and a test compares the two, so nobody needs an assembler to build Heather.
#
# There is a table of rows at TABLE: a function, how many rounds, and an address for it. For each row two numbers of ticks go
# to ANSWERS: what 16,384 additions take that wait for each other, which is as many cycles, and what the function takes.
# The clock of a processor changes all the time, and its ticks don't.
.intel_syntax noprefix
.set TABLE, 0x8000000
.set ANSWERS, 0x10000000
.set RING, 0x20000000

# To the next line of 64 bytes, with one `nop` after the other. For `.balign` each version of the assembler has other ones.
.macro LINE
    .skip -(. - begin) & 63, 0x90
.endm

.macro TICKS
    lfence
    rdtsc
    lfence
    shl rdx, 32
    or rax, rdx
.endm

begin:
    mov edi, RING                   # large pages for the largest ring, if the system has some
    mov esi, 0x10000000
    mov edx, 14
    mov eax, 28
    syscall
    mov r15d, TABLE
    mov r14d, ANSWERS
row:
    cmp qword ptr [r15], 0
    je done
    TICKS
    push rax
    mov ecx, 1024
    mov edx, 3
LINE
1:
    .rept 16
    add rax, rdx
    .endr
    dec ecx
    jnz 1b
    TICKS
    pop rcx
    sub rax, rcx
    mov [r14], rax
    TICKS
    push rax
    mov rdi, [r15 + 8]
    mov rsi, [r15 + 16]
    call qword ptr [r15]
    TICKS
    pop rcx
    sub rax, rcx
    mov [r14 + 8], rax
    add r15, 24
    add r14, 16
    jmp row
done:
    mov edi, 1                      # write(1, ANSWERS, …)
    mov esi, ANSWERS
    mov rdx, r14
    sub rdx, rsi
    mov eax, 1
    syscall
    xor edi, edi
    mov eax, 60                     # exit(0)
    syscall

# A ring through `rdi` lines of 64 bytes, a power of two. Each line says where the next one is. n -> a * n + c goes through all of
# them once, since c is odd and a is 1 more than a multiple of 4, in an order that no processor foresees.
LINE
ring:
    lea rdx, [rdi - 1]
    xor ecx, ecx
1:  imul rax, rcx, 0x5851f42d
    add rax, 0x1e3779b1
    and rax, rdx
    shl rax, 6
    mov r8, rcx
    shl r8, 6
    mov [rsi + r8], rax
    inc rcx
    cmp rcx, rdi
    jne 1b
    mov qword ptr [rsi + 8], 0      # where the walk goes on
    ret

# `rdi` times 32 steps around it, from where the last walk stopped.
LINE
walk:
    mov rax, [rsi + 8]
LINE
1:
    .rept 32
    mov rax, [rsi + rax]
    .endr
    dec rdi
    jnz 1b
    mov [rsi + 8], rax
    ret

# `rdi` times 8 jumps over one addition, by a bit of a number that is new each time. For `easy` the bit is always 0.
LINE
easy:
    xor r9d, r9d
    jmp 2f
LINE
hard:
    mov r9d, 1
2:  rdtsc
    lea r8, [rax + rax + 1]
LINE
1:
    .rept 8
    mov rax, r8
    shl rax, 13
    xor r8, rax
    mov rax, r8
    shr rax, 7
    xor r8, rax
    mov rax, r8
    shl rax, 17
    xor r8, rax
    test r8, r9
    jz 3f
    add r10, 1
3:
    .endr
    dec rdi
    jnz 1b
    ret

# What stands around each line of loops.txt. `9:` of the source is behind the line.
LINE
before:
    mov rbx, rdi
    mov r11, rsi
    xor r12d, r12d
    mov r13d, 3
    mov ecx, 3
    xor edx, edx
    xor eax, eax
    pxor xmm15, xmm15
    clc
behind:
