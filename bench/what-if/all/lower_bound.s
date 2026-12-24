# A shift for the division, and tests that jump
.intel_syntax noprefix
.globl lower_bound
.type lower_bound, @function
.p2align 6
lower_bound:
    mov rax,0x0
    mov rsi,rdx
.L1:
    cmp rax,rdx
    jae .L4
    cmp rdx,rsi
    ja .L4
    mov r8,rdx
    sub r8,rax
    shr r8,0x1
    mov r9,rax
    add r9,r8
    mov r8d,DWORD PTR [rdi+r9*4]
    cmp r8d,ecx
    jae .L2
    add r9,0x1
    mov rax,r9
    jmp .L3
.L2:
    mov rdx,r9
.L3:
    jmp .L1
.L4:
    ret
.size lower_bound, .-lower_bound
