# What the reader branch gives
.intel_syntax noprefix
.globl lower_bound
.type lower_bound, @function
.p2align 6
lower_bound:
    mov rax,0x0
    mov rsi,rdx
.L1:
    mov r8,0x0
    cmp rax,rdx
    setb r8b
    mov r9,0x0
    cmp rdx,rsi
    setbe r9b
    and r8d,r9d
    cmp r8b,0x0
    je .L4
    mov r8,rdx
    sub r8,rax
    mov r9,0x2
    mov r10,rax
    mov r11,rdx
    mov rax,r8
    mov rdx,0x0
    div r9
    mov r8,rax
    mov rax,r10
    mov rdx,r11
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
