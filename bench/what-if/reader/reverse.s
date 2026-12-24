# What the reader branch gives
.intel_syntax noprefix
.globl reverse
.type reverse, @function
.p2align 6
reverse:
    mov rcx,0x2
    mov r8,rdx
    mov rax,rdx
    mov rdx,0x0
    div rcx
    mov rdx,r8
    mov rcx,0x0
.L1:
    cmp rcx,rax
    jae .L2
    mov r8,rcx
    add r8,0x1
    mov r9d,DWORD PTR [rdi+rcx*4]
    mov r10,rdx
    sub r10,0x1
    sub r10,rcx
    mov r11d,DWORD PTR [rdi+r10*4]
    mov DWORD PTR [rdi+rcx*4],r11d
    mov DWORD PTR [rdi+r10*4],r9d
    mov rcx,r8
    jmp .L1
.L2:
    mov rax,rdi
    mov rdx,rsi
    ret
.size reverse, .-reverse
