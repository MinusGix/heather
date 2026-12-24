# What the reader branch gives
.intel_syntax noprefix
.globl sum
.type sum, @function
.p2align 6
sum:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,rsi
    jae .L2
    mov rdx,rax
    add rdx,0x1
    mov eax,DWORD PTR [rdi+rax*4]
    mov eax,eax
    add rcx,rax
    mov rax,rdx
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size sum, .-sum
