# The index is stepped in its own register, and nothing is cleared twice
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
    mov edx,DWORD PTR [rdi+rax*4]
    add rcx,rdx
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size sum, .-sum
