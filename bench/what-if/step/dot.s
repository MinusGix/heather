# The index is stepped in its own register, and nothing is cleared twice
.intel_syntax noprefix
.globl dot
.type dot, @function
.p2align 6
dot:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,r8
    jae .L2
    mov r9d,DWORD PTR [rdi+rax*4]
    mov r10d,DWORD PTR [rdx+rax*4]
    imul r9,r10
    add rcx,r9
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size dot, .-dot
