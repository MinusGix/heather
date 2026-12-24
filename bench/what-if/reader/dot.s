# What the reader branch gives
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
    mov rsi,rax
    add rsi,0x1
    mov r9d,DWORD PTR [rdi+rax*4]
    mov r9d,r9d
    mov eax,DWORD PTR [rdx+rax*4]
    mov eax,eax
    imul r9,rax
    add rcx,r9
    mov rax,rsi
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size dot, .-dot
