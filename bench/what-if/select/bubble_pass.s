# A choice between two values is made without a jump: the smaller and the larger are both stored
.intel_syntax noprefix
.globl bubble_pass
.type bubble_pass, @function
.p2align 6
bubble_pass:
    sub rdx,0x1
    mov rax,0x0
.L1:
    cmp rax,rdx
    jae .L3
    mov rcx,rax
    add rcx,0x1
    mov r8d,DWORD PTR [rdi+rax*4]
    mov r9d,DWORD PTR [rdi+rcx*4]
    mov r10d,r8d
    cmp r9d,r8d
    cmovb r8d,r9d
    cmovb r9d,r10d
    mov DWORD PTR [rdi+rax*4],r8d
    mov DWORD PTR [rdi+rcx*4],r9d
    mov rax,rcx
    jmp .L1
.L3:
    mov rax,rdi
    mov rdx,rsi
    ret
.size bubble_pass, .-bubble_pass
