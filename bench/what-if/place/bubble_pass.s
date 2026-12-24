# A pointer goes through the buffer, and no index is added to its start
.intel_syntax noprefix
.globl bubble_pass
.type bubble_pass, @function
.p2align 6
bubble_pass:
    mov rcx,rdi
    lea r10,[rdi+rdx*4-4]
.L1:
    cmp rcx,r10
    jae .L3
    mov r8d,DWORD PTR [rcx]
    mov r9d,DWORD PTR [rcx+4]
    cmp r9d,r8d
    jae .L2
    mov DWORD PTR [rcx],r9d
    mov DWORD PTR [rcx+4],r8d
.L2:
    add rcx,0x4
    jmp .L1
.L3:
    mov rax,rdi
    mov rdx,rsi
    ret
.size bubble_pass, .-bubble_pass
