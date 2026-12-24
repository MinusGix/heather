# What the reader branch gives
.intel_syntax noprefix
.globl prefix_sums
.type prefix_sums, @function
.p2align 6
prefix_sums:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,rdx
    jae .L2
    mov r8,rax
    add r8,0x1
    mov r9d,DWORD PTR [rdi+rax*4]
    add ecx,r9d
    mov DWORD PTR [rdi+rax*4],ecx
    mov rax,r8
    jmp .L1
.L2:
    mov rax,rdi
    mov rdx,rsi
    ret
.size prefix_sums, .-prefix_sums
