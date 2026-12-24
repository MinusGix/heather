# The index is stepped in its own register, and nothing is cleared twice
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
    mov r8d,DWORD PTR [rdi+rax*4]
    mov r9d,DWORD PTR [rdi+rax*4+4]
    cmp r9d,r8d
    jae .L2
    mov DWORD PTR [rdi+rax*4],r9d
    mov DWORD PTR [rdi+rax*4+4],r8d
.L2:
    add rax,0x1
    jmp .L1
.L3:
    mov rax,rdi
    mov rdx,rsi
    ret
.size bubble_pass, .-bubble_pass
