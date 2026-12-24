# A test jumps, and makes no 0 or 1 first
.intel_syntax noprefix
.globl find_byte
.type find_byte, @function
.p2align 6
find_byte:
    mov rax,0x0
.L1:
    cmp rax,rdx
    jae .L4
    movzx esi,BYTE PTR [rdi+rax*1]
    cmp sil,cl
    je .L4
    add rax,0x1
    jmp .L1
.L4:
    ret
.size find_byte, .-find_byte
