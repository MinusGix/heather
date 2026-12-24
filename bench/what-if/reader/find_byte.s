# What the reader branch gives
.intel_syntax noprefix
.globl find_byte
.type find_byte, @function
.p2align 6
find_byte:
    mov rax,0x0
.L1:
    cmp rax,rdx
    jae .L2
    movzx esi,BYTE PTR [rdi+rax*1]
    mov r8,0x0
    cmp sil,cl
    setne r8b
    mov rsi,r8
    jmp .L3
.L2:
    mov rsi,0x0
.L3:
    cmp sil,0x0
    je .L4
    add rax,0x1
    jmp .L1
.L4:
    ret
.size find_byte, .-find_byte
