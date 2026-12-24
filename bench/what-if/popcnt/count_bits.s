# The instruction that counts bits
.intel_syntax noprefix
.globl count_bits_by_hand
.type count_bits_by_hand, @function
.p2align 6
count_bits_by_hand:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,rsi
    jae .L2
    mov rdx,rax
    add rdx,0x1
    mov rax,QWORD PTR [rdi+rax*8]
    popcnt rax,rax
    add rcx,rax
    mov rax,rdx
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size count_bits_by_hand, .-count_bits_by_hand
