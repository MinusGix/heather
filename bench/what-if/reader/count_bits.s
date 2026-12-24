# What the reader branch gives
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
    mov r8,rax
    shr r8,1
    movabs r9,0x5555555555555555
    and r8,r9
    sub rax,r8
    movabs r8,0x3333333333333333
    mov r9,rax
    and r9,r8
    shr rax,0x2
    movabs r8,0x3333333333333333
    and rax,r8
    add r9,rax
    mov rax,r9
    shr rax,0x4
    add r9,rax
    movabs rax,0xf0f0f0f0f0f0f0f
    and r9,rax
    movabs rax,0x101010101010101
    imul r9,rax
    shr r9,0x38
    add rcx,r9
    mov rax,rdx
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size count_bits_by_hand, .-count_bits_by_hand
