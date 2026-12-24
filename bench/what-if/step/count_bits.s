# The index is stepped in its own register, and nothing is cleared twice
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
    mov rdx,QWORD PTR [rdi+rax*8]
    mov r8,rdx
    shr r8,1
    movabs r9,0x5555555555555555
    and r8,r9
    sub rdx,r8
    movabs r8,0x3333333333333333
    mov r9,rdx
    and r9,r8
    shr rdx,0x2
    movabs r8,0x3333333333333333
    and rdx,r8
    add r9,rdx
    mov rdx,r9
    shr rdx,0x4
    add r9,rdx
    movabs rdx,0xf0f0f0f0f0f0f0f
    and r9,rdx
    movabs rdx,0x101010101010101
    imul r9,rdx
    shr r9,0x38
    add rcx,r9
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size count_bits_by_hand, .-count_bits_by_hand
