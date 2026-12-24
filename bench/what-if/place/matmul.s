# Places in the matrices are stepped, and not computed from the counters
.intel_syntax noprefix
.globl matmul_32
.type matmul_32, @function
.p2align 6
matmul_32:
    push r15
    push r14
    push r13
    push r12
    mov rax,0x0
.L1:
    cmp rax,0x400
    jae .L6
    mov r9,0x0
.L2:
    cmp r9,0x20
    jae .L5
    mov r10,rax
    mov r11,r9
    mov r12,0x0
.L3:
    cmp r11,0x400
    jae .L4
    mov r13d,DWORD PTR [rdx+r10*4]
    mov r14d,DWORD PTR [r8+r11*4]
    imul r13d,r14d
    add r12d,r13d
    add r10,0x1
    add r11,0x20
    jmp .L3
.L4:
    mov r15,rax
    add r15,r9
    mov DWORD PTR [rdi+r15*4],r12d
    add r9,0x1
    jmp .L2
.L5:
    add rax,0x20
    jmp .L1
.L6:
    mov rax,rdi
    mov rdx,rsi
    pop r12
    pop r13
    pop r14
    pop r15
    ret
.size matmul_32, .-matmul_32
