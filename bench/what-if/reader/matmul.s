# What the reader branch gives
.intel_syntax noprefix
.globl matmul_32
.type matmul_32, @function
.p2align 6
matmul_32:
    sub rsp,0x20
    mov rax,0x0
.L1:
    cmp rax,0x20
    jae .L6
    mov rcx,rax
    add rcx,0x1
    mov r9,0x0
.L2:
    cmp r9,0x20
    jae .L5
    mov r10,r9
    add r10,0x1
    mov r11,0x0
    mov QWORD PTR [rsp],rsi
    mov rsi,0x0
.L3:
    cmp r11,0x20
    jae .L4
    mov QWORD PTR [rsp+0x8],r15
    mov r15,r11
    add r15,0x1
    mov QWORD PTR [rsp+0x10],r14
    mov r14,0x20
    mov QWORD PTR [rsp+0x18],r13
    mov r13,rax
    imul r13,r14
    add r13,r11
    mov r13d,DWORD PTR [rdx+r13*4]
    mov r14,0x20
    imul r11,r14
    add r11,r9
    mov r11d,DWORD PTR [r8+r11*4]
    imul r13d,r11d
    add esi,r13d
    mov r11,r15
    mov r13,QWORD PTR [rsp+0x18]
    mov r14,QWORD PTR [rsp+0x10]
    mov r15,QWORD PTR [rsp+0x8]
    jmp .L3
.L4:
    mov r11,rsi
    mov rsi,QWORD PTR [rsp]
    mov QWORD PTR [rsp+0x8],rsi
    mov rsi,0x20
    mov QWORD PTR [rsp+0x10],r15
    mov r15,rax
    imul r15,rsi
    add r15,r9
    mov DWORD PTR [rdi+r15*4],r11d
    mov r9,r10
    mov r15,QWORD PTR [rsp+0x10]
    mov rsi,QWORD PTR [rsp+0x8]
    jmp .L2
.L5:
    mov rax,rcx
    jmp .L1
.L6:
    mov rax,rdi
    mov rdx,rsi
    add rsp,0x20
    ret
.size matmul_32, .-matmul_32
