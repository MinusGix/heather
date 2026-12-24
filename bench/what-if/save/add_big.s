# Registers that belong to the caller are saved once, before the loops; here one that belongs to nobody was free
.intel_syntax noprefix
.globl add_big
.type add_big, @function
.p2align 6
add_big:
    push rbx
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,r8
    jae .L6
    mov r9,rax
    add r9,0x1
    mov r10,QWORD PTR [rdi+rax*8]
    mov r11,QWORD PTR [rdx+rax*8]
    add r10,r11
    mov rbx,r10
    add rbx,rcx
    cmp r10,r11
    jae .L2
    mov rcx,0x1
    jmp .L3
.L2:
    mov rcx,0x0
.L3:
    cmp rbx,r10
    jae .L4
    mov r10,0x1
    jmp .L5
.L4:
    mov r10,0x0
.L5:
    or rcx,r10
    mov QWORD PTR [rdi+rax*8],rbx
    mov rax,r9
    jmp .L1
.L6:
    mov rax,rcx
    mov rdx,rdi
    mov rcx,rsi
    pop rbx
    ret
.size add_big, .-add_big
