# A test jumps, and makes no 0 or 1 first
.intel_syntax noprefix
.globl hash_probe
.type hash_probe, @function
.p2align 6
hash_probe:
    movabs rax,0x9e3779b97f4a7c15
    mov rsi,rcx
    imul rsi,rax
    shr rsi,0x20
    and rsi,rdx
    mov rax,0x0
.L1:
    mov r8,rsi
    and r8,rdx
    mov r8,QWORD PTR [rdi+r8*8]
    cmp rax,rdx
    jae .L2
    cmp r8,rcx
    je .L2
    cmp r8,0x0
    je .L2
    add rsi,0x1
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rsi
    and rax,rdx
    ret
.size hash_probe, .-hash_probe
