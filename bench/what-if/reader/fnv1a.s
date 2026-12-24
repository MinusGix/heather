# What the reader branch gives
.intel_syntax noprefix
.globl fnv1a
.type fnv1a, @function
.p2align 6
fnv1a:
    mov rax,0x0
    movabs rcx,0xcbf29ce484222325
.L1:
    cmp rax,rsi
    jae .L2
    mov rdx,rax
    add rdx,0x1
    movzx eax,BYTE PTR [rdi+rax*1]
    movzx eax,al
    xor rcx,rax
    movabs rax,0x100000001b3
    imul rcx,rax
    mov rax,rdx
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size fnv1a, .-fnv1a
