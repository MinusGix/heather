# The index is stepped in its own register, and nothing is cleared twice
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
    movzx edx,BYTE PTR [rdi+rax*1]
    xor rcx,rdx
    movabs rdx,0x100000001b3
    imul rcx,rdx
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rcx
    ret
.size fnv1a, .-fnv1a
