# What the reader branch gives
.intel_syntax noprefix
.globl copy_bytes
.type copy_bytes, @function
.p2align 6
copy_bytes:
    mov rax,0x0
.L1:
    cmp rax,r8
    jae .L2
    mov rcx,rax
    add rcx,0x1
    movzx r9d,BYTE PTR [rdx+rax*1]
    mov BYTE PTR [rdi+rax*1],r9b
    mov rax,rcx
    jmp .L1
.L2:
    mov rax,rdi
    mov rdx,rsi
    ret
.size copy_bytes, .-copy_bytes
