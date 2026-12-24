# The index is stepped in its own register, and nothing is cleared twice
.intel_syntax noprefix
.globl copy_bytes
.type copy_bytes, @function
.p2align 6
copy_bytes:
    mov rax,0x0
.L1:
    cmp rax,r8
    jae .L2
    movzx r9d,BYTE PTR [rdx+rax*1]
    mov BYTE PTR [rdi+rax*1],r9b
    add rax,0x1
    jmp .L1
.L2:
    mov rax,rdi
    mov rdx,rsi
    ret
.size copy_bytes, .-copy_bytes
