# A loop that copies is one instruction
.intel_syntax noprefix
.globl copy_bytes
.type copy_bytes, @function
.p2align 6
copy_bytes:
    mov rax,rdi
    mov r9,rsi
    mov rsi,rdx
    mov rcx,r8
    rep movsb
    mov rdx,r9
    ret
.size copy_bytes, .-copy_bytes
