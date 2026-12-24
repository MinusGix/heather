# What the reader branch gives
.intel_syntax noprefix
.globl crc32_lent
.type crc32_lent, @function
.p2align 6
crc32_lent:
    mov rax,0x0
    movabs rsi,0xffffffff
.L1:
    cmp rax,rcx
    jae .L2
    mov r8,rax
    add r8,0x1
    movzx eax,BYTE PTR [rdx+rax*1]
    mov r9,rsi
    shr r9d,0x8
    xor esi,eax
    movzx eax,sil
    mov eax,DWORD PTR [rdi+rax*4]
    xor r9d,eax
    mov rax,r8
    mov rsi,r9
    jmp .L1
.L2:
    mov rax,rsi
    not eax
    ret
.size crc32_lent, .-crc32_lent
