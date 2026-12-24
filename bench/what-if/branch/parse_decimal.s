# A test jumps, and makes no 0 or 1 first
.intel_syntax noprefix
.globl parse_decimal
.type parse_decimal, @function
.p2align 6
parse_decimal:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,rdx
    jae .L6
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    cmp sil,0xa
    jae .L6
    movabs r8,0x1999999999999999
    cmp rcx,r8
    jb .L5
    jne .L6
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    cmp sil,0x6
    jae .L6
.L5:
    mov r8,0xa
    imul rcx,r8
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    movzx esi,sil
    add rcx,rsi
    add rax,0x1
    jmp .L1
.L6:
    cmp rdx,0x0
    je .L7
    cmp rax,rdx
    jne .L7
    mov rdx,rcx
    mov eax,0x1
    ret
.L7:
    mov eax,0x0
    ret
.size parse_decimal, .-parse_decimal
