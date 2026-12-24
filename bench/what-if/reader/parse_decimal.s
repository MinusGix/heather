# What the reader branch gives
.intel_syntax noprefix
.globl parse_decimal
.type parse_decimal, @function
.p2align 6
parse_decimal:
    mov rax,0x0
    mov rcx,0x0
.L1:
    cmp rax,rdx
    jae .L2
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    mov r8,0x0
    cmp sil,0xa
    setb r8b
    mov rsi,r8
    jmp .L3
.L2:
    mov rsi,0x0
.L3:
    cmp sil,0x0
    je .L4
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    movabs r8,0x1999999999999999
    mov r9,0x0
    cmp rcx,r8
    sete r9b
    mov r8,0x0
    cmp sil,0x6
    setb r8b
    and r9d,r8d
    movabs rsi,0x1999999999999999
    mov r8,0x0
    cmp rcx,rsi
    setb r8b
    or r8d,r9d
    mov rsi,r8
    jmp .L5
.L4:
    mov rsi,0x0
.L5:
    cmp sil,0x0
    je .L6
    mov rsi,0xa
    imul rcx,rsi
    movzx esi,BYTE PTR [rdi+rax*1]
    sub esi,0x30
    movzx esi,sil
    add rcx,rsi
    add rax,0x1
    jmp .L1
.L6:
    mov rsi,0x0
    mov rdi,0x0
    cmp rsi,rdx
    setb dil
    mov rsi,0x0
    cmp rax,rdx
    sete sil
    and edi,esi
    cmp dil,0x0
    je .L7
    mov rdx,rcx
    jmp .L8
.L7:
    mov eax,0x0
    ret
.L8:
    mov eax,0x1
    ret
.size parse_decimal, .-parse_decimal
