# A test jumps, and makes no 0 or 1 first
.intel_syntax noprefix
.globl utf8_valid
.type utf8_valid, @function
.p2align 6
utf8_valid:
    sub rsp,0x10
    mov rax,0x0
    mov rcx,0x1
.L1:
    cmp rax,rdx
    jae .L19
    movzx esi,BYTE PTR [rdi+rax*1]
    mov r8,rax
    add r8,0x1
    cmp r8,rdx
    jae .LX1
    movzx r8d,BYTE PTR [rdi+r8*1]
    jmp .LY1
.LX1:
    mov r8,0x0
.LY1:
    mov r9,rax
    add r9,0x2
    cmp r9,rdx
    jae .LX2
    movzx r9d,BYTE PTR [rdi+r9*1]
    jmp .LY2
.LX2:
    mov r9,0x0
.LY2:
    mov r10,rax
    add r10,0x3
    cmp r10,rdx
    jae .LX3
    movzx r10d,BYTE PTR [rdi+r10*1]
    jmp .LY3
.LX3:
    mov r10,0x0
.LY3:
.L7:
    cmp sil,0x80
    jae .L8
    mov rsi,0x1
    jmp .L16
.L8:
    cmp sil,0xc2
    jb .LN
    cmp sil,0xe0
    jae .L11
    and r8d,0xc0
    cmp r8b,0x80
    jne .LN
    mov rsi,0x2
    jmp .L16
.L11:
    cmp sil,0xf0
    jae .L13
    mov r10,r8
    and r10d,0xc0
    cmp r10b,0x80
    jne .LN
    and r9d,0xc0
    cmp r9b,0x80
    jne .LN
    cmp sil,0xe0
    jne .LA
    cmp r8b,0xa0
    jb .LN
.LA:
    cmp sil,0xed
    jne .LB
    cmp r8b,0xa0
    jae .LN
.LB:
    mov rsi,0x3
    jmp .L16
.L13:
    cmp sil,0xf5
    jae .LN
    mov r11,r8
    and r11d,0xc0
    cmp r11b,0x80
    jne .LN
    and r9d,0xc0
    cmp r9b,0x80
    jne .LN
    and r10d,0xc0
    cmp r10b,0x80
    jne .LN
    cmp sil,0xf0
    jne .LC
    cmp r8b,0x90
    jb .LN
.LC:
    cmp sil,0xf4
    jne .LD
    cmp r8b,0x90
    jae .LN
.LD:
    mov rsi,0x4
    jmp .L16
.LN:
    mov rsi,0x0
.L16:
    mov r8,rdx
    sub r8,rax
    cmp rsi,0x0
    je .L17
    cmp rsi,r8
    ja .L17
    add rax,rsi
    jmp .L1
.L17:
    mov rcx,0x0
    mov rax,rdx
    jmp .L1
.L19:
    mov rax,rcx
    add rsp,0x10
    ret
.size utf8_valid, .-utf8_valid
