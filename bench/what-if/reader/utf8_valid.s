# What the reader branch gives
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
    jae .L2
    movzx r8d,BYTE PTR [rdi+r8*1]
    jmp .L3
.L2:
    mov r8,0x0
.L3:
    mov r9,rax
    add r9,0x2
    cmp r9,rdx
    jae .L4
    movzx r9d,BYTE PTR [rdi+r9*1]
    jmp .L5
.L4:
    mov r9,0x0
.L5:
    mov r10,rax
    add r10,0x3
    cmp r10,rdx
    jae .L6
    movzx r10d,BYTE PTR [rdi+r10*1]
    jmp .L7
.L6:
    mov r10,0x0
.L7:
    cmp sil,0x80
    jae .L8
    mov rsi,0x1
    jmp .L16
.L8:
    cmp sil,0xc2
    jae .L9
    mov rsi,0x0
    jmp .L16
.L9:
    cmp sil,0xe0
    jae .L11
    and r8d,0xc0
    cmp r8b,0x80
    jne .L10
    mov rsi,0x2
    jmp .L16
.L10:
    mov rsi,0x0
    jmp .L16
.L11:
    cmp sil,0xf0
    jae .L13
    mov r10,r8
    and r10d,0xc0
    and r9d,0xc0
    mov r11,0x0
    cmp r10b,0x80
    sete r11b
    mov r10,0x0
    cmp r9b,0x80
    sete r10b
    and r11d,r10d
    mov r9,0x0
    cmp sil,0xe0
    setne r9b
    mov r10,0x9f
    mov QWORD PTR [rsp+0x8],rcx
    mov rcx,0x0
    cmp r10b,r8b
    setb cl
    or r9d,ecx
    and r11d,r9d
    mov rcx,0x0
    cmp sil,0xed
    setne cl
    mov rsi,0x0
    cmp r8b,0xa0
    setb sil
    or ecx,esi
    and r11d,ecx
    cmp r11b,0x0
    je .L12
    mov rsi,0x3
    mov rcx,QWORD PTR [rsp+0x8]
    jmp .L16
.L12:
    mov rsi,0x0
    mov rcx,QWORD PTR [rsp+0x8]
    jmp .L16
.L13:
    cmp sil,0xf5
    jae .L15
    mov r11,r8
    and r11d,0xc0
    and r9d,0xc0
    mov QWORD PTR [rsp+0x8],rcx
    mov rcx,0x0
    cmp r11b,0x80
    sete cl
    mov r11,0x0
    cmp r9b,0x80
    sete r11b
    and ecx,r11d
    and r10d,0xc0
    mov r9,0x0
    cmp r10b,0x80
    sete r9b
    and ecx,r9d
    mov r9,0x0
    cmp sil,0xf0
    setne r9b
    mov r10,0x8f
    mov r11,0x0
    cmp r10b,r8b
    setb r11b
    or r9d,r11d
    and ecx,r9d
    mov r9,0x0
    cmp sil,0xf4
    setne r9b
    mov rsi,0x0
    cmp r8b,0x90
    setb sil
    or r9d,esi
    and ecx,r9d
    cmp cl,0x0
    je .L14
    mov rsi,0x4
    mov rcx,QWORD PTR [rsp+0x8]
    jmp .L16
.L14:
    mov rsi,0x0
    mov rcx,QWORD PTR [rsp+0x8]
    jmp .L16
.L15:
    mov rsi,0x0
.L16:
    mov r8,rdx
    sub r8,rax
    mov r9,0x0
    mov r10,0x0
    cmp r9,rsi
    setb r10b
    mov r9,0x0
    cmp rsi,r8
    setbe r9b
    and r10d,r9d
    cmp r10b,0x0
    je .L17
    add rax,rsi
    jmp .L18
.L17:
    mov rcx,0x0
    mov rax,rdx
.L18:
    jmp .L1
.L19:
    mov rax,rcx
    add rsp,0x10
    ret
.size utf8_valid, .-utf8_valid
