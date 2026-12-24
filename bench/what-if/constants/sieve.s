# A stored constant is part of the instruction
.intel_syntax noprefix
.globl sieve
.type sieve, @function
.p2align 6
.L0:
    mov eax,0x2
    cmp rax,rdx
    jae .L164
    mov eax,0x4
    cmp rax,rdx
    jae .L159
    movzx eax,BYTE PTR [rdi+0x2]
    cmp al,0x0
    jne .L64
    lea rax,[rdx-0x2]
    mov ecx,0x4
    cmp rcx,rax
    jae .L51
.L3a:
    mov BYTE PTR [rdi+rcx*1],0x1
    add rcx,0x2
    cmp rcx,rax
    jb .L3a
.L51:
    mov BYTE PTR [rdi+rcx*1],0x1
    mov rax,rdi
    mov rcx,rsi
    jmp .L6a
.L64:
    mov rax,rdi
    mov rcx,rsi
.L6a:
    mov esi,0x9
    cmp rsi,rdx
    jae .L151
    movzx esi,BYTE PTR [rax+0x3]
    cmp sil,0x0
    jne .Lb8
    lea rsi,[rdx-0x3]
    mov edi,0x9
    cmp rdi,rsi
    jae .Laf
.L98:
    mov BYTE PTR [rax+rdi*1],0x1
    add rdi,0x3
    cmp rdi,rsi
    jb .L98
.Laf:
    mov BYTE PTR [rax+rdi*1],0x1
.Lb8:
    mov esi,0x4
    mov edi,0x1
    cmp rdi,rsi
    jae .L149
.Lcb:
    cmp rsi,rdx
    jae .L141
    mov rdi,rsi
    imul rdi,rsi
    cmp rdi,rdx
    jae .L139
    movzx r8d,BYTE PTR [rax+rsi*1]
    cmp r8b,0x0
    jne .L122
    mov r8,rdx
    sub r8,rsi
    cmp rdi,r8
    jae .L118
.L102:
    mov BYTE PTR [rax+rdi*1],0x1
    add rdi,rsi
    cmp rdi,r8
    jb .L102
.L118:
    mov BYTE PTR [rax+rdi*1],0x1
.L122:
    add rsi,0x1
    mov edi,0x1
    cmp rdi,rsi
    jb .Lcb
    jmp .L149
.L139:
    mov rdx,rcx
    jmp .L16a
.L141:
    mov rdx,rcx
    jmp .L16a
.L149:
    mov rdx,rcx
    jmp .L16a
.L151:
    mov rdx,rcx
    jmp .L16a
.L159:
    mov rax,rdi
    mov rdx,rsi
    jmp .L16a
.L164:
    mov rax,rdi
    mov rdx,rsi
.L16a:
    ret
.L16b:
    mov eax,0x0
    cmp rdx,rsi
    setbe al
    ret
sieve:
    call .L16b
    cmp eax,0x0
    jne .L0
    ud2
.size sieve, .-sieve
