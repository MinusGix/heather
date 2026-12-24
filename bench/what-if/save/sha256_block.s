# Words that are needed only after the loop are saved before it, and not in each round
.intel_syntax noprefix
.globl sha256_block
.type sha256_block, @function
.p2align 6
.L0:
    sub rsp,0x70
    mov eax,0x0
    mov QWORD PTR [rsp],rbx
    mov QWORD PTR [rsp+0x8],rbp
    mov QWORD PTR [rsp+0x10],r12
    mov QWORD PTR [rsp+0x18],r13
    mov QWORD PTR [rsp+0x20],r14
    mov QWORD PTR [rsp+0x28],r15
    cmp rax,0x30
    jae .L91
.L30:
    lea rcx,[rax+0xe]
    mov ecx,DWORD PTR [rdx+rcx*4]
    lea r9,[rax+0x9]
    mov r9d,DWORD PTR [rdx+r9*4]
    lea r10,[rax+0x1]
    mov r11d,DWORD PTR [rdx+r10*4]
    mov ebx,DWORD PTR [rdx+rax*4]
    add rax,0x10
    mov rbp,rcx
    ror ebp,0x11
    mov r12,rcx
    ror r12d,0x13
    xor ebp,r12d
    shr ecx,0xa
    xor ebp,ecx
    add ebp,r9d
    mov rcx,r11
    ror ecx,0x7
    mov r9,r11
    ror r9d,0x12
    xor ecx,r9d
    shr r11d,0x3
    xor ecx,r11d
    add ebp,ecx
    add ebp,ebx
    mov DWORD PTR [rdx+rax*4],ebp
    mov rax,r10
    cmp rax,0x30
    jb .L30
.L91:
    mov eax,DWORD PTR [rdi]
    mov ecx,DWORD PTR [rdi+0x4]
    mov r9d,DWORD PTR [rdi+0x8]
    mov r10d,DWORD PTR [rdi+0xc]
    mov r11d,DWORD PTR [rdi+0x10]
    mov ebx,DWORD PTR [rdi+0x14]
    mov ebp,DWORD PTR [rdi+0x18]
    mov r12d,DWORD PTR [rdi+0x1c]
    mov r13d,0x0
    mov QWORD PTR [rsp+0x30],r9
    mov QWORD PTR [rsp+0x38],r10
    mov QWORD PTR [rsp+0x40],r11
    mov QWORD PTR [rsp+0x48],rbx
    mov r14,rax
    mov r15,rcx
    mov QWORD PTR [rsp+0x50],rsi
    mov QWORD PTR [rsp+0x58],r10
    mov QWORD PTR [rsp+0x60],r9
    mov QWORD PTR [rsp+0x68],rcx
    cmp r13,0x40
    jae .L1a8
.Ld6:
    mov esi,DWORD PTR [r8+r13*4]
    mov r10d,DWORD PTR [rdx+r13*4]
    add r13,0x1
    mov r9,r11
    ror r9d,0x6
    mov rcx,r11
    ror ecx,0xb
    xor r9d,ecx
    mov rcx,r11
    ror ecx,0x19
    xor r9d,ecx
    add r12d,r9d
    mov rcx,rbx
    xor ecx,ebp
    mov r9,r11
    and r9d,ecx
    mov rcx,rbp
    xor ecx,r9d
    add r12d,ecx
    add r12d,esi
    add r12d,r10d
    mov rcx,r14
    ror ecx,0x2
    mov rsi,r14
    ror esi,0xd
    xor ecx,esi
    mov rsi,r14
    ror esi,0x16
    xor ecx,esi
    mov rsi,r15
    xor esi,DWORD PTR [rsp+0x30]
    mov r9,r14
    and r9d,esi
    mov rsi,r15
    and esi,DWORD PTR [rsp+0x30]
    xor r9d,esi
    add ecx,r9d
    mov rsi,r12
    add esi,ecx
    mov rcx,QWORD PTR [rsp+0x38]
    add ecx,r12d
    mov r9,QWORD PTR [rsp+0x30]
    mov QWORD PTR [rsp+0x38],r9
    mov QWORD PTR [rsp+0x30],r15
    mov r12,rbp
    mov r15,r14
    mov r14,rsi
    mov rbp,rbx
    mov rbx,r11
    mov r11,rcx
    cmp r13,0x40
    jb .Ld6
.L1a8:
    mov r9,QWORD PTR [rsp+0x60]
    mov rcx,QWORD PTR [rsp+0x68]
    mov r10,QWORD PTR [rsp+0x58]
    mov rsi,QWORD PTR [rsp+0x50]
    add eax,r14d
    mov DWORD PTR [rdi],eax
    add ecx,r15d
    mov DWORD PTR [rdi+0x4],ecx
    add r9d,DWORD PTR [rsp+0x30]
    mov DWORD PTR [rdi+0x8],r9d
    add r10d,DWORD PTR [rsp+0x38]
    mov DWORD PTR [rdi+0xc],r10d
    mov rax,QWORD PTR [rsp+0x40]
    add eax,r11d
    mov DWORD PTR [rdi+0x10],eax
    mov rax,QWORD PTR [rsp+0x48]
    add eax,ebx
    mov DWORD PTR [rdi+0x14],eax
    mov eax,DWORD PTR [rdi+0x18]
    add eax,ebp
    mov DWORD PTR [rdi+0x18],eax
    mov eax,DWORD PTR [rdi+0x1c]
    add eax,r12d
    mov DWORD PTR [rdi+0x1c],eax
    mov rbx,QWORD PTR [rsp]
    mov rbp,QWORD PTR [rsp+0x8]
    mov r12,QWORD PTR [rsp+0x10]
    mov r13,QWORD PTR [rsp+0x18]
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x28]
    mov rax,rdi
    mov rdx,rsi
    add rsp,0x70
    ret
.L213:
    mov eax,0x3f
    mov r10d,0x0
    cmp rax,rcx
    setb r10b
    mov eax,0x3f
    mov r11d,0x0
    cmp rax,r9
    setb r11b
    and r10d,r11d
    mov eax,0x7
    mov r11d,0x0
    cmp rax,rsi
    setb r11b
    and r11d,r10d
    mov rax,r11
    ret
.L253:
    sub rsp,0x28
    mov rax,rsi
    shl rax,0x2
    cmp rax,0x0
    jne .L284
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L2ff
.L284:
    mov r10,rcx
    shl r10,0x2
    cmp r10,0x0
    jne .L2b1
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L2ff
.L2b1:
    mov r11,rdx
    sub r11,rdi
    cmp rax,r11
    ja .L2f5
    mov rax,rdi
    sub rax,rdx
    cmp r10,rax
    ja .L2eb
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L2ff
.L2eb:
    mov eax,0x0
    jmp .L438
.L2f5:
    mov eax,0x0
    jmp .L438
.L2ff:
    shl rsi,0x2
    cmp rsi,0x0
    je .L3aa
    mov QWORD PTR [rsp+0x18],r15
    mov r15,r9
    shl r15,0x2
    cmp r15,0x0
    jne .L32d
    mov r15,QWORD PTR [rsp+0x18]
    jmp .L3aa
.L32d:
    mov QWORD PTR [rsp+0x20],r14
    mov r14,r8
    sub r14,r10
    cmp rsi,r14
    ja .L383
    sub r10,r8
    cmp r15,r10
    ja .L35c
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    jmp .L3aa
.L35c:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    mov rax,rcx
    mov rcx,r11
    jmp .L438
.L383:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    mov rax,rcx
    mov rcx,r11
    jmp .L438
.L3aa:
    shl rcx,0x2
    cmp rcx,0x0
    je .L420
    shl r9,0x2
    cmp r9,0x0
    je .L420
    mov rsi,r8
    sub rsi,QWORD PTR [rsp]
    cmp rcx,rsi
    ja .L403
    mov rcx,QWORD PTR [rsp]
    sub rcx,r8
    cmp r9,rcx
    jbe .L420
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
    jmp .L438
.L403:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
    jmp .L438
.L420:
    mov ecx,0x1
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
.L438:
    add rsp,0x28
    ret
sha256_block:
    call .L253
    cmp eax,0x0
    jne .L44d
    ud2
.L44d:
    call .L213
    cmp eax,0x0
    jne .L0
    ud2
.size sha256_block, .-sha256_block
