# Registers that belong to the caller are saved once, before the loops
.intel_syntax noprefix
.globl sha256_block
.type sha256_block, @function
.p2align 6
sha256_block:
    push r15
    push r14
    push r13
    push r12
    push rbp
    push rbx
    sub rsp,0x48
    mov QWORD PTR [rsp],rsi
    mov rax,0x0
.L1:
    cmp rax,0x30
    jae .L2
    mov rcx,rax
    add rcx,0x1
    mov r9,rax
    add r9,0xe
    mov r9d,DWORD PTR [rdx+r9*4]
    mov r10,r9
    shr r10d,0x11
    mov r11,r9
    shl r11d,0xf
    or r10d,r11d
    mov r11,r9
    shr r11d,0x13
    mov rsi,r9
    shl esi,0xd
    or r11d,esi
    xor r10d,r11d
    shr r9d,0xa
    xor r10d,r9d
    mov rsi,rax
    add rsi,0x9
    mov esi,DWORD PTR [rdx+rsi*4]
    add r10d,esi
    mov esi,DWORD PTR [rdx+rcx*4]
    mov r9,rsi
    shr r9d,0x7
    mov r11,rsi
    shl r11d,0x19
    or r9d,r11d
    mov r11,rsi
    shr r11d,0x12
    mov r15,rsi
    shl r15d,0xe
    or r11d,r15d
    xor r9d,r11d
    shr esi,0x3
    xor r9d,esi
    add r10d,r9d
    mov esi,DWORD PTR [rdx+rax*4]
    add r10d,esi
    add rax,0x10
    mov DWORD PTR [rdx+rax*4],r10d
    mov rax,rcx
    jmp .L1
.L2:
    mov rax,rdx
    mov ecx,DWORD PTR [rdi]
    mov edx,DWORD PTR [rdi+0x4]
    mov r9d,DWORD PTR [rdi+0x8]
    mov r10d,DWORD PTR [rdi+0xc]
    mov r11d,DWORD PTR [rdi+0x10]
    mov esi,DWORD PTR [rdi+0x14]
    mov r15d,DWORD PTR [rdi+0x18]
    mov r14d,DWORD PTR [rdi+0x1c]
    mov r13,0x0
    mov QWORD PTR [rsp+0x20],rcx
    mov QWORD PTR [rsp+0x40],rdi
.L3:
    cmp r13,0x40
    jae .L4
    mov r12,r13
    add r12,0x1
    mov rbp,r11
    shr ebp,0x6
    mov rbx,r11
    shl ebx,0x1a
    or ebp,ebx
    mov rbx,r11
    shr ebx,0xb
    mov rdi,r11
    shl edi,0x15
    or ebx,edi
    xor ebp,ebx
    mov rdi,r11
    shr edi,0x19
    mov rbx,r11
    shl ebx,0x7
    or edi,ebx
    xor ebp,edi
    add r14d,ebp
    mov rdi,r11
    and edi,esi
    mov rbx,r11
    not ebx
    and ebx,r15d
    xor edi,ebx
    add r14d,edi
    mov edi,DWORD PTR [r8+r13*4]
    add r14d,edi
    mov edi,DWORD PTR [rax+r13*4]
    add r14d,edi
    mov rdi,QWORD PTR [rsp+0x20]
    shr edi,0x2
    mov rbx,QWORD PTR [rsp+0x20]
    shl ebx,0x1e
    or edi,ebx
    mov rbx,QWORD PTR [rsp+0x20]
    shr ebx,0xd
    mov rbp,QWORD PTR [rsp+0x20]
    shl ebp,0x13
    or ebx,ebp
    xor edi,ebx
    mov rbx,QWORD PTR [rsp+0x20]
    shr ebx,0x16
    mov rbp,QWORD PTR [rsp+0x20]
    shl ebp,0xa
    or ebx,ebp
    xor edi,ebx
    mov rbx,QWORD PTR [rsp+0x20]
    and ebx,edx
    mov rbp,QWORD PTR [rsp+0x20]
    and ebp,r9d
    xor ebx,ebp
    mov rbp,rdx
    and ebp,r9d
    xor ebx,ebp
    add edi,ebx
    add r10d,r14d
    add r14d,edi
    mov r13,r12
    mov QWORD PTR [rsp+0x28],r11
    mov r11,r10
    mov r10,r9
    mov r9,rdx
    mov rdx,QWORD PTR [rsp+0x20]
    mov QWORD PTR [rsp+0x20],r14
    mov r14,r15
    mov r15,rsi
    mov rsi,QWORD PTR [rsp+0x28]
    jmp .L3
.L4:
    mov rdi,QWORD PTR [rsp+0x40]
    mov rax,QWORD PTR [rsp+0x20]
    mov r8,r10
    mov r10,rsi
    mov rsi,r9
    mov r9,r11
    mov r11,r15
    add ecx,eax
    mov DWORD PTR [rdi],ecx
    mov eax,DWORD PTR [rdi+0x4]
    add eax,edx
    mov DWORD PTR [rdi+0x4],eax
    mov eax,DWORD PTR [rdi+0x8]
    add eax,esi
    mov DWORD PTR [rdi+0x8],eax
    mov eax,DWORD PTR [rdi+0xc]
    add eax,r8d
    mov DWORD PTR [rdi+0xc],eax
    mov eax,DWORD PTR [rdi+0x10]
    add eax,r9d
    mov DWORD PTR [rdi+0x10],eax
    mov eax,DWORD PTR [rdi+0x14]
    add eax,r10d
    mov DWORD PTR [rdi+0x14],eax
    mov eax,DWORD PTR [rdi+0x18]
    add eax,r11d
    mov DWORD PTR [rdi+0x18],eax
    mov eax,DWORD PTR [rdi+0x1c]
    add eax,r14d
    mov DWORD PTR [rdi+0x1c],eax
    mov rax,rdi
    mov rdx,QWORD PTR [rsp]
    add rsp,0x48
    pop rbx
    pop rbp
    pop r12
    pop r13
    pop r14
    pop r15
    ret
.size sha256_block, .-sha256_block
