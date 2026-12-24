# In both loops the shift stays in `rcx`, and nothing is moved out of the way
.intel_syntax noprefix
.globl radix_sort
.p2align 6
.type radix_sort.before, @function
radix_sort.before:
.L402500:
    sub rsp,0x20
    mov eax,0x0
    mov QWORD PTR [rsp],rsi
    cmp rax,0x100
    jae .L402531
.L402519:
    mov DWORD PTR [r8+rax*4],0x0
    add rax,0x1
    cmp rax,0x100
    jb .L402519
.L402531:
    mov eax,DWORD PTR [rsp+0x28]
    cmp rax,0x20
    jae .L402598
    mov eax,DWORD PTR [rsp+0x30]
    mov esi,0x0
    mov rcx,QWORD PTR [rsp+0x28]
    mov r10d,esi
    cmp r10,rax
    jae .L402588
.L402559:
    mov r10d,DWORD PTR [rdx+r10*4]
    shr r10d,cl
    movzx r10d,r10b
    mov r11d,DWORD PTR [r8+r10*4]
    add r11d,0x1
    mov DWORD PTR [r8+r10*4],r11d
    add esi,0x1
    mov r10d,esi
    cmp r10,rax
    jb .L402559
.L402588:
    mov QWORD PTR [rsp+0x28],rcx
    mov rax,r8
    mov rcx,r9
    jmp .L4025d5
.L402598:
    mov eax,DWORD PTR [rsp+0x30]
    mov ecx,0x0
    mov esi,ecx
    cmp rsi,rax
    jae .L4025cf
.L4025ac:
    mov esi,0x0
    movzx esi,sil
    mov r10d,DWORD PTR [r8+rsi*4]
    add r10d,0x1
    mov DWORD PTR [r8+rsi*4],r10d
    add ecx,0x1
    mov esi,ecx
    cmp rsi,rax
    jb .L4025ac
.L4025cf:
    mov rax,r8
    mov rcx,r9
.L4025d5:
    mov esi,0x0
    mov r8d,0x0
    cmp rsi,0x100
    jae .L402609
.L4025ed:
    mov r9d,DWORD PTR [rax+rsi*4]
    mov DWORD PTR [rax+rsi*4],r8d
    add rsi,0x1
    add r8d,r9d
    cmp rsi,0x100
    jb .L4025ed
.L402609:
    mov esi,DWORD PTR [rsp+0x28]
    cmp rsi,0x20
    jae .L4026d0
    mov esi,DWORD PTR [rsp+0x30]
    mov r8d,0x0
    mov QWORD PTR [rsp+0x8],r13
    mov QWORD PTR [rsp+0x10],r14
    mov QWORD PTR [rsp+0x18],r15
    mov r9,rcx
    mov rcx,QWORD PTR [rsp+0x28]
    mov r10,QWORD PTR [rsp+0x30]
    mov r11,QWORD PTR [rsp]
    mov r13d,r8d
    cmp r13,rsi
    jae .L4026b0
.L40264a:
    mov r13d,DWORD PTR [rdx+r13*4]
    mov r14d,r13d
    shr r14d,cl
    movzx r14d,r14b
    mov r15d,DWORD PTR [rax+r14*4]
    cmp r15d,r10d
    jae .L402698
    mov DWORD PTR [rdi+r15*4],r13d
    add r15d,0x1
    mov DWORD PTR [rax+r14*4],r15d
    add r8d,0x1
    mov r13d,r8d
    cmp r13,rsi
    jb .L40264a
    jmp .L4026b0
.L402698:
    add r15d,0x1
    mov DWORD PTR [rax+r14*4],r15d
    add r8d,0x1
    mov r13d,r8d
    cmp r13,rsi
    jb .L40264a
.L4026b0:
    mov r13,QWORD PTR [rsp+0x8]
    mov r14,QWORD PTR [rsp+0x10]
    mov r15,QWORD PTR [rsp+0x18]
    mov rdx,r11
    mov rsi,r9
    mov rcx,rax
    mov rax,rdi
    jmp .L402763
.L4026d0:
    mov esi,DWORD PTR [rsp+0x30]
    mov r8d,0x0
    mov QWORD PTR [rsp+0x8],r14
    mov QWORD PTR [rsp+0x10],r15
    mov r9,QWORD PTR [rsp+0x30]
    mov r10,QWORD PTR [rsp]
    mov r11d,r8d
    cmp r11,rsi
    jae .L40274d
.L4026f9:
    mov r11d,DWORD PTR [rdx+r11*4]
    mov r14d,0x0
    movzx r14d,r14b
    mov r15d,DWORD PTR [rax+r14*4]
    cmp r15d,r9d
    jae .L402735
    mov DWORD PTR [rdi+r15*4],r11d
    add r15d,0x1
    mov DWORD PTR [rax+r14*4],r15d
    add r8d,0x1
    mov r11d,r8d
    cmp r11,rsi
    jb .L4026f9
    jmp .L40274d
.L402735:
    add r15d,0x1
    mov DWORD PTR [rax+r14*4],r15d
    add r8d,0x1
    mov r11d,r8d
    cmp r11,rsi
    jb .L4026f9
.L40274d:
    mov r14,QWORD PTR [rsp+0x8]
    mov r15,QWORD PTR [rsp+0x10]
    mov rdx,r10
    mov rsi,rcx
    mov rcx,rax
    mov rax,rdi
.L402763:
    add rsp,0x20
    ret
.L402768:
    mov eax,DWORD PTR [rsp+0x10]
    mov r10d,0x0
    cmp rax,rcx
    setbe r10b
    mov r11d,0x0
    cmp r9,0xff
    seta r11b
    and r10d,r11d
    mov r11d,0x0
    cmp rax,rsi
    setbe r11b
    and r11d,r10d
    mov rax,r11
    ret
.L4027a1:
    sub rsp,0x20
    mov eax,0x0
    mov QWORD PTR [rsp],rax
    mov rax,QWORD PTR [rsp+0x28]
    mov QWORD PTR [rsp+0x8],rax
    mov QWORD PTR [rsp+0x10],rdi
    mov QWORD PTR [rsp+0x18],rsi
    mov rdi,rdx
    mov rsi,rcx
    mov rdx,QWORD PTR [rsp+0x10]
    mov rcx,QWORD PTR [rsp+0x18]
    call .L402500
    mov rdi,QWORD PTR [rsp+0x10]
    mov r8,rsi
    mov rsi,QWORD PTR [rsp+0x18]
    mov r9,rcx
    mov rcx,rdx
    mov rdx,r9
    mov r9d,0x8
    mov QWORD PTR [rsp],r9
    mov r10,QWORD PTR [rsp+0x28]
    mov QWORD PTR [rsp+0x8],r10
    mov QWORD PTR [rsp+0x10],rax
    mov QWORD PTR [rsp+0x18],rcx
    mov r9,r8
    mov r8,rdx
    mov rdx,rax
    call .L402500
    mov rdi,rcx
    mov rcx,QWORD PTR [rsp+0x18]
    mov r8,rsi
    mov rsi,rdx
    mov rdx,rax
    mov rax,QWORD PTR [rsp+0x10]
    mov r9d,0x10
    mov QWORD PTR [rsp],r9
    mov r10,QWORD PTR [rsp+0x28]
    mov QWORD PTR [rsp+0x8],r10
    mov QWORD PTR [rsp+0x10],rdx
    mov QWORD PTR [rsp+0x18],rsi
    mov rsi,rcx
    mov rcx,QWORD PTR [rsp+0x18]
    mov r9,r8
    mov r8,rdi
    mov rdi,rax
    call .L402500
    mov rdi,rcx
    mov rcx,rdx
    mov rdx,QWORD PTR [rsp+0x10]
    mov r8,rsi
    mov rsi,QWORD PTR [rsp+0x18]
    mov r9d,0x18
    mov QWORD PTR [rsp],r9
    mov r10,QWORD PTR [rsp+0x28]
    mov QWORD PTR [rsp+0x8],r10
    mov r9,r8
    mov r8,rdi
    mov rdi,rdx
    mov rdx,rax
    call .L402500
    add rsp,0x20
    ret
.L4028a0:
    sub rsp,0x28
    mov rax,rsi
    shl rax,0x2
    cmp rax,0x0
    jne .L4028d1
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L40294c
.L4028d1:
    mov r10,rcx
    shl r10,0x2
    cmp r10,0x0
    jne .L4028fe
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L40294c
.L4028fe:
    mov r11,rdx
    sub r11,rdi
    cmp rax,r11
    ja .L402942
    mov rax,rdi
    sub rax,rdx
    cmp r10,rax
    ja .L402938
    mov QWORD PTR [rsp],rdx
    mov QWORD PTR [rsp+0x8],r8
    mov QWORD PTR [rsp+0x10],r9
    mov rax,rsi
    mov r10,rdi
    mov r11,rcx
    jmp .L40294c
.L402938:
    mov eax,0x0
    jmp .L402a85
.L402942:
    mov eax,0x0
    jmp .L402a85
.L40294c:
    shl rsi,0x2
    cmp rsi,0x0
    je .L4029f7
    mov QWORD PTR [rsp+0x18],r15
    mov r15,r9
    shl r15,0x2
    cmp r15,0x0
    jne .L40297a
    mov r15,QWORD PTR [rsp+0x18]
    jmp .L4029f7
.L40297a:
    mov QWORD PTR [rsp+0x20],r14
    mov r14,r8
    sub r14,r10
    cmp rsi,r14
    ja .L4029d0
    sub r10,r8
    cmp r15,r10
    ja .L4029a9
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    jmp .L4029f7
.L4029a9:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    mov rax,rcx
    mov rcx,r11
    jmp .L402a85
.L4029d0:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov r14,QWORD PTR [rsp+0x20]
    mov r15,QWORD PTR [rsp+0x18]
    mov rax,rcx
    mov rcx,r11
    jmp .L402a85
.L4029f7:
    shl rcx,0x2
    cmp rcx,0x0
    je .L402a6d
    shl r9,0x2
    cmp r9,0x0
    je .L402a6d
    mov rsi,r8
    sub rsi,QWORD PTR [rsp]
    cmp rcx,rsi
    ja .L402a50
    mov rcx,QWORD PTR [rsp]
    sub rcx,r8
    cmp r9,rcx
    jbe .L402a6d
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
    jmp .L402a85
.L402a50:
    mov ecx,0x0
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
    jmp .L402a85
.L402a6d:
    mov ecx,0x1
    mov rsi,rax
    mov r8,QWORD PTR [rsp+0x8]
    mov r9,QWORD PTR [rsp+0x10]
    mov rax,rcx
    mov rcx,r11
.L402a85:
    add rsp,0x28
    ret
.size radix_sort.before, .-radix_sort.before
.type radix_sort, @function
radix_sort:
    call .L4028a0
    cmp eax,0x0
    jne .L402a9a
    ud2
.L402a9a:
    call .L402768
    cmp eax,0x0
    jne .L4027a1
    ud2
    nop WORD PTR [rax+rax*1+0x0]
.size radix_sort, .-radix_sort
.section .note.GNU-stack,"",@progbits
