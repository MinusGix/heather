# A choice in place of the jump, though the chosen places decide where the next round loads from
.intel_syntax noprefix
.globl merge
.type merge, @function
.p2align 6
merge:
    push rbx
    push r12
    mov eax,0x0
    mov r10d,0x0
.L1:
    cmp rax,rcx
    jae .L4
    cmp r10,r9
    jae .L2
    mov r11d,DWORD PTR [rdx+rax*4]
    mov r12d,DWORD PTR [r8+r10*4]
    lea rbx,[rax+r10]
    cmp r11d,r12d
    cmova r11d,r12d
    mov DWORD PTR [rdi+rbx*4],r11d
    mov ebx,0x0
    setbe bl
    add rax,rbx
    xor rbx,0x1
    add r10,rbx
    jmp .L1
.L2:
    cmp rax,rcx
    jae .L5
.L3:
    mov r11d,DWORD PTR [rdx+rax*4]
    lea rbx,[rax+r10]
    mov DWORD PTR [rdi+rbx*4],r11d
    add rax,0x1
    cmp rax,rcx
    jb .L3
    jmp .L5
.L4:
    cmp r10,r9
    jae .L5
    mov r11d,DWORD PTR [r8+r10*4]
    lea rbx,[rax+r10]
    mov DWORD PTR [rdi+rbx*4],r11d
    add r10,0x1
    jmp .L4
.L5:
    mov rax,rdi
    mov rdx,rsi
    pop r12
    pop rbx
    ret
.size merge, .-merge
