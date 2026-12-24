# The two addresses that meet are computed first, so that neither has an index
.intel_syntax noprefix
.globl bubble_pass
.type bubble_pass, @function
.p2align 6
bubble_pass:
    sub rdx,0x1
    mov eax,0x0
    cmp rax,rdx
    jae .L5
.L2:
    lea r10,[rdi+rax*4]
    mov ecx,DWORD PTR [r10]
    lea r8,[rax+0x1]
    mov r9d,DWORD PTR [rdi+r8*4]
    cmp r9d,ecx
    jae .L3
    mov DWORD PTR [rdi+rax*4],r9d
    lea r11,[rdi+r8*4]
    mov DWORD PTR [r11],ecx
    mov rax,r8
    jmp .L4
.L3:
    mov rax,r8
.L4:
    cmp rax,rdx
    jb .L2
.L5:
    mov rax,rdi
    mov rdx,rsi
    ret
.size bubble_pass, .-bubble_pass
