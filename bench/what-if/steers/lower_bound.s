# A choice in place of the jump, though the chosen words decide where the next round loads from
.intel_syntax noprefix
.globl lower_bound
.type lower_bound, @function
.p2align 6
lower_bound:
    mov eax,0x0
    cmp rax,rdx
    jae .L3
.L1:
    mov rsi,rdx
    sub rsi,rax
    shr rsi,1
    mov r8,rax
    add r8,rsi
    lea r9,[r8+0x1]
    cmp DWORD PTR [rdi+r8*4],ecx
    cmovb rax,r9
    cmovae rdx,r8
    cmp rax,rdx
    jb .L1
.L3:
    ret
.size lower_bound, .-lower_bound
