/* The code from lib/x86/Thread/Programs/Memcpy.hthr, hidden so that
   the two tail transfers are resolved by the static linker. */
        .text
        .p2align 4
        .globl memcpy
        .hidden memcpy
        .type memcpy, @function
memcpy:
        mov %rdi, %rax
        xor %ecx, %ecx
.Lloop:
        cmp %rdx, %rcx
        je .Lend
        movb (%rsi,%rcx), %r8b
        movb %r8b, (%rdi,%rcx)
        inc %rcx
        jmp .Lloop
.Lend:
        ret
        .size memcpy, .-memcpy
        .section .note.GNU-stack,"",@progbits
