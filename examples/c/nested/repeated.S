/* Copy from the second argument to the first. Matches RepMovs::code. */
        .text
        .p2align 4
        .globl bank_copy
        .hidden bank_copy
        .type bank_copy, @function
bank_copy:
        mov %rdi, %rax
        mov %rdx, %rcx
        rep movsb
        ret
        .size bank_copy, .-bank_copy
        .section .note.GNU-stack,"",@progbits
