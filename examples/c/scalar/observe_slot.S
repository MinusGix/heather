/* System V x86-64. Initialize a word no caller can demand that a callee
 * preserve. Return its observed contents in RDX alongside the C answer.
 * Normal C clients have no such observation in their source contract. */
        .text
        .globl observe_slot
        .type observe_slot,@function
observe_slot:
        subq    $8, %rsp
        movq    $0, -16(%rsp)
        call    uv_translate_sys_error
        movl    %eax, %eax
        movq    -16(%rsp), %rdx
        addq    $8, %rsp
        ret
        .size observe_slot, .-observe_slot
        .section .note.GNU-stack,"",@progbits
