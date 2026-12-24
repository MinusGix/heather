// Runs one instruction at a time from a state that we choose, and writes down everything
// that it leaves behind. cases.py makes the input and reads the output. No libc, no C.
//
//     step < CASES > OUTCOMES
//
// The work is done in a signal handler. All of the code region is BRK, but for the one
// instruction, so whatever it does, a signal comes next. The kernel hands the handler a record
// of all registers, and loads them again from this record when the handler returns. So the
// handler writes down what is in the record, puts the next state into it, and returns. There
// is no other way in or out, and no instruction of ours changes a register in between.

// A case and an outcome have the same layout. cases.py knows it too.
        .equ X,       0         // x0 to x30, and behind them the stack pointer
        .equ PC_,     256
        .equ NZCV_,   264       // in bits 28 to 31
        .equ FPSR_,   272       // and FPCR behind it
        .equ WORD,    280       // the instruction
        .equ SIGNAL,  284       // which signal came, or 0 if it was a BRK
        .equ V,       288       // v0 to v31
        .equ BYTES,   800       // what the window holds
        .equ FAULT,   1824      // the address that the kernel names after a fault
        .equ STRAY,   1832      // how many pieces of 16 bytes changed elsewhere in the regions
        .equ SIZE,    1840

// The two regions. Nothing is mapped between them or near them. 64 KiB is the largest page.
// They aren't near a power of two, because many of the random numbers are.
        .equ CODE,    0x2a5c340000
        .equ DATA,    0x2a5c360000
        .equ REGION,  0x10000
        .equ START,   0x8000    // where the instruction is in the code region
        .equ WINDOW,  1024      // the end of the data region is the window, the rest is 0
        .equ TRAP,    0xd4200000        // BRK #0

// Linux's record for a handler: struct ucontext and struct sigcontext.
        .equ U_FAULT, 176
        .equ U_X,     184       // and behind them SP, PC and the flags
        .equ U_PC,    440
        .equ U_STATE, 448
        .equ U_MORE,  464       // more records, each with a number and a size
        .equ VECTORS, 0x46508001        // the number of the one with v0 to v31

        .equ SYS_LSEEK, 62
        .equ SYS_WRITE, 64
        .equ SYS_EXIT, 93
        .equ SYS_SIGALTSTACK, 132
        .equ SYS_SIGACTION, 134
        .equ SYS_MMAP, 222

        .macro  address reg, name
        adrp    \reg, \name
        add     \reg, \reg, :lo12:\name
        .endm
        .macro  call number
        mov     x8, #\number
        svc     #0
        .endm
// Ends the program with `code` if the last call failed.
        .macro  worked code
        cmn     x0, #4095
        mov     x9, #\code
        b.hs    failed
        .endm

        .bss
        .balign 16
left:   .skip 8                 // cases to go
case:   .skip 8                 // the one that runs
out:    .skip 8                 // where its outcome goes
first:  .skip 8                 // where the outcomes begin
begun:  .skip 8
back:   .skip 8                 // where the handler returns to
        .balign 16
stack:  .skip 0x40000

        .data
        .balign 8
action: .quad handler, 0x08000004, 0, -1        // SA_ONSTACK | SA_SIGINFO, all signals wait
alt:    .quad stack, 0, 0x40000

        .text
        .global _start
_start: mov     x0, #0
        mov     x1, #0
        mov     x2, #2          // to the end, to know how long the input is
        call    SYS_LSEEK
        worked  2
        mov     x19, x0
        mov     x1, #SIZE
        udiv    x20, x19, x1
        msub    x2, x20, x1, x19
        mov     x9, #3
        cbnz    x2, failed
        cbz     x20, failed

        mov     x0, #0          // the input
        mov     x1, x19
        mov     x2, #1
        mov     x3, #2          // MAP_PRIVATE
        mov     x4, #0
        mov     x5, #0
        call    SYS_MMAP
        worked  4
        mov     x21, x0
        mov     x0, #0          // the output
        mov     x1, x19
        mov     x2, #3
        mov     x3, #0x22       // MAP_PRIVATE | MAP_ANONYMOUS
        mov     x4, #-1
        mov     x5, #0
        call    SYS_MMAP
        worked  5
        address x9, left
        stp     x20, x21, [x9]
        stp     x0, x0, [x9, #16]

        ldr     x0, =CODE
        mov     x1, #REGION
        mov     x2, #7
        ldr     w3, =0x100022   // MAP_FIXED_NOREPLACE too
        mov     x4, #-1
        mov     x5, #0
        call    SYS_MMAP
        worked  6
        ldr     x1, =TRAP | TRAP << 32
        mov     x2, #REGION
1:      stp     x1, x1, [x0], #16
        subs    x2, x2, #16
        b.ne    1b
        ldr     x0, =DATA
        mov     x1, #REGION
        mov     x2, #3
        ldr     w3, =0x100022
        mov     x4, #-1
        mov     x5, #0
        call    SYS_MMAP
        worked  7

        address x0, alt
        mov     x1, #0
        call    SYS_SIGALTSTACK
        worked  8
        ldr     x19, =1 << 4 | 1 << 5 | 1 << 7 | 1 << 11        // ILL, TRAP, BUS, SEGV
2:      rbit    x0, x19
        clz     x0, x0
        mov     x1, #1
        lsl     x1, x1, x0
        bic     x19, x19, x1
        address x1, action
        mov     x2, #0
        mov     x3, #8
        call    SYS_SIGACTION
        worked  9
        cbnz    x19, 2b
        brk     #0              // into the handler, which starts the first case

failed: mov     x0, x9
        call    SYS_EXIT

// x0 is the signal and x2 the record. Every register but x30 and SP is free here.
handler:
        address x3, left
        ldp     x4, x5, [x3]            // cases to go, and the case
        ldp     x6, x7, [x3, #16]       // its outcome, and the first
        add     x8, x2, #U_MORE         // x8: the record of the vectors
        ldr     w10, =VECTORS
3:      ldp     w11, w12, [x8]
        cmp     w11, w10
        b.eq    4f
        add     x8, x8, x12
        cbnz    x12, 3b
        mov     x9, #10
        b       failed

4:      ldr     x9, [x3, #32]
        cbz     x9, next

// ## Write down
        add     x9, x2, #U_X
        mov     x10, x6
        mov     x11, #32                // x0 to x30 and SP
5:      ldr     x12, [x9], #8
        str     x12, [x10], #8
        subs    x11, x11, #1
        b.ne    5b
        ldp     x9, x10, [x2, #U_PC]
        and     x10, x10, #0xf0000000
        stp     x9, x10, [x6, #PC_]
        ldr     x9, [x8, #8]
        str     x9, [x6, #FPSR_]
        ldr     w9, [x5, #WORD]
        cmp     w0, #5                  // SIGTRAP
        csel    w0, wzr, w0, eq
        str     w9, [x6, #WORD]
        str     w0, [x6, #SIGNAL]
        ldr     x9, [x2, #U_FAULT]
        str     x9, [x6, #FAULT]
        add     x9, x8, #16
        add     x10, x6, #V
        mov     x11, #512
        str     x30, [x3, #40]
        bl      copy
        ldr     x9, =DATA + REGION - WINDOW
        add     x10, x6, #BYTES
        mov     x11, #WINDOW
        bl      copy

// Everything else in the two regions is as it was, or it is counted and repaired.
        mov     x13, #0
        ldr     x9, =DATA
        mov     x11, #REGION - WINDOW
        mov     x12, #0
        bl      same
        ldr     x9, =CODE + START       // the instruction itself may not change either
        ldr     w10, [x9]
        ldr     w11, [x5, #WORD]
        cmp     w10, w11
        cinc    x13, x13, ne
        ldr     w10, =TRAP
        str     w10, [x9]
        ldr     x9, =CODE
        mov     x11, #REGION
        ldr     x12, =TRAP | TRAP << 32
        bl      same
        str     x13, [x6, #STRAY]
        ldr     x30, [x3, #40]
        add     x5, x5, #SIZE
        add     x6, x6, #SIZE
        subs    x4, x4, #1
        b.eq    done

// ## The next case
next:   mov     x9, #1
        str     x9, [x3, #32]
        stp     x4, x5, [x3]
        str     x6, [x3, #16]
        str     x30, [x3, #40]
        add     x9, x5, #X
        add     x10, x2, #U_X
        mov     x11, #32
6:      ldr     x12, [x9], #8
        str     x12, [x10], #8
        subs    x11, x11, #1
        b.ne    6b
        ldp     x9, x10, [x5, #PC_]     // only the flags: user mode, 64 bits, nothing else set
        stp     x9, x10, [x2, #U_PC]
        ldr     x9, [x5, #FPSR_]
        str     x9, [x8, #8]
        ldr     w9, [x8, #4]            // This record is the last one. QEMU 8.2 would take the
        str     xzr, [x8, x9]           // vectors from the one for SVE, if it came behind.
        add     x9, x5, #V
        add     x10, x8, #16
        mov     x11, #512
        bl      copy
        add     x9, x5, #BYTES
        ldr     x10, =DATA + REGION - WINDOW
        mov     x11, #WINDOW
        bl      copy
        ldr     x9, =CODE + START
        ldr     w10, [x5, #WORD]
        str     w10, [x9]
        dc      cvau, x9                // the processor reads instructions by another way
        dsb     ish
        ic      ivau, x9
        dsb     ish
        isb
        ldr     x30, [x3, #40]
        ret

// ## All done
done:   ldr     x19, [x3, #24]
        sub     x20, x6, x19
7:      mov     x0, #1
        mov     x1, x19
        mov     x2, x20
        call    SYS_WRITE
        worked  11
        add     x19, x19, x0
        subs    x20, x20, x0
        b.ne    7b
        mov     x9, #0
        b       failed

// x11 bytes from x9 to x10.
copy:   ldp     x12, x14, [x9], #16
        stp     x12, x14, [x10], #16
        subs    x11, x11, #16
        b.ne    copy
        ret

// Counts in x13 where the x11 bytes at x9 aren't x12, and makes them so.
same:   ldp     x14, x15, [x9]
        cmp     x14, x12
        ccmp    x15, x12, #0, eq
        b.eq    8f
        stp     x12, x12, [x9]
        add     x13, x13, #1
8:      add     x9, x9, #16
        subs    x11, x11, #16
        b.ne    same
        ret
