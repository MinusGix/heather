---
title: The code around a system call moves words that could stay where they are
status: open
labels: [k1,native,machine-code,registers]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A `cat` in the compiler's language (`pass_part` in `lib/native/examples/pass.hthr` until f4535fef1) has 112 bytes and 30 more to start it. The example is an ordinary loop with `send_all` now, which has more of the same moves. [By hand](../lib/x86/Thread/Programs/Pass.hthr) it has 65 with the start. This is its loop, as `objdump` shows it:

```
100: mov  rdx,rsi          the length, for `read`
     mov  rsi,rdi          the pointer
     call read
     mov  rdi,rsi          and both back
     mov  rsi,rdx
     cmp  rax,-4
     je   100              6 bytes
     lea  rcx,[rax-1]
     cmp  rcx,0x1000
     jae  155              6 bytes
     mov  rdx,rax          the length, for `write`
     mov  r8,rax
     mov  r9,rdi           nobody reads r9
     mov  r10,rsi
     mov  rsi,rdi
     call write
     mov  rcx,rax
     mov  rax,r8
     mov  rdi,rsi          and all of it back
     mov  rsi,r10
     cmp  rcx,rax
     je   100              6 bytes
155: ret
```

None of this matters for the speed, next to a system call. It matters because the same choices are made around every call. In the order in which they are worth it:

1. **The words of a loop have the same places in every round, and nobody asks which places the calls in it want.** `rsi` and `rdx` for the pointer and the length would save eight of the moves here. The loop takes the places in which the routine got them.
2. **`mov r9,rdi` saves a word that is never read.** The pointer comes back in `rsi`, and the plan takes it from there.
3. **The code of a call that is used once could stand in place of the `call`.** That saves the `call`, the `ret` and the word on the stack.
4. **Jumps have 6 bytes.** Each of these three would fit in 2.
5. `mov edi,0` and `mov eax,0` in the code of `read` have 5 bytes, and `xor` has 2. They are written by hand in `machine/given`, for all numbers alike.

## Done when
The loop has no move that brings a word back to where it was, and jumps that fit [are short](native-short-jumps.md).
