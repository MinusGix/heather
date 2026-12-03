# `owned fn` kernels, compiled to native code

`kernels.hthr` holds small `owned fn` kernels: a lexer's identifier scan (its
loop test under `&&`, and again leaving by `break`), a lower-case prefix and a
checksum by `for x in xs` over a list, in-place word adds over `u64` and `u32`
(the `u32` one wraps at 2^32), tabs to spaces, sums by loop and by recursion, a
span copy, a `u32` sum that wraps, a `u32` minimum, and an eight-word update. `heather compile-owned` places, plans and lowers each
one through the bytes level. It kernel-checks a certificate for the bytes,
then writes a static Linux ELF or a System V `.s` file
(`docs/native/owned-native-cli.md`).

```sh
# A static ELF entered through the certified start code: the answer is the exit status.
heather compile-owned examples/owned-native/kernels.hthr ident_end --elf ident_end \
    --arg 'str:foo bar' --arg 7 --arg 0
./ident_end; echo $?            # 3

# The --report harness writes the answer words and the &mut buffers; --run reads them back.
heather compile-owned examples/owned-native/kernels.hthr add_into64 --report --run \
    --arg 1,2,3 --arg 10,20,30 --arg 3
# ran: dst = [11, 22, 33]

# A System V function to link from C; the file states its C declaration.
heather compile-owned examples/owned-native/kernels.hthr untab --asm untab.s
cc main.c untab.s               # void untab(uint8_t *buf, uint64_t buf_len, uint64_t n);
```

A sequence parameter is passed as its address and its element count. The
certificate is written beside the output as `<stem>_certificate.hthr`.
`heather check -L lib/std -L lib -L examples/owned-native` rechecks it.

The certificate also states the composed `EndToEnd` at the bytes, for every
level-2 specification of the program (docs/native/owned-native-cli.md §2).

`wide16` keeps sixteen words live at once, more than the registers: the
planner stores one to a frame slot and loads it back where it is added.
`byte_at`, `axpy` and `wide24` are refused, each with its reason. `wide24`
keeps twenty-four words live at once, past the registers and the eight frame
slots a routine has, and the planner's own report says so. `byte_at` takes a
`Nat`, a word of no fixed width. `axpy`'s loop would take nine words
(issues/owned-lifted-loop-words-past-eight.md).
