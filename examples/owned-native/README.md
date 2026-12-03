# `owned fn` kernels, compiled to native code

`kernels.hthr` holds small `owned fn` kernels: a lexer's identifier scan, an
in-place word add, tabs to spaces, sums by loop and by recursion, a span copy,
a `u32` sum that wraps, and an eight-word update. `heather compile-owned` places, plans and lowers each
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

`byte_at` and `axpy` are refused, each with its reason. `byte_at` takes a
`Nat`, a word of no fixed width. `axpy`'s loop would take nine words
(issues/owned-lifted-loop-words-past-eight.md).

`filters.hthr` holds Linux filters that read real standard input and write
real standard output (`io::read`, `io::write`, `io::exit`;
`docs/native/owned-native-cli.md` §6): `echo_once`, `cat` and `untab`.

```sh
heather compile-owned examples/owned-native/filters.hthr cat --elf cat \
    --arg zeros:0 --arg zeros:4096 --arg 4096 --no-certify
printf 'a\tb\n' | ./cat
```

`echo_once` is certified; the looping filters are built `--no-certify`
until their certificates fit the kernel's budget
(issues/compile-owned-certificate-fuel-io.md).
