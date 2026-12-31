# When can the linker remove a load?

In [libuv 1.52.1](https://github.com/libuv/libuv/blob/v1.52.1/src/unix/loop.c#L97)
the event loop registers a callback.

```c
err = uv_async_init(loop, &loop->wq_async, uv__work_done);
```

The third argument is a function pointer. On System V x86-64 it
goes in RDX. In both the GCC and the Clang object the compiler
asks for a load from the global offset table (GOT). GNU ld can see
the definition. In these links it changes the instruction to compute
the address directly.

We [linked every audited object](../../examples/c/lift_libuv.py)
twice per compiler, once with `--no-relax` and once with the default
settings. Within each pair the object and the entry address are the
same. For each pair Heather checks **exactly five changed bytes in
the whole function**, the opcode and four displacement bytes.

| Linux build | Symbol bytes | Field count | Offset in `uv_loop_init` | Load | Direct address |
| --- | ---: | ---: | ---: | --- | --- |
| GCC | 858 | 19 | 736 | `48 8b 15 c1 94 01 00` | `48 8d 15 59 16 ff ff` |
| Clang | 729 | 19 | 624 | `48 8b 15 29 56 01 00` | `48 8d 15 59 35 ff ff` |

## Follow the GCC link

The unrelaxed `mov` starts at `0x16b00`. Adding its signed displacement
to the next address gives `0x16b07 + 0x194c1 = 0x2ffc8`. That
**slot** holds the callback address. Its dynamic relocation is a 24-byte ELF64
`R_X86_64_RELATIVE` row with offset `0x2ffc8`, type 8, symbol 0 and
addend `0x8160`. At load bias `B` the word at `B + 0x2ffc8` should
therefore be `B + 0x8160`.

The relaxed `lea` starts at the same address. Its signed displacement
gives `0x16b07 - 0xe9a7 = 0x8160`. The Clang version uses site
`0x14990`, slot `0x29fc0` and destination `0x7ef0`. The numbers here
are link-specific. The proofs quantify over the common load bias.

## What gets proved

1. [The object reader](../../examples/c/object/relocations.hthr)
   checks the fields, including the original `R_X86_64_REX_GOTPCRELX`
   tag and addend −4. An address book distinguishes the definition,
   linkage stub and GOT slot for one symbol. [The relaxation](../../examples/c/object/relax.hthr)
   requires a 64-bit RIP-relative MOV, checks that the prefix bytes
   are inside this interval and outside other fields, and changes only
   the opcode. It preserves the destination register.
2. [The address calculation](../../examples/c/object/fixup.hthr)
   checks the signed 32-bit displacement. [Reconstruction](../../examples/c/object/relocated.hthr)
   checks the whole linked interval and all instruction decodes.
   The two functions contain 191 and 162 instructions respectively.
3. [The paired certificate](../../examples/c/object/transition.hthr)
   checks that the same byte offset is a real instruction start on
   both paths. Both names, the relocation's symbol index, the undefined
   global spelling `uv__work_done`, the uses of that symbol in the two
   address books and both reconstructed intervals are part of the check.
4. [The machine proof](../../examples/c/object/materialize.hthr)
   executes the corresponding instructions. Each advances RIP by
   seven bytes, writes RDX, and leaves its own memory and the rest of
   the thread view alone. The two images may have different memory.
   Starting with equal non-memory views and the required access rights,
   the final non-memory views agree **if and only if** the readable
   word in the first image satisfies [the dynamic relocation](../../examples/c/object/slot.hthr).
   A wrong value in a readable slot therefore matters. The direct form
   needs no read of that slot.

In `steps.hthr` the theorem `rewrite` packages these facts.
Use `rewrite.execute` with both installation premises, the entry at
the measured instruction, the initial view relation and the access
premises. This result is local to the instruction. It does not establish
which calls of `uv_loop_init` reach it, what the callback does or whether
the loader ran correctly. The [generator](../../examples/c/relax_link.py)
reads the executable, chooses the relocation row and proposes symbol
addresses using GNU tools. Their correspondence to the deployed
images remains external. The actual row bytes and arithmetic are checked.

The arena kernel replayed 28,339 entries for GCC and 28,263 for
Clang. The 3,267-entry dependency closure of `Pair::exact` also
replayed in both kernels. Each proof used zero axioms. Heather rejected
seven edits per compiler. They change the slot offset, type, symbol,
addend, each instruction's register and the callback name separately.

## Repeat it

From [the audited Linux builds](../../examples/c/README.md#repeat-the-libuv-experiment),
use fresh output paths. Both links keep the local names. No compiler
flag change or edited C source is needed.

```sh
for cc in gcc clang; do
  build=target/uv-linux/$cc
  inventory=$build/audit/inventory.json
  a=target/load-$cc
  b=target/address-$cc
  python3 examples/c/lift_libuv.py "$LIBUV" "$inventory" --link-only --no-relax --out "$a"
  python3 examples/c/lift_libuv.py "$LIBUV" "$inventory" --link-only --out "$b"
  python3 examples/c/relax_link.py "$build/CMakeFiles/uv_a.dir/src/unix/loop.c.o" uv_loop_init \
    --load "$a/whole" "$a/whole.map" --lea "$b/whole" "$b/whole.map" \
    --controls --out "target/relaxation-$cc"
done
```

See the [AMD64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI)
for relocation arithmetic and the linker optimizations in Appendix B.
The reader covers this particular form of GOT optimization. Other
opcodes, unresolved bindings or ambiguous slot choices can leave the
driver without a verdict.

## What if the slot is still there?

In a separate queue client we linked the Clang loop object with
GCC's `threadpool.c.o`. Both the default link and `--no-relax`
have a `.got` entry at `0x29fc0` with a `RELATIVE` relocation for
`uv__work_done` at `0x83b0`. Yet at `uv_loop_init + 624` in the
default link, `48 8d 15 d9 37 ff ff` computes the address directly.
The other link loads the slot with `48 8b 15 e9 53 01 00`.

The first reader treated the existence of a slot as decisive for
every reference to a symbol. It refused this link at `0x14bd1`.
The [reader](../../examples/c/relocate.py) now uses the proposed
opcode to choose between these two rules at each relocation. It
still derives the destination from the symbol table or dynamic
relocation independently of the displacement. The same paired proof
checks both equations, the other bytes and the register result. Its
arena replay had 28,263 entries and zero axioms.
