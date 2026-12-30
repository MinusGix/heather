# When two correct C functions have the same address

Keep all the C sources, compiler flags and objects fixed. Change one linker
option. Both searches still return exactly what the source says for every
valid input. **One C caller can now distinguish the links.** In one DLL it
even matters whether we ask the same question directly or through a
separately compiled helper.

| LLD 22.1.8 setting | `find_byte` | `find_in_lanes` | Direct comparison | Through `equal` | Compare the exports |
| --- | --- | --- | --- | --- | --- |
| `/opt:noicf` | `0x1030` | `0x1000` | false | false | different |
| `/opt:safeicf` | `0x1030` | `0x1000` | false | false | different |
| `/opt:icf` | `0x1000` | `0x1000` | false | **true** | equal |

Addresses are relative to the module base. The first two files are
byte-for-byte identical. The [client](../../examples/c/identity/ask.c)
loaded each DLL through Wine, resolved all four exports by name and called
the searches 186,368 times per DLL. All **559,104** calls agreed with
`memchr`. These are every string of length 0 through 5 on three bytes, all
256 needles and both functions. An extra matching byte sits immediately
outside each requested range. The universal argument is separate.

## What the C program asks

The [original](../../bench/programs/find_in_lanes/find_in_lanes.c)
has a short-circuit guard. The [other definition](../../examples/c/early.c)
returns early inside the loop. They have different external names and
the same type. The [two calls](../../examples/c/identity/call.c) ask

```c
int direct(void) {
    return find_byte == find_in_lanes;
}

int separate(void) {
    return equal(find_byte, find_in_lanes);
}
```

[`equal`](../../examples/c/identity/equal.c) simply tests its parameters
for equality. Under the C rules for [function designators](https://www.sigbus.info/n1570#6.3.2.1p4)
and [pointer equality](https://www.sigbus.info/n1570#6.5.9p6), two
pointers to different functions compare unequal. Both answers should be
false. We assume ordinary external definitions in one program, with no
aliases, symbol redirection or interposition. The [source rule](../../examples/c/identity/comparison.hthr)
reads seven expanded intervals, including the function-pointer typedef,
declarations and bodies. It binds the arguments, substitutes the actual
function identities into the helper and computes both answers. As in the
[search proof](../../examples/c/README.md#load-a-function), the driver,
selection of the intervals and surrounding declaration environment need
review. This is a small grammar for these expressions.

## What survived the link

`clang-cl` compiled the two definitions together and the two callers and
helper in separate translation units. Recompiling the saved `.i` files
with the same driver gave the same three objects, 968, 1,008 and 791
bytes. In `pair.obj` the functions each occupy 34 bytes. They both
start at offset zero in a section named `.text`. The original is in
section 4 at file byte 340, the early return in section 5 at 374.

In `call.obj` the direct test is already `xor eax,eax` then `ret`.
The other caller has three `IMAGE_REL_AMD64_REL32` relocations at
offsets 3, 10 and 15 for `find_byte`, `find_in_lanes` and `equal`.
The two bytes `13 14` in `.llvm_addrsig` name symbol-table indices 19
and 20. The object records that the addresses of the two searches
matter. These observations can be repeated with GNU objdump.

```sh
objdump -t -r -d target/c-identity/call.obj
objdump -s -j .llvm_addrsig target/c-identity/call.obj
objdump -d target/c-identity/icf/search.dll
```

In the folded image the first `lea` starts at `0x1040`. The address
calculation is `0x1047 - 0x47 = 0x1000`. The second is
`0x104e - 0x4e = 0x1000`. With folding disabled these become
`0x1077 - 0x47 = 0x1030` and `0x107e - 0x7e = 0x1000`.
A tail jump reaches the helper 32 bytes after the start of `separate`.
The helper clears EAX, compares RCX and RDX, sets AL if they are
equal and returns directly to the original caller.

Microsoft [documents the danger of relying on unique addresses with
`/OPT:ICF`](https://learn.microsoft.com/en-us/cpp/build/reference/opt-optimizations).
LLVM's [COFF driver](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.0/lld/COFF/Driver.cpp#L1859-L1910)
distinguishes all, safe and disabled folding. In [the eligibility
test](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.0/lld/COFF/ICF.cpp#L71-L94)
ordinary ICF can fold live executable COMDATs before the uniqueness check.
The result is evidence about those settings on this input. It does not
establish a compiler defect, a general guarantee for SAFEICF or how
Microsoft's own compiler and linker would handle the same files.

## Where the proof starts and ends

[Build and rerun](../../examples/c/README.md#compare-function-addresses-in-a-windows-dll)
on Linux using LLVM 22.1.8, C17, `/O2 /Brepro /clang:-ffreestanding` and
LLD with `/dll /noentry /nodefaultlib /opt:ref /timestamp:0`. We had
no Windows SDK, `cl.exe`, `link.exe` or native Windows test runner.
The generated `identity.hthr` is self-contained apart from its Heather
imports. The checker sees the following evidence.

1. The two expanded searches, their typedefs, and the entire `pair.obj`.
   The [COFF reader](../../examples/c/object/packaged.hthr) checks the
   external key, section definition, NODUPLICATES selection policy, no
   relocations for each contribution and the instruction bytes. This
   policy applies to duplicate definitions of a given key. The distinct
   keys here do not stop folding of identical code.
2. Both distinct 2,048-byte DLLs. The [image](../../examples/c/identity/image.hthr)
   and [export](../../examples/c/identity/exports.hthr) readers follow the
   [PE tables](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
   from all four names through the ordinal array to the address table.
   They check a restricted two-section x64 PE32+ layout, with no imports,
   relocations, entry point or forwarded exports.
3. For each function at each exported search address,
   [`Exported::agrees`](../../examples/c/identity/search.hthr) uses the
   same decoded body checked in the object. It proves the first match or
   original bound, return, preserved registers and unchanged memory for
   every valid entry. The [prefix](../../examples/c/object/prefix.hthr)
   needs to be readable only up to and including the first match, or
   through the bound if there is none.
4. For each comparison the [execution proof](../../examples/c/identity/calls.hthr)
   checks the instructions at the exported address, including both
   RIP-relative targets, the jump and the helper. It proves the returned
   value in the x86 thread model. [`Trial::inlined` and
   `Trial::compared`](../../examples/c/identity/linked.hthr) work for any
   load bias under the executable-byte, call and return premises. The
   common load bias cancels in the comparison.

The arena replay accepted 25,203 entries with zero axioms, unfinished
entries or dependents on this checkout. Seven changes failed at the
intended proof. We changed one C argument, selected the other section
with identical bytes, changed its COMDAT policy, redirected an ordinal,
redirected a decoded address calculation, changed SETE to SETNE and
claimed a false comparison for the folded DLL. The changed C argument
also passed with its new answer.

The two DLLs are checked directly. No claim about the correctness of
LLD, the OS loader, `GetProcAddress` or the Wine run is needed to get
the answers in the x86 model. The proof assumes the checked code at the
given addresses. It does not execute the Windows loader or derive its
choices from the environment.

A replacement rule should include a **mapping of function identities**
when pointers can escape. Check each comparison the caller can observe,
including through a callback table. For a caller that can only call the
two searches, a shared body here is fine. For a caller that can compare
the pointers, require distinct addresses or prove an implementation of
identity independent of address. A single per-function green tick would
lose this distinction.
