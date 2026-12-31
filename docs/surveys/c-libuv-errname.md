# Does a changed copy loop change libuv's error names?

The [copy edit](c-libuv-strscpy.md) changes thousands of answers for
overlapping buffers. Can we still use it in a real caller? In
[libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L210)
`uv_err_name_r` has 85 cases after macro expansion. Each one passes a
string literal to `uv__strscpy`, discards the signed result and returns
the caller's buffer. The literal is read-only. A successful write cannot
change a later read of that literal. This fact discharges the replacement
condition in **both directions**, even for callers using the returned
pointer and examining every byte of memory.

For example, `UV_E2BIG` with capacity four yields `E2B` and a zero.
The result is the supplied pointer. The next byte is unchanged. With
capacity zero even a null buffer works in this branch. With `SIZE_MAX`
only six bytes have to be writable. The test client exercises both ends
of this range. The proof covers every 64-bit capacity.

## What changes across targets?

| Input | Linux x86-64 | MinGW x86-64 |
| --- | --- | --- |
| −7 | `E2BIG` | formatter |
| −4093 | formatter | `E2BIG` |
| −3000 | `EAI_ADDRFAMILY` | `EAI_ADDRFAMILY` |

A portable caller can map by name. Sending a raw integer across the
boundary has a different meaning. The two builds recognize the same
85 literal spellings, with 18 numbers in common, all with equal
spellings. Each build has 67 further numbers that take the other
build's default branch. GCC and Clang agree within each target.

[Comparison](../../examples/c/errname/compare.hthr) proves two distinct
properties. For any word, if the builds agree on whether it selects
a case, their selections coincide. For each recognized input there
is an input on the other target selecting exactly that text. The
certificate uses lookup in both directions, including a check that
each recovered number really selects the requested literal. The list
of numbers in `receipt.json` is a convenient external summary.

## From the build to the source theorem

Start with [the two provider builds](../../examples/c/README.md#check-an-overlapping-string-copy)
and [run the caller](../../examples/c/README.md#check-the-public-error-name-caller).
The driver reruns the recorded preprocessing command for each
`uv-common.c`, checks the original archive member, compares the
recompiled text section and compiles type probes for the caller,
copy and formatter. The [slicer](../../examples/c/errname_input.py)
selects the target typedefs, prototype, error enumeration and function.
It checks that the slices reassemble, including the expanded case list.
The [reader](../../examples/c/errname/read.hthr) checks the types,
constants, names, arguments, literals, control flow, default and returned
expression. It consumes the entire proposed pieces. The input language
is specific to this family of expansions. Changing to a concatenated
literal or to fallthrough needs more C semantics.

In `names.hthr`, `Build<i>::parsed` identifies each caller.
`Caller<i>Copy<j>` covers one pairing of that caller with a provider for
its ABI. Follow the declarations under `C::Source::ErrName`.

- [`equivalent`](../../examples/c/errname/effects.hthr) transports
  all successful outcomes in either direction with the same pointer
  and pointwise equal memory. The copy proofs start from both expanded
  C definitions. The case proof uses static storage and allows pooling.
- [`answers`](../../examples/c/errname/answer.hthr) characterizes success
  in each named case, given that literal in memory. For positive `n`,
  exactly `min(n, length + 1)` bytes must be writable. The result
  contains the prefix, a terminating zero and a frame for all other
  cells. Zero capacity preserves the entire store.
- `default_request` exposes the arguments and effects of the same
  `snprintf` relation on both sides. The theorem quantifies over the
  relation including its memory effects. It does not assert that
  formatting succeeds or prove a particular C library.

## At the near call

The [linked client](../../examples/c/errname_clients.py) explicitly
links the caller and provider objects before the caller's archive.
For each of eight original images `routes.hthr` checks the measured
near calls, destinations and complete copy bytes against the provider
proofs. GCC uses 85 call sites per image, Clang shares one. This gives
344 checked sites. [`Route::on_machine`](../../examples/c/errname/route.hthr)
starts with the selected literal and ABI arguments at the call. Under
its layout, rights, processor and execution premises the machine pushes
a return address, executes the original copy and resumes the caller.
The resulting store represents a source answer that the edit can match.
This theorem alone assumes the choice of case and stops at resumption.
It does not justify how the caller got there or prove the edited binary.

## Checks and limits

The [test client](../../examples/c/errname/client.c) compares the
returned pointer and sends all 40 bytes including guards for checking.
Each executable receives every key from −4100 through 4 and both
signed extremes at capacities 0 through 32. Named cases also run
with a null buffer at zero and with `SIZE_MAX`. Each link accounts
for 2,975 named calls and 132,726 defaults. Across the two targets,
two caller compilers, two provider compilers and two versions all
2,171,216 calls matched. This includes decimal formatting in the
initial C locale. Windows here means MinGW and Wine.

The arena kernel replayed 6,877 entries for the source file and
32,497 including the linked routes, with zero axioms. Both kernels
replayed a 1,316-entry closure of the general selection, replacement
and answer theorems. On each target the checker rejected ten changes
covering the enumeration, prototype, parameter, case, literal, callee,
count, `break`, format and return expression.

The mapping from a compiler invocation to a translation unit, slice
boundaries, archive and executable identity, addresses in a loaded image,
test oracle and measurements remain external. Use the JSON hashes to
audit those steps. The source theorem only needs the given pieces,
ordinary live objects and their static literal storage. The proofs do
not generalize these measurements to other releases or compiler flags.
