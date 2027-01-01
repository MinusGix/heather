---
title: The small kernel finishes the C graphs but runs out on individual proofs
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-29
updated: 2027-01-01
---

The model and the imported bodies in [the C example](../examples/c/README.md)
replay completely in the reference kernel. Adding the statements that relate
them to existing functions changes that sharply.

```sh
cat >target/c_claims.hthr <<'H'
import examples::c::binary;
import examples::c::bound;
import examples::c::calls;
import examples::c::dot;
import examples::c::loaded;
import examples::c::machine;
import examples::c::reductions;
import examples::c::replacement;
import examples::c::search;
import examples::c::size;
import examples::c::statements;
import examples::c::wrapper;
import examples::c::zlib_graph;
import examples::c::zlib_llp64;
H
scripts/capped target/release/heather check --root . --cache target/k1-cache --wire-out target/c_claims.k1 target/c_claims.hthr
scripts/capped target/release/heather replay --arena --json target/c_claims.k1
CPU_SECONDS=1200 scripts/capped target/release/heather replay --json target/c_claims.k1
```

At `c4935e3b7` the arena checked 5,838 entries with zero axioms. At the default
100 million steps per declaration the small kernel left 32 unfinished and
21 dependent. The latter were checked but rely on something unfinished.
Relinking the same files, checking the encoding was byte-for-byte identical
and using the corresponding `linked.symbols` gave these counts.

| Origin | Unfinished | Dependent |
| --- | ---: | ---: |
| `std::data::lanes` | 8 | 7 |
| `bench::programs` | 4 | 3 |
| `examples::c` | 20 | 11 |

To see the difference, import just `examples::c::loaded`,
`examples::c::zlib_graph` and `examples::c::zlib_llp64`. All 4,269 entries
checked in both kernels.
For a shorter example that runs out, import just `examples::c::bound`.
The statement `Bound::small` is arithmetic on naturals and powers, without
executing any C code. Also look at `Bound::amount`, `Bound::exact` and
`Bound::saturates`. In the search, even `Search::branch`, a proof of one
instruction, runs out. The new wrapper and substitution proofs added
`clip`, `capped`, `at_u32_max`, `saturating_add` and `ahead` to the
unfinished list. Compare `mix_step`, which uses compositional rules
for expressions and finishes, with `Dot::accumulate`. No change of the C
semantics or of the testing allowance should be needed.

Repeat with the independent reader at `4a8657fc3`. Replace all imports
above with these four.

```heather
import examples::c::source::bench;
import examples::c::source::zlib;
import examples::c::source::rejections;
import examples::c::zlib_llp64;
```

The arena checked all 5,576 entries with zero axioms. The small kernel
left 18 unfinished and two dependent. One unfinished proof is
`BitVec::is_digit_iff`. The other 17 are `adjacent`, the seven comparisons
of parsed definitions with the imported graphs and the nine rejection
tests. Both dependent entries come from decimal parsing in the library.
These are proofs by conversion on closed inputs. They give a separate
test of sharing from the symbolic arithmetic in the loop proofs.

With the parser in `493ba2686`, include the two readings of the wrapper
and the five new rejection tests. Use the same commands with these imports.

```heather
import examples::c::source::bench;
import examples::c::source::zlib;
import examples::c::source::caller;
import examples::c::source::rejections;
import examples::c::zobject::limit;
```

The arena checked 5,610 entries, zero axioms. Small-kernel replay with
the same budget left 25 unfinished and the same two dependent. The seven
additional timeouts are `LP64::compressBound`, `LLP64::compressBound`,
`missing`, `arity`, `array_width`, `directive` and `attribute`. In contrast
the general proof relating statement and graph executions, imported
alone as `examples::c::flow::agreement`, replayed all 4,294 entries
in both kernels.

## Reproduction with the typed reader and copies

At `00d2ce334` add `import examples::c::execution;` after the dot product
in the first example. At that revision the reductions include a proof
for the population count example.
The arena checked 5,875 entries, zero axioms. The reference kernel left
33 unfinished (eight in `std`, four in `bench` and 21 in `examples`)
and 21 dependent. The three graph imports alone finished all 4,295 entries.
The general correspondence in `flow::agreement` finished all 4,319.

With only `examples::c::store::controls` and `examples::c::store::replace`
imported, arena replay checked 6,561 entries with zero axioms. Small-kernel
replay left 46 unfinished, of which 33 live in the new examples, nine
in `std` and four in `bench`. It marked 31 dependent. A separate test
with the five imports in the previous example checked 5,648 entries in
the arena and left 28 unfinished and two dependent in the small kernel.
Increasing the allowance fivefold on earlier versions of the reader
and copy examples left the same number of unfinished declarations as at
the default. All counts refer to a single file including dependencies.

## Pointer, field and enum controls

At `6d98a8a42` use one row at a time in place of the imports above.
The arena checks each row with zero axioms. The last two columns are
the reference kernel with the same budget as before.

| Imports under `examples::c` | Entries | Unfinished | Dependent |
| --- | ---: | ---: | ---: |
| `pointer::controls` | 5,949 | 11 | 2 |
| `field::controls` and `object::names` | 6,016 | 12 | 2 |
| `convert::controls` | 6,134 | 14 | 2 |
| `enums::controls` | 6,309 | 13 | 2 |

Each includes `Store::order` on four initialized bytes, the tokenizer's
`adjacent` and `BitVec::is_digit_iff` among the unfinished declarations.
The two dependent entries are `is` and `is_digits` in the library. The
enum row adds `EnumTest::timer` and all nine closed declaration tests,
including a three-name enum, a cast and rejection of a duplicate.
The symbolic comparison theorem `EnumTest::difference` finishes.
Compare it with `timer` to isolate the cost of conversion on literals.

## Full bodies and type-indexed locals

At `bb651195e` the same measurement with five small inputs gave
the following results. Each arena replay finished with no axioms.
Select the imports under `examples::c` in a fresh module as above.

| Inputs | Entries | Unfinished | Dependent |
| --- | ---: | ---: | ---: |
| `source::relink` and `source::rejections` | 5,707 | 32 | 10 |
| `store::controls` and `store::replace` | 6,552 | 41 | 28 |
| `count::source` | 6,284 | 24 | 14 |
| `sqlite::inputs` | 5,912 | 12 | 8 |
| `observed.k1` from [the allocator example](../examples/c/README.md#follow-allocator-callbacks), either target | 5,980 | 5 | 2 |

The SQLite input left the same 12 unfinished and eight dependent at
two billion steps per declaration. The latter run took about 1,037
seconds. The allocator example has `Store::order`, `BitVec::is_digit_iff`,
`adjacent` and two checks of complete expanded C definitions among
the unfinished entries. The same wire files at `cd1ee0a88` also serve
as inputs for the source part of a callback experiment. For larger
machine proofs see [the arena results](../docs/surveys/c-source-survey.md#replay-measurements).

## First match and the first invalid read

A proof on the very same imported `find_byte` graph now finishes
in both kernels. Use the [small reproduction](../examples/c/README.md#check-the-machine-code-for-each-version)
with `import examples::c::first::wrong;` after `750278b28` and the
addition of `First::Wrong::follows`. Both replays check 4,459 entries
with no axioms or dependencies on unfinished entries.

[The instruction proofs](../examples/c/first/tests.hthr) use separate
rules for the operands. [The induction](../examples/c/first/rule.hthr)
counts down to the bound and retains the fact that all earlier
positions missed. [The classification](../examples/c/first/domain.hthr)
supplies the first successful index or the first out-of-bounds read.
[The transfer](../examples/c/first/statements.hthr) gives both
executions of the original and the edited statement trees. The
[changed return](../examples/c/first/wrong.hthr) has a separate
transition proof.

This separates the cost of proving a property of the imported loop
from that of computing with the parser or comparing the loop to the
vector library. The earlier benchmark still tests those dependencies.
No checker, proof budget or imported instruction changed for this result.

## Which declarations run out?

[Replaying ten inputs](../docs/surveys/c-source-survey.md#replay-measurements)
with the library of `8282ae485` gave 89 limit hits and 53 dependent
occurrences in seven of the inputs. The three smaller projects finished.
[The list](../docs/surveys/c-reference.csv) includes every affected
slot, including the declarations that finished but relied on a missing
check. No unfinished, dependent or axiomatic entries in the arena runs.

Recover the labels with `heather_k1_modules::build_files` and
`Build::link` in the same order as [the CLI](../crates/k1-cli/src/check.rs).
Use `heather_k1::nesting::deep` as in the CLI. Check that
`wire::encode(&linked.decls)` is identical to the wire under test before
reading `linked.symbols[slot]`. The small kernel reports the first slot
of each declaration. Numbering starts at zero.

- `C::Source::adjacent` in [the tokenizer](../examples/c/source/token.hthr)
  reached the limit in all seven. It is an eleven-token example.
  Its slot was 4,310 or 4,621 depending on the import order.
- In `search` the generated header and parse of `locate` each reached
  the limit. So did eleven library and example declarations, including
  `C::Search::branch`. A problem in test execution alone cannot account
  for all these limits.
- In the two size cases, nine failures are shared with the earlier
  substitution and reader test. Four are specific to the generated
  header and parse of the two functions. All thirteen names agree
  between the two targets. The two writer cases also have identical
  lists of seven. These counts are per proof file.

## Which limits follow the theorem?

Using [named extraction](../examples/c/README.md#replay-one-named-theorem)
on the examples at `7f29a7281`, the reference kernel checked all
689 slots for `C::First::exact` and 784 for the pair `Within::fails`
and `Exact::allows`. In the latter project the full 5,900 entries
include two unfinished lexer tests, `adjacent` and `pairs`. Neither
is needed by the rule. Extraction retains types, proofs and opaque
dependencies and adds no assumptions.

Repeat with the [libuv edit](../docs/surveys/c-identical-objects.md)
and [compiled callers](../docs/surveys/c-caller-range.md). Each row
selects names below `C::Object::Scalar`. Each arena replay completed
with zero axioms. These numbers count slots starting at zero.

| Wire | Roots | Entries | Reference at 100 million steps per declaration |
| --- | --- | ---: | --- |
| libuv counterexample | `Edit::refutes` | 762 | 1 unfinished, 1 dependent |
| libuv exact condition | `Edit::exhaustive` and `Edit::keeps` | 1,342 | 7 unfinished, 1 dependent |
| index counterexample | `Edit::refutes` | 800 | 2 unfinished, 1 dependent |
| compiled caller comparison | `Forward::compare` | 12,919 | Hit the 8 GiB address space limit |
| one Windows comparison | `Forward::Pair63::answers` | 16,439 | Arena only |

For the first row, the failure remained at `--fuel 5000000000`.
Slot 760 is `Edit::different` and 761 is `Edit::refutes`. The two
standalone `parsed` lemmas are absent from this slice. Testing the
witness itself invokes the source reader by conversion. In the second
row all three `parsed` proofs reached the limit, as did `tested`,
`admitted`, `included` and `exhaustive`. In the third row `different`
and `inside` ran out. The failing computations are still required by
the selected results. Reducing import size alone cannot finish them.

## Reading the bounded copy

The [string comparison](../docs/surveys/c-libuv-strscpy.md) gives
another separation. The 1,156-entry closure with the two-way copy
rule and exact writable extent finished in both kernels. For the
[public caller](../docs/surveys/c-libuv-errname.md) so did the 1,316
entries for the generic proofs including the cross-target comparisons.

Select the original and edited `parsed` proofs for each of the four
`C::Source::Strings::Build` namespaces and the four `replacement`
proofs from the generated project. In the source-only slice there
were 1,099 entries. All eight parses reached the default fuel limit,
leaving four dependents. The arena kernel checked every entry.

The Linux Clang expansion gives a smaller reproducer. Within
`C::Source::Strings` check each of the following by `Refl()`.

```heather
theorem numeral: bound(input.model, b"9223372036854775807L") = Some(max_result) { Refl() }

theorem num: integer(b"9223372036854775807") = Some(Raw::number(64, true, Nat::ones(63))) { Refl() }
```

Both ran out at `--fuel 1200000000`. The header, tokenization and
grammar on the token list separately ran out too. In the same
523-entry replay the sign bit and the library declaration completed.
The arena replay took 49 ms. The last example above needs no libuv
checkout, expansion or C function body.

## A scalar load in a worker

On `e3193f4ad` this declaration alone exhausts 30 million steps in
the reference kernel. The arena finishes it.

```heather
import x86::Base::Size;

theorem width: Size::b64.bytes() = 8 { Refl() }
```

`Size::bytes` divides the width in bits by eight. The symbolic
executor used this number both in the value read and in the
permission it requested. A load at `rdi - 16` from libuv's
`uv__queue_work` reproduced the cost even with the final value
discarded. Keeping the byte count symbolic in the permission
made the same path finish.

[`Eager::byteCount`](../lib/x86/Thread/Eager.hthr) now computes the
four scalar byte counts by cases. A single proof by quotient
uniqueness relates them to the original division. The scalar load,
store, push and pop proofs use that equality to agree with `Act`.
Those proofs and their dependencies replayed in both kernels
(435 entries). The seven checks from the displacement to the load's
permission and the one-instruction path all finished within the
same per-declaration budget. The unmodified `width` test remains
a reproducer for the underlying cost of division.

## Vector memory operands

The packed callback store in GCC's `uv_queue_work` also uses a
width in bits. On `963b8b852` all three declarations below exceeded
64 million steps each in the reference kernel.

```heather
import x86::Thread::Spans;
import x86::Syntax::Operand;
import x86::Base::Size;
import std::num;

theorem span: Span::low(Size::b64).bits() / 8 = 8 { Refl() }
theorem store: Length::v128.bits() / 8 = 16 { Refl() }
theorem large: Length::v512.bits() / 8 = 64 { Refl() }
```

`Eager::vectorBytes` uses the decoded length. `Eager::spanBytes`
delegates to that or the scalar operation. The proofs that these
agree with division, and that `loadSpan` and `storeVec` agree with
`Act`, replayed together in both kernels (384 entries, 21 ms
reference). This addresses the width computation only. The whole
GCC publication path still exhausted 180 million steps at this point.

## Separate reading a loop from running it

The [loop examples](../examples/c/control/README.md#check-a-loop)
make a small compiler-free reproducer. Build the release CLI and
`cargo build --release -p heather-k1-modules --example proof_slice`.

```sh
src=examples/c/control/forever.hthr
h=target/release/heather
"$h" check --root . --cache target/k1-cache --wire-out target/loops.k1 "$src"
test_ns=C::Source::Control::Test
set -- IsTrace::recur IsTrace::resume Program::refines_rec c_iterate
for t in continued stopped two_passes escapes failed unfinished all_waits diverges
do
    set -- "$@" "$test_ns::$t"
done
target/release/examples/proof_slice "$src" target/loops.k1 target/paths "$@"
for t in header nested_source double_source wait_source spin_source
do
    set -- "$@" "$test_ns::$t"
done
target/release/examples/proof_slice "$src" target/loops.k1 target/read-and-run "$@"
for i in paths read-and-run
do
    "$h" replay --arena --json --fuel 350000000 target/"$i"/proof.k1
    "$h" replay --json --fuel 350000000 target/"$i"/proof.k1
done
```

The 185 execution entries replayed in both kernels within 0.5 s
each. With all five reader equations added, arena replay finished
all 471 entries in 62 ms. The reference kernel ran for 86 s and hit
the limit on those five, including `{for(;;)continue;}`. Keep the
byte input fixed when comparing parser and execution costs.

Splitting the last case at its nine literal tokens gives four tests.
At 55 million per declaration, `tokens.whole` on the bytes and
`Stmt::compound(Stmt::read(cmd, test, 2)).whole` on the token list
both reached the limit independently. Computing the depth from the
list and checking `spin.scoped(false)` finished. This uses the two
expression parsers in `Test::block` unchanged.
On its own `spin_source` still reached the reference limit at 2.6
billion (327 entries, 160 s). Arena replay took 22 ms.

## A direct call followed by a tail jump

At `b9e5b9421` the [composition rule](../examples/c/tactic/paired.hthr)
can be reproduced without libuv. Use the build above and a fresh
destination.

```sh
src=examples/c/tactic/paired.hthr
h=target/release/heather
"$h" check --root . --cache target/k1-cache --wire-out target/pair.k1 "$src"
target/release/examples/proof_slice "$src" target/pair.k1 target/paired \
    C::Object::Work::PairRun::back C::Object::Work::Paired::run
"$h" replay --arena --json --fuel 3000000000 target/paired/proof.k1
"$h" replay --json --partial --fuel 5500000 target/paired/proof.k1
```

The arena checked all 13,337 entries in 3.36 s. At 5.5 million
per declaration the reference kernel left 76 unfinished and 389
dependent entries. Of the 76, 75 were in x86 modules, including
12 in `Insn::FloatRecipes` and seven in `Insn::Vectors`. The
other was `C::Object::Reloc::Site::step`. Use the zero-based slots
in `target/paired/slots.tsv` to distinguish these from the
downstream rules. A non-partial run at 270 million hit the
8 GiB address-space limit. Increasing fuel alone is expensive.

The same application has a small comparison case. Stop at each
transfer instruction, check the intervening `Program::Leads` proofs
and use the imported transfer rules separately. Both kernels
replayed the two concrete paths for each of the original and
edited workers in the Linux Clang and Windows GCC pilots. This
measures the per-function work and leaves the cost of proving the
general rule visible above.

## Effective addresses

A smaller cost can be isolated in the Windows Clang worker linked
into the GCC host. The two shutdown paths left four local goals
unfinished at 200 million fuel each, and again at 800 million.
In a reduced example with the original path, replacing just the
large service PCs still left both goals unfinished. Replacing
the two displacements in the proposed instructions and argument
specifications (363797 and 363745) with small ones (99 and 49)
made the goals inexpensive. Those diagnostic edits cannot serve
as evidence about the linked program.

The [argument rule](../examples/c/tactic/address_arg.hthr) leaves
the instructions unchanged. Prove equality to the expression using
`Act::moved` first, then use `Follows::moved_sum`. This avoids
normalizing the displacement test at each use. The reduced case
replayed in 2.06 s in the reference kernel with 3,801 entries and
no unfinished or dependent goals. Both actual linked paths also
replayed. This improvement is local to checking call arguments.
The general execution proof above remains expensive.

## Reusing a suffix

The [worker schedule](../examples/c/threadpool/schedule.hthr) ends
each successful selection with the same dispatch and loop test.
Replaying the long proof separately for each case cost about 64 s
in the reference kernel. Factoring it at `dispatch` and applying
the same continuation lowered that to 3.55 s in a 324-entry slice
(58 ms arena). Both variants use the same evaluator and support
arbitrary finite schedules.

## Store through a loaded pointer

One linked `uv_queue_work` (Linux GCC host, Clang pool,
`order_210`) stores the request node through the old tail of a
list. The operand is `(%rax)` and the register holds an eight-byte
load from memory which already contains another store.

Two diagnostic slices asked for the path through the insertion,
four shorter prefixes and its access rights alone. Both had 3,771
entries. Describing the destination as the pointer itself left five
of the six local proofs unfinished. The shortest prefix, ending
before the indirect store, finished. Preserving `Act::moved(last,
bv(0, 64))` for the store and its permission made all six replay in
the same reference budget (2.13 s). No addresses or bytes changed.

The [machine proof](../examples/c/post/decision.hthr) now keeps
this operation. [Locations::link](../examples/c/post/locations.hthr)
first rewrites the load to the corresponding abstract address and
then proves that moving by zero leaves it unchanged. The abstract
list and the rights granted by the caller stay the same.

## The machine rule for a complete call

The [queue initializer](../examples/c/record/README.md#replay-every-call-with-one-program-rule)
checks both orders of the C stores against each object. Replaying the
four Linux objects all the way through the machine rule reached the
600 CPU-second limit. A diagnostic run with 250 million steps per
declaration and more time reached the 8 GiB address-space limit.
At 40 million the 14,946-entry slice had 60 unfinished declarations.
Five were local. The other 55 were part of the general x86 theorem.

Separate the two costs by quantifying over [`Program::Rule(lines)`](../examples/c/object/follow.hthr)
for these instructions and supplying `Program::follow` in the final proof.
At the original 250 million steps, both kernels checked the per-object
proofs including all 20 caller postconditions for ten objects, Linux
and Windows (12,772 entries, 25.5 s in one reference run). The arena
checked the complete theorem including `Program::follow`.
To measure the reusable component on its own, use a fresh output name
and the same build as above.

```sh
src=examples/c/object/follow.hthr
export CPU_SECONDS=1200
scripts/capped "$h" check --root . --cache target/k1-cache --wire-out target/rule.k1 "$src"
scripts/capped target/release/examples/proof_slice "$src" target/rule.k1 target/rule Program::rule
scripts/capped "$h" replay --arena --json --fuel 3000000000 target/rule/proof.k1
scripts/capped "$h" replay --json --fuel 40000000 target/rule/proof.k1
```

The initial `Program::rule` slice had 12,580 entries. The arena replay
finished. At 40 million steps the reference kernel left 55 unfinished
and 220 dependent. Five of those 55 were in `Thread::Low` and four in
`Thread::Memory`. The general execution rule also needs conversion
and string proofs even though the example contains neither operation.

At `127f2af6a` this component replays completely. These are single
measurements with the release binaries and no change to either kernel.

| Reference replay | Fuel per declaration | Entries | Unfinished | Dependent | Time |
|---|---:|---:|---:|---:|---:|
| `Program::rule` by itself | 40 million | 12,378 | 0 | 0 | 17.28 s |
| Both orders of the initializer through return for ten objects | 250 million | 15,027 | 0 | 0 | 34.88 s |

The first row uses the command above. The second uses
[`queue_init.py`](../examples/c/record/README.md#replay-every-call-with-one-program-rule).
Both include `Program::follow`. The arena checked the same slices.
Both have zero axioms. The queue run also checked 100 rejected changes.
These times exclude parsing, elaboration, exporting the proof and the
negative tests.

Three patterns removed expensive conversions in the x86 proofs.

* Keep arithmetic symbolic. [Scalar and vector widths](../lib/x86/Thread/Widths.hthr)
  and [widening moves](../lib/x86/Thread/Insn/VecRecipes.hthr) use
  multiplication and cancellation to establish lane counts. They avoid
  reducing division in the middle of an instruction.
* Split a read from its consumer. [Scalar floating-point operations](../lib/x86/Thread/Insn/FloatRecipes.hthr)
  use one continuation for three reads. The proof can compare those
  reads while the operation on the low lane is still a variable.
* Use equality at the current state. [`Reaches::same_prefix`](../lib/x86/Thread/Insn/StringCycle.hthr)
  carries a continuation past a breakpoint check without reducing the
  rest of an instruction or assuming function extensionality.

This resolves the complete-call case at the budgets above. The smaller
budgets and other clients in this issue need separate measurements.

## Done when

Compare the conversion costs on the first unfinished goals. Determine how
much is arithmetic, unfolding a graph or repeated work in open conversions.
See [[small-kernel-doubles-its-work-with-each-bit]],
[[small-kernel-opens-structures-first]] and [[small-kernel-repeats-shared-terms]].
Use the same files and budget for measuring progress. The goal is complete
replay, with no extra axioms and no unfinished dependencies.
