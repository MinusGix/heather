# `heather compile-owned`: `owned fn` to native code

`heather compile-owned <file.hthr> <function>` takes an `owned fn`
(`lib/lang/ownership/owned.hthr`, docs/language/ownership-design.md) and
runs the bytes level's pipeline on it, the same one the library's `refl`
tests run (`lib/_tests/lang/ownership/owned_customers_tests.hthr`,
`surface_tests.hthr`). It writes a runnable static Linux ELF, a linkable
System V `.s` file, or both, and checks a certificate first.
Code: `crates/cli/src/owned.rs` (the driver: probe, reads, refusals,
certificate) and `crates/cli/src/owned_image.rs` (the bytes around the
program: ELF, harnesses, `.s` shim, argument encoding). Tests:
`crates/cli/tests/native_owned.rs` over `examples/owned-native/kernels.hthr`
and the Linux I/O filters of `examples/owned-native/filters.hthr` (§6).

```
heather compile-owned kernels.hthr ident_end --elf ident_end --arg 'str:foo bar' --arg 7 --arg 0
./ident_end; echo $?                     # 3

heather compile-owned kernels.hthr untab --report --run --arg 'str:a	b' --arg 3
# ran: buf = [97, 32, 98]

heather compile-owned kernels.hthr add_into64 --asm add_into64.s
cc main.c add_into64.s                   # void add_into64(uint64_t *dst, uint64_t dst_len, const uint64_t *src, uint64_t src_len, uint64_t n);
```

## 1. The pipeline

The function's published declarations are `<name>::schema` and
`<name>::program`. A function without loops or `owned fn` callees
publishes `<name>::ir`, and the program is then `[<name>::ir]`. The
program is the function's whole ordered closure: itself, its loops, and
every `owned fn` it calls with that function's own loops and callees
after it, each once (`scale_add` in examples/owned-native/kernels.hthr is
three functions and their loops), so a program of several functions
compiles as one. A function returning a tuple answers its components as
its results (a window view's length word before it). Each stage is the
library's:

| Stage | Library | A refusal says |
|---|---|---|
| placement | `owned::place_program` | the first construct outside the fragment `place` covers, by `place_why` (§3) |
| optimizer | `owned_plans::placed_replayed` (owned_plans.hthr) | nothing: the search's plan is always accepted (`search_accepted`); `--no-optimize` writes the plan that keeps every node |
| register plan | `Program::plan` (bytes_level_plan.hthr) | the routine the planner gave up on, or a routine taking more than eight words; then the planner's report (below) |
| lowering | `Program::lower` | whether the table of stack room by routine settled; then the lowering's report (below) |
| start | `Program::lower_started` (bytes_level_start.hthr) | the stack the entry needs against `--stack` |

[Word passes](optimizer-design.md#choosing-a-mask-or-its-complement) can
replace several pure word operations together after loop passes run.
The optimizer sees `rule theorem` declarations and registered `Learner`
values in the client's imports. Learners run during search. The certificate
replays the selected edits against the same ordered rule table. See the
[client example](../../examples/owned-native/README.md#client-optimizer-rules)
for a direct match, a learner and a rejected guess. For
[range-dependent edits](optimizer-design.md#122-asking-for-a-local-fact),
`Edit::Using` records the steps needed before a rewrite and `Edit::PruneBy`
records the proof of a branch's condition. Each step names a rule by its
table index and gives its arguments. Replay also checks [loop invariants
and caller facts](optimizer-design.md#123-loop-invariants-and-call-arguments)
directly from the original IR. The call specialization API is available
to Heather passes. The CLI still compiles callees for general arguments.

The probe module (`heather_owned_probe`, written by `Defs::probe`) states
each stage's verdict, the layout, the entry's words and the bytes as
`List<Nat>`. They are read on the untrusted evaluator
(`function_ir_source::Reads`), as `heather eval` reads them.

Where the planner or the lowering refuses, a second module reads the
library's own report, `Program::lower_planned_refusal`
(`lib/native/bytes_level/bytes_level_refusal.hthr`), as UTF-8 bytes, as
`compile-x86` reads `function_ir_refusal`'s. It names the routine, the way
down to the node, call, branch or loop edge that refused, the node and its
ids, and what each register held there. For the planner it also writes
the refused routine's body with its values by id, to read the report
against (here an earlier planner's report for `wide24`, which now
compiles):

```
error: `owned fn wide24` cannot be compiled to native code: the register plan (`Program::plan`, …) found no registers for the function itself (routine 0); …
  the planner's report (bytes_level_refusal.hthr): routine 0, with 6 callee-saved registers, folding, spilling: in the second arm of the branch on 4: node `62 = shl64 61, 3`: no register takes 62 (every register it may take holds a value read later), where rax holds 36; …
  routine 0's body, its values by id: 3 = const64 24; 4 = below64 1, 3; if 4 { … } else { 5 = const64 0; 6 = shl64 5, 3; 7 = offset 0 by 6; 8 = load8 at 7 (view 64); …
```

The report is a diagnosis and nothing is proved of it. The planner is
untrusted search, so a plan it cannot find is usually a gap in the
planner, not in the program.

### Explaining optimization

Use `--explain-optimizer` with `native owned`, `compile-owned`, `build` or
`run` to see the changes by routine. It works without an output file.
The separate `--report` flag selects the executable's result harness.

```sh
heather native owned examples/owned-native/word_scheduling.hthr pressure_mask --explain-optimizer
heather native owned examples/owned-native/levenshtein.hthr distance --explain-optimizer=all
```

For example, the first command prints this excerpt.

```text
optimizer for `pressure_mask`
routine 0
  word  bytes_level_polarity::mask_polarity  at 4  applied  9 -> 7 nodes  skipped 1  estimated peak live words: late 6, early 5  chose early
```

The patch matched nine computations starting at instruction 4 of a
merged leaf. It kept one intervening instruction and put it before
the seven replacements. The two numbers estimate the peak number of
live word IDs within this window. The register allocator runs later.

Routine numbers, instruction offsets and replay positions start at zero.
`replay 5.6` means edit 6 of plan entry 5. Entries include branch
decisions, and the edits see the code after loop and word passes.
Repeated rule applications appear separately, with their instantiated
equations and any recorded inference steps.

`=all` adds loop misses, concrete word proposals that failed selection
or checking, and remaining rule patterns with available facts after
replay. A word recognizer that returns no proposal supplies no reason.
For example, try `own_optimizer.hthr` with `top_byte` and
`low_seven_of_top_byte` to see the same rule apply and miss.
With `--no-optimize` the report simply says optimization is disabled.

## 2. The certificate

Before anything is written, the kernel checks a certificate module. It
is written beside the first output as `<stem>_certificate.hthr`, and
`heather check -L lib/std -L lib -L <source dir>` rechecks it. It states:

- `<p>_placed`: `owned_plans::placed_replayed(owned::place_program(schema,
  program), <p>_merge(), <p>_plans()) = Some(<p>_q())`. The placed program,
  its runs of leaves merged (`Program::merged`, not for an allocating
  program), is replayed at the optimizer's plan (`bytes_level_replay`): the
  plan is the search's (`bytes_level_search`), read on the untrusted
  evaluator and written out as a literal, so the kernel checks the replay
  and never runs the search. Each routine in the optimized program
  `<p>_q()` has its own definition `<p>_r<k>`. The lowering proof uses
  these definitions directly. `--no-optimize` writes the plan that keeps
  every node and no merge;
- `<p>_lowered`, `<p>_lowers`: `<p>_q()` lowers at its plan `<p>_ps()`
  with the start code for the budget, and without it. The plan is the one
  the untrusted evaluator found, written out as a literal: the kernel does
  not run the planner again (a spilling plan's search is past a `refl`'s
  budget), and the lowering checks every place it is given;
- `<p>_bytes`: `assemble(no_fills(), program, start)` is the literal
  written;
- `<p>_runs`: `lower_started_runs` at those bytes. From the start code,
  on the stack the system gives, the process meets the program's meaning
  (`bytes_level::run`) or stops spent (`Site::StartRuns`);
- `<p>_tracks`: `lower_program_tracks` at the program's bytes. Every
  routine meets its meaning at its label (`LowerProgramSpends`), which is
  what a caller of the `.s` entry relies on.
- `<p>_end_to_end`: the composed `EndToEnd` (placement_seam.hthr) at the
  program's bytes, with no hypothesis but the machine's. It is
  `owned_spec::owned_end_to_end` (`placement_sound::spec_end_to_end`, i.e.
  `ownership_end_to_end`) at the specification `owned_spec` builds for the
  program, from two `refl`s: `<p>_checks_spec` (the program checks at that
  specification) and `<p>_placed_spec` (`place`
  answers `<p>_q()` at its schema, replayed). `owned_end_to_end_replayed`
  (owned_optimized.hthr) carries the composed theorem across the replay:
  the optimized program runs as the placed one (`RunsSame`, from
  `replay_with_sound`), so placement's soundness is the optimized run's. Entered with its room, on arguments
  meeting the precondition, the code returns an answer that lowers the
  reflected program's meaning, or it stops spent out of room.

For a direct `--asm` symbol the certificate also states three theorems.
`<p>_sysv_signature` derives the narrow argument positions and widths from
the reflected signature. `<p>_sysv_adapter` checks the literal prefix bytes
for this table, including an empty prefix. `<p>_sysv_entry` composes that
adapter with `<p>_tracks`. The caller supplies the resident prefix and program,
arguments that meet `Stack::Passed` after normalization, the loan, return
address and room. The loan extends through any stack arguments. For a
narrow seventh word, the signature proof includes the stacked position
and `<p>_sysv_entry` uses [SysvStackEntry](../../lib/native/bytes_level/bytes_level_sysv_frame.hthr)
to check the entire frame against the literal bytes. The caller supplies
the original stack word with arbitrary high bits. These theorems concern
the reflected entry.

For a slice returning three words, [SysvSretEntry](../../lib/native/bytes_level/bytes_level_sysv_sret.hthr)
takes the result address in RDI and the slice in RSI and RDX. The caller
lends a separate writable result span of at least 24 bytes. On normal
return, the three words occupy offsets 0, 8 and 16 and RAX holds the
original address. [The linked example](../../lib/_tests/native/bytes_level/bytes_level_sysv_sret_tests.hthr)
checks minimum, maximum and sum for one concrete input.

**Agreement with the Heather source.** To check a guarded word read,
import `owned_pin` alongside the ordinary `owned fn` imports and write

```heather
owned fn fetch(xs: List<u64>, i, d: u64) → u64 { xs.nth(i.toNat()).unwrap_or(d) }
generate pin_read("fetch");
```

The [generator](../../lib/lang/ownership/owned_pin_inputs.hthr) declares
`fetch::PinInput`, `fetch::pin_args`, `fetch::pin_result` and `fetch::pin`.
Given `fits: xs.len() < Nat::pow(2, 64)`, use
`fetch::pin(fetch_PinInput(xs, i, d, fits))`. Its conclusion reduces to

```heather
leaf_world(fetch::schema, owned::program_fns([fetch::ir]), 0, read_args(xs, i, d))
    = [owned_pin::read_word(fetch(xs, i, d))]
```

For any supported function `f`, the certificate takes `a: f::PinInput`.
The proof identifies the reflected entry's answer on `f::pin_args(a)`
with `f::pin_result(a)`. The generated result calls `f` and encodes its
ordinary results followed by written parameters in declaration order.
`<p>_source_entry` specializes the machine theorem to that equality.
Where the public adapter is supported, `<p>_source_sysv_entry` also
covers the symbol. The machine's lending, room and fuel conditions
still apply. For a handwritten pin, inspect both encoders to see exactly
which source values the theorem covers. The [read and write tests](../../lib/_tests/lang/ownership/owned_pin_tests.hthr)
state the postconditions directly using the source functions.

Use `generate pin_write("store_at");` for a guarded overwrite. For a
lifted loop, first generate its totality proof. With `spec_auto`,
`owned_pin`, the corresponding loop module and `owned_pin_auto` imported,
the [automatic generator](../../lib/lang/ownership/owned_pin_auto.hthr)
can infer a fold's seed and step, or an indexed update independent of
the key.

```heather
generate prove_spec_total("checksum", checksum::program);
generate pin_auto("checksum", checksum::program);
```

Explicit generators remain useful when inference cannot recover the
operation. The [fold generator](../../lib/lang/ownership/owned_pin_loop.hthr)
accepts `generate pin_foldl("checksum", "BitVec::add", 0);` in place of
the last line. For [indexed updates](../../lib/_tests/lang/ownership/owned_pin_mut_loop_tests.hthr)
import `owned_pin_mut_loop` and name the function of the key and old word.

```heather
fn count_key(_k, old: u64) → u64 { old + 1 }
generate prove_spec_total("histogram", histogram::program);
generate pin_updates("histogram", "count_key");
```

Other checked forms include [three accumulators](../../lib/_tests/lang/ownership/owned_pin_stats_tests.hthr)
for minimum, maximum and sum, [packed byte and word records](../../lib/_tests/lang/ownership/owned_pin_pair_tests.hthr),
[flat rings](../../lib/_tests/lang/ownership/owned_pin_ring_tests.hthr),
[slot maps](../../lib/_tests/lang/ownership/owned_pin_slot_tests.hthr),
[two-buffer sparse sets](../../lib/_tests/lang/ownership/owned_pin_sparse_tests.hthr)
and [BitTree](../../lib/_tests/lang/ownership/owned_pin_tree_tests.hthr).
Every list length in these examples must fit a word. Probes select
candidate proofs. The kernel checks them for arbitrary inputs, including
short buffers and absent keys. The [inference tests](../../lib/_tests/lang/ownership/owned_pin_auto_tests.hthr)
reject a changed fold and show how to supply a key-dependent update.
[General source agreement](../../issues/owned-fn-source-pin.md) remains open.

A certificate that reaches an axiom is refused (`refuse_assumptions`, as
for `compile-x86`). `--no-certify` skips the check and says so on every
output.

**Staging placement and optimizer replay.** A single conversion can run
out of kernel fuel even when the compiler can readily compute its answer.
The [certificate writer](../../crates/cli/src/owned/staged.rs) checks
placement one routine at a time, except when the whole program has at
most four routines and none requests a shared proof. The
[probe](../../lib/lang/ownership/owned_plans.hthr) requests sharing when
a routine exceeds `staged::REPLAY_LIMIT` (96 instructions by `Body::size`
before optimization) or a word pass matches a window during optimization.

1. The probe proposes an input to replay, `<p>_input_<k>`, with adjacent
   leaves merged and registered loop passes applied when requested.
   The kernel checks
   [`place_replay_input`](../../lib/lang/ownership/owned_optimized.hthr)
   against this literal separately at the executable and specification
   schemas. The check includes the loop stub and allocation decisions.
2. One theorem `<p>_replay_<k>` checks that `replay_words` applies the
   registered word patches when enabled and replays the plan to the exact
   optimized routine `<p>_r<k>`. In a staged loop, the kernel separately
   checks header candidate discovery, up to three rounds of filtering
   and the inductiveness of the surviving facts. The
   [composition proof](../../lib/native/bytes_level/bytes_level_replay.hthr)
   reconstructs the same `conjecture_header` result from these checks.
3. `place_replay_one_of` combines each placement equality with the same
   replay theorem. Both schema checks must agree on the input for this
   reuse to type check. The untrusted probe can supply a bad literal,
   but the kernel then rejects the certificate.

**Staging emission.** The certificate states the lowering a piece at
a time using [the staging lemmas](../../lib/native/bytes_level/bytes_level_staged.hthr).

- the code as a literal cut into definitions (`<p>_at_<c>`), and each
  routine's emission its own theorem at the code before it
  (`<p>_emits_<k>`; a routine's emission never reads the code before it),
  joined from the back (`emit_routines_cons_of`,
  `emit_routines_guarded_cons_of`) into `<p>_emitted_0`;
- a routine longer than a part (`staged::PART` instructions) a part at a
  time: its body's nodes as definitions built from their children's
  (`<p>_k<k>_n<i>`), each part's emission a `refl` at the literal state
  (code, register file, frame, placement's rest, label counter) the parts
  before it left (`<p>_k<k>_t<i>`), composed by one lemma per construct of
  the framed emission (`Body::emit_by`, one walk whose frame map reaches
  into branch arms and loop passes): `Body::emit_by_seq_of`,
  `emit_framed_instrs_append_of`, `Body::emit_by_branch_of` and
  `Body::emit_by_loop_of` (each after the frame moves heading the node),
  `Routine::emit_of` / `Routine::emit_by_of` and `Routine::emit_body_by_of`
  around it. For a chunked leaf, `emit_by_plain_leaf_of` checks that no
  allocation or specialized instruction selection applies before using
  the append proof. A record a step makes on the way (the frame's moves, a
  branch's test, a loop's entry) is `Option::get` at the step's own call,
  so only the parts' states are literals the probe reads (`oc_parts`,
  `Body::staged`). A [rotated loop](optimizer-design.md#loop-rotation)
  is checked whole. For a loop split into parts, `Body::emit_by_loop_of`
  also checks that the ordinary layout was selected.
- validity a routine at a time (`routines_valid_cons_of`), the layout by
  `compile-x86`'s label table checked a stretch at a time, and the bytes a
  piece at a time (`native::labels`);
- `Program::lower` and `Program::lower_started` from those
  (`Program::lower_plain_emitted`, `Program::lower_guarded_emitted`,
  `Program::lower_of_plain`, `Program::lower_of_guarded`,
  `Program::lower_started_of_lower`).

The number of statements grows with the program. A single routine's
placement, replay, scope check and slot cap can each still require a
whole-routine walk. A routine whose replay alone exceeds the kernel
budget would need finer staging.

**The specification (`lib/lang/ownership/owned_spec.hthr`,
`spec_world.hthr`).** Built once for every program, so the certificate only
evaluates it:

- *Schema* (`spec_tys`, `spec_strs`): the same `TypeDesc`s as
  `owned::schema_strs`, carrying data. A `DList` of words is a
  `Seq::words` whose windows are itself; `StrsLaws` and `Strs::Laid` hold
  for every `ds` (`spec_laws`, `spec_laid`). Every other type is opaque
  (no reads), so a program whose layout reads such a type does not place
  to the same program and `<p>_placed_spec` fails by `refl`.
- *World* (`spec_world`): each function means its body iterated to the
  least depth at which the recursion ends with coded answers
  (`spec_need`, a bounded search), with arguments forced to their
  signature's codes. That depth is the function's `need`: every function,
  loops included, is measured, unless some function performs a world
  statement (`spec_quiet`). The checker refuses a world statement in a
  measured function, and a measured function's call of an unmeasured one,
  so a program with I/O is specified with no function measured, and
  `EndToEnd`'s clause asks no measure of it.
- *Precondition* (`spec_pres`): the checker's weakest precondition —
  coded arguments on which the recursion ends and the verdict's owed
  residuals (`Due`) hold, with callees' preconditions one depth down.

**The precondition in closed form (`<p>_pres_total`):** `<p>_end_to_end`
holds at arguments meeting `spec_pres`, which is decidable per depth but
is stated as the residuals the checker owes, not as the surface
`requires`/`decreases` clauses. Where the source proves
`<function>_pres_total(): SpecTotal(spec_tys(f::schema), spec_strs(f::schema),
owned::program_fns(f::program), spec_dflt(f::schema))`
(lib/lang/ownership/spec_closed.hthr), the certificate restates it as
`<p>_pres_total`: `spec_pres` holds at every argument list coded at the
signature whose sequences' lengths fit a word (`Inv`), which is every
argument a caller passing words and slices can make. `SpecTotal` is
concluded from `Closed` (`spec_total`): per function, that every call its
meaning reaches is of such arguments at a smaller `rank` (a loop's
`decreases` measure, restated), that it answers coded, and that what the
verdict owes holds given smaller callees; `spec_closed.hthr`'s rules
(`wk_`, `mc_`, `od_`) discharge these over a body by walking it, for bodies
whose writes keep lengths (`sc_shallow`) over a schema whose sequences hold
words (`ElemsSmall`). `lib/_tests/lang/ownership/owned_union_find_pres_tests.hthr`
is the worked case (`uf_find`, `uf_union`). Without such a theorem the
certificate states none, and the `.s` file says the precondition is open.
Records and lists of non-word elements are opaque in the lawful schema
(above).

## 3. Placement refusals: `place_why`

`lib/lang/ownership/place_why.hthr` walks the program the way
placement_seam's `Func::fragment` does: the fragment `place` is complete
on (§25.5). It answers the first function, and the parameter, result or
statement in it, that is outside, with the reason: a `Nat` word or literal,
a whole-sequence copy, a `move`d sequence, a fresh
allocation, a place not laid out, and so on. It is a diagnosis and nothing
is proved of it. A program it finds nothing wrong with that `place` still
refuses is reported as a gap. `lib/_tests/lang/ownership/place_why_tests.hthr`
pins its answers next to `place`'s verdicts.

## 4. The calling convention and what is outside the proof

The entry follows the bytes level's convention:

- Its first six words go in RDI, RSI, RDX, RCX, R8 and R9. A seventh and
  eighth go on the stack just above its return address, as System V
  passes them; the entry loads them into R10 and R11 itself.
- Its answers come back in RAX, RDX, RCX, …
- RBP must hold the stack's floor. A guarded call (one inside a cycle)
  compares the stack pointer against RBP before spending stack. With too
  little room it exits the process with `spent_status()` (139). That is a
  real `exit(139)`, which a parent can tell from a SIGSEGV because it is
  an exit code and not a signal.
- A sequence parameter is two words: its first element's address and its
  element count. A record parameter is its address, with fields packed in
  order. A word parameter is itself.
- At most eight words, for an entry or a called function. A loop is no
  routine of its own: `place` inlines each call of a loop function into
  its caller's routine as a `bytes_level::Loop` (`Callee::Inline`,
  placement.hthr), so a loop's state stays in its caller's registers and
  frame slots and passes no words. A routine that reads more than eight
  words is refused at the plan.
- An `owned fn`'s own size. The certificate is staged (§2), so the
  programs it certifies are bounded by what an `owned fn` elaborates: a
  loop body of a dozen independent writes is past the 8 GiB rail before
  `compile-owned` runs (issues/owned-fn-long-body-elaboration-cost.md).
- A narrow word (`u8`, `u16`, `u32`) is read as zero above its width.
  System V leaves those bits unspecified, so the `.s` shim clears them,
  in the argument register or in a private stack copy. A narrow
  answer comes back zero above its width, as C's `uint32_t` return expects.
- Element reads and writes are total where the source is, and unchecked
  where the source proves the bound. The total forms, `xs.nth(i).unwrap_or(d)`,
  `xs[i] := v` and `xs.update(i, f)`, reflect to a length read and a join on
  `i < len`: the read or write in one arm, the default or nothing in the
  other. Natively that is a compare and a load or store, so an index past
  the list answers `d` (or leaves the list alone) as the source does:
  `sum_words` at `--arg 1,2 --arg 100000` exits 3
  (issues/owned-nth-unwrap-or-unchecked-read.md). Under a test the program
  already makes, `if i.toNat() < xs.len() { … }`, that test is a known
  fact, and a read or write under it is a plain one. The proven read
  `xs.at(i)` (`List::at(i, h: i < xs.len() := infer)`, its proof found from
  that test) is always a plain load, and so are `xs[i]` and `xs[i] := v` at
  a word index under `if i < xs.len_u64()` / `while i < xs.len_u64()`
  (`list_words`: `xs.at(i.toNat())` and the proven write `put_at`, refused
  with the bound named where no test gives it;
  issues/owned-u64-indexing-auto-bounds.md). A bound can also be a
  parameter: `h: ∥i.toNat() < xs.len()∥` or a plain `h: i.toNat() < xs.len()`
  (any proposition: `∥…∥`, a comparison, an equation, `∧`, `¬`) has no
  layout and is erased, so the compiled function takes no register for it
  and its callers pass none; each bound it states (through `∥…∥` and `∧`)
  is known at entry, as a test's is, so the reads and writes it bounds are
  plain (examples/owned-native/erased.hthr,
  issues/owned-erased-proof-params.md). The native entry does not check
  it: the caller owes it, and the `.s` header says so (`precondition:
  open`). The checker still owes each plain read
  its bound, and the guard is what pays it. A guard is a join, and many in
  a row cost the planner and the certificate more than their size
  (issues/owned-wide-guarded-reads-cost.md).

The proof boundary depends on the output.

- **ELF** (`--elf`): one R+X segment for the code and one RW segment for
  the argument buffers (16-byte aligned), plus `PT_GNU_STACK`. With the
  default harness, an unverified prelude pushes words 8 and 7, loads the
  first six and jumps to the certified start code. That establishes the
  start theorem's `stack.Passed(args, …)` premise. The start code sets the
  floor, calls the entry, and exits with the first answer word.
- **`--report`**: the start code is replaced with an unverified harness.
  It sets the same floor and makes the same call, then writes the answer
  words (eight bytes each, little-endian) and every `&mut` buffer to
  stdout, and exits with the first answer word. `--run` runs the ELF and
  reads the report back by parameter name.
- **`.s`** (`--asm`) exports a System V function. A direct symbol
  falls through to offset zero with no guard, stack arrays or hidden
  result pointer, at most eight argument words and at most two result words.
  Its checked prefix clears the high bits of narrow register arguments.
  Full-width stack words stay in place. For exactly seven words with a
  narrow seventh, a checked frame reserves eight bytes for a normalized
  copy and eight for the private return address. The assembler receives
  the literal bytes of the prefix, including the call and cleanup.
  An unguarded entry at offset zero taking a slice and returning three
  words uses a checked 16-byte frame for the result pointer and return
  address. Jumps, guards, stack arrays, other hidden-result shapes and
  eight-word calls with narrow stacked arguments still use unverified shims.
  The header identifies the proof boundary and gives the C declaration.
  It also states the symbol's signature
  (`# signature:`, Rust-like) and its stack (`# stack:`: the bytes below
  the return address the call takes, the shim's and the entry's room, and
  whether any call is guarded), which `crates/linked` reads (§7). The
  certificate is named by its file name, beside the `.s`, so the text does
  not depend on where it was written.
- **Stack arrays** (`let mut t = List::on_stack(v, N);` at the head of
  the body, lib/lang/ownership/owned_stack.hthr): each is the entry's
  last parameters to the certificate, a lent buffer the certified code
  fills with `v` before it reads it, and none to C. The optimized 32-bit
  and 64-bit helpers use [verified REP STOS](optimizer-design.md#124-lowering-a-counted-fill).
  As required by System V, the direction flag must be clear on entry.
  The `.s` shim carves
  them out of its own frame, below the saved registers and above the
  entry's return address, at 16-byte boundaries (`sub rsp`, counted in
  `# stack:`), and passes their addresses and counts. `--elf` and
  `--report` lend zeroed buffers from the data segment, and `--arg` takes
  only the source's own parameters. That carving is the shim's, outside
  the proof; `crc32` (examples/owned-native/crc.hthr) carves its 1 KiB
  table so.

`--stack` (default 1 MiB) is both the static check's budget
(`routine_rooms(entry) + 8 <= budget`, refused otherwise) and where the
floor goes. The start theorem's one premise about the system is that
these bytes below the entry's stack pointer are the process's to write.
For the ELF that is Linux's main-thread stack (8 MiB by default). For the
`.s` it is the calling thread's stack.

`--arena` (default 1 MiB) is the arena an allocating function
(`List::replicate`, a fresh buffer) bumps its blocks out of. Such a
function is lowered at it (`Program::lower_arena`, each `Alloc` a bump
checked against the arena's end), and the ELF reserves it as a segment
of its own (`owned_image::ARENA_ADDRESS`): the bump word, holding the
arena's start, then the arena, zero filled. An exhausted arena reaches
the same stop as a guarded call out of stack, exit 139. Its certificate
states `StartRunsDone` (`lower_started_arena_runs`: a run done at a heap
the arena's prophecy holds of exits with its answer or is spent),
`LowerArenaTracks`, and the composed `EndToEndArena` (placement_seam.hthr,
`owned_end_to_end_arena`): at the level-2 specification, the code's answer
lowers the reflected program's answer and agrees with the placed program at that fuel, and
where the spans' arena lays out that answer's heap (a prophecy a lending
can choose from it: `Spans::prophesy`) the code returns it or is spent. It
is checked whole, not staged. Its `<p>_q()` is the placed program `<p>_r()` replayed at the
optimizer's plan, and `<p>_same` states it runs as `<p>_r()`
(`placed_replayed_runs_same`). An allocating function has no `.s` output: the shim has no arena
to give it. See examples/owned-native/fresh.hthr.

## 5. Arguments (`--arg`, one per source parameter)

| Parameter | Value |
|---|---|
| word | `7`, `0x2a` |
| sequence | its elements at its width, `1,2,3` or `[1, 2, 3]`; `str:<text>` (bytes); `hex:<digits>`; `zeros:<count>` |
| record | its fields, `5,2` |

A sequence's length word is its element count, passed automatically.

## 6. Linux I/O: filters on real pipes

An `owned fn` that calls `io::read`, `io::write` or `io::exit`
(lib/lang/ownership/io.hthr, docs/language/ownership-design.md §3.4) is
compiled like any other: each call is the bytes level's system call (or
exit) in the ELF, so the program reads the process's real standard input
and writes its real standard output. The world (`io::World`, `linux_world`'s
`Io`) is checked as an exclusive `&mut` loan like any written parameter,
then erased from the published program (`owned`'s `erase_world`): it is
no argument and takes no register or stack word. A buffer is
pre-allocated by its argument (`zeros:4096`); a count past the buffer's
length is cut to it.

```
heather compile-owned filters.hthr echo_once --elf echo_once --arg zeros:64
printf 'hello\n' | ./echo_once; echo $?          # hello, 0
heather compile-owned filters.hthr cat --elf cat --arg zeros:4096 --arg 4096
./cat < input > copy                                 # byte for byte
```

- **Exit.** `io::exit(&mut w, c)` ends the process with `c`'s low byte
  where it runs; a function that returns exits with its answer, as any
  ELF here does.
- **Tests.** A count is tested by a relation (`k == 0`, `n < k`, or
  `k == 0 || n < k` under `&&`/`||`), decided where a `Bool` is wanted: the
  call's `let` is a binder, so the test reads the call's count
  (`issues/owned-io-if-prop-sees-pure-answer.md`). A read answers at most
  its count, so an answer past it is an errno, negated.
- **Certificates.** `echo_once`, `cat`, `untab` and `wc_c` are certified
  as in §2, the looping ones routine by routine. Nothing in any of them
  states the source function's I/O meaning
  (`issues/owned-io-level2-world.md`).
- **Not yet.** A program cannot allocate (`issues/owned-io-fresh-buffers.md`),
  or read its `argc`/`argv` (`issues/owned-io-argv.md`). A helper `owned fn`
  that writes the buffer is reflected once per use of its result, so it can
  run twice (`issues/owned-callees-not-in-program.md`): `untab` works a byte
  at a time instead. A loop inside another loop's pass loses the outer
  words it does not carry (`issues/owned-nested-loop-pass-words.md`):
  `wc_c` (`wc -c`) runs three loops in a row (reads, digit count, digits
  by `% 10`, `/ 10` and `.as_u8()`).

`crates/cli/tests/native_owned.rs` (`owned_filters_read_stdin_and_write_stdout`)
pipes bytes through each ELF and checks its standard output byte for
byte and its exit status, a failed write (`/dev/full`) included.

## 7. Linked into Rust: `crates/linked`

An `owned fn` is linked into the workspace by one line of
`crates/linked/generated/OWNED.tsv`, `<module>\t<function>` (or
`<module>\t<symbol> = <function>`). `scripts/linked` compiles it with
`compile-owned --symbol <symbol> --asm`, certificate checked, into
`generated/<symbol>.s`, and writes `generated/owned.rs` from the table and
the signature and stack lines each file states
(`heather_cli::linked::owned_rs`): the file's `global_asm!`, the code
declared over pointers and counts, and a safe wrapper over Rust's slices
(`&[uN]` for a sequence lent to read, `&mut [uN]` for one lent to write,
`uN` for a word, a pair for two answer words), its `SAFETY` comment the
premises of `EndToEnd` in order. Rust's borrows are `Lendable`'s: a written
sequence is apart from every other argument, sequences read may share.
Nothing is written by hand: `crates/cli/tests/linked_exports.rs` holds
`owned.rs` to its generator, and `crates/cli/tests/native_linked.rs`
recompiles every row and compares the assembly byte for byte.

Refused, by name: a record parameter, a sequence taken by `move`, an answer
that is a view or more than two words, and a program with a guarded call (it
would exit the caller's process when the stack's room is spent). The
precondition (`spec_pres`) is the `.s` file's `# precondition:` line: `closed`
where the certificate states `<p>_pres_total` (§2), and the wrapper is safe,
its `SAFETY` comment citing it; `open` otherwise, and the wrapper is a `pub
unsafe fn` whose `# Safety` section leaves the precondition to the caller.

The first export is path-halving union-find, `uf_find` and `uf_union` of
`lib/_tests/lang/ownership/owned_union_find_tests.hthr`, proved correct
there with no axioms; `heather_linked::union_find::UnionFind` is a
union-find over it, and `crates/linked/tests/union_find.rs` holds the linked
code to the source transcribed into Rust on arbitrary arrays and the
union-find to an independent partition.
