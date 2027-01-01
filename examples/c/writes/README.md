# Prove a block of field assignments

[Start with the complete Heather example](client.hthr). The source bytes are

```c
(p)->status=(BUSY);
p->active.count++;
p->notify=done;
p->data=0;
```

The caller describes the fields and inputs, supplies a 24-byte writable
region `g` and tells us that the counter currently contains `n`. The
postcondition lists the four ordered writes, with the count now `n + 1`,
the actual callback pointer and a null data pointer. Its proof is

```hthr
by c_init(by c_writes(g), ⟨by c_reload(old), Triv⟩)
```

Read this inside out.

1. `c_reload(old)` proves the value at byte 4 after writing the tag at
   byte 0. Each read needs evidence in the heap at **that point**.
   `Triv` terminates the list of reads. A plain assignment needs none.
2. `c_writes(g)` checks all four destinations against the same region.
   `c_span` recovers the exact minimum extent of a writable prefix for
   a nonempty list on one base. For two bases use `c_both(g, h)`.
   For several, `c_grants` takes a [list of regions](sequence.hthr).
   Regions can overlap. The rules infer no independence from their names.
3. `c_init` consumes the complete input, resolves field paths and checks
   the effect of each step. Even an empty proposal needs successful
   parsing. Unknown fields, duplicate matches and incompatible signatures
   fail. For a function with a larger grammar, [parse once](syntax.hthr),
   [resolve the statements](resolve.hthr) and use `c_trace` on the
   resulting actions. This keeps parsing out of subsequent proof edits.

## Load your own block

Put the exact preprocessed statements in a file. Start with the four
above, or use this minimal example. Run from the repository root
with the checker and [proof tools](../tactic/README.md#edit-a-proof)
built. Choose a new directory for the result.

```sh
printf '%s\n' 'p->count++; p->data=0;' > target/example.c
python3 examples/c/assignments.py target/example.c --name Example --out target/c-example
```

Open `target/c-example/client.hthr`. The [driver](../assignments.py)
supplies the original bytes, the proposed tokens and the grouping of
the statements. Its `parsed` theorem proves the whole block was read.
`resolve` proves, **for any field table**, that reading the text gives
the same result as resolving those statements in that table. Either
side can still fail on a missing field or incompatible type. To check
success for your own `scope`, import `examples::c::tactic::resolve`
alongside the other imports and prove the following in `C::Source::Example`.

```hthr
theorem checked: scope.read(Expanded::body) = Some(scope.lower(statements)) {
    by c_resolve(scanned)
}
```

The next section on [reusing the result](#check-the-four-writes-many-times)
shows how to get the heap effect. The generated proof accepts one or
more `p->field` assignments or postfix updates, nested `.field` paths,
a name or `0` on the right and single parentheses around a base or
right side. It omits declarations, expressions with calls, comments
and line directives. [A complete function](../submit/README.md#check-the-whole-uv__work_submit-definition)
uses the same block rule between two calls.

The driver checks the complete generated file, then replays the
selected proofs and dependencies in **both kernels**. `report.json`
records the input, generated file and wire digests and the replay
results. When importing more than one generated file, give each a
different `--name`.

## Reuse a parse when editing a proof

[The reset example](../tactic/handler_tests.hthr) reads a whole function
including both parameters and both braces.

```c
void reset(Data*p,int s){ p->size=0; }
```

First give `c_scan(pieces, leading)` the leading whitespace and a
list of pairs, each a token and the whitespace after it. The proof
target names **both** the input bytes and the list of tokens.
[The scanner proof](../source/scan.hthr) reconstructs the bytes, checks
the token boundaries against the following bytes and proves the result
of the usual `ByteText::stream.whole`. The pieces can come from an
untrusted helper. Splitting `->`, hiding a semicolon in a gap or
joining `- -` into `--` fails. See [four examples](../source/scan_tests.hthr)
including the character constant `'\0'`. For line markers, use the
ordinary reader. The shortcut requires plain whitespace.

Name the resulting theorem `tokens`. Now prove the write plan with

```hthr
by c_clear_handler(b"p", b"s", b"size", tokens)
```

[The grammar proof](signature.hthr) checks the complete callback
against `Handler::read` for the supplied function and record names.
The proof covers one unparenthesized `p->field = 0;` statement in a
`void` callback with parameters `T *p, int s`. It checks the name
restrictions and resolves the unique member in the supplied layout,
including width, alignment and extent. Here that yields a four-byte
unsigned zero at offset eight. In [libuv's example](../threadpool/application.hthr)
the same spelling of zero gives a null pointer at offset zero.
The heap and machine proofs still have to establish that the store
can run and that it has the claimed effect.

For the 65-byte `delivered` definition, direct reduction left the
final proposition unfinished in the reference kernel at 200 million
fuel. Splitting the same claim into a token proof and a grammar proof
checked all 505 entries with 40 million fuel in the reference kernel
(2.69 s) and in 50 ms in the arena kernel. These are single replay
measurements. The [end-to-end check](../threadpool/README.md#check-the-two-symbols-in-every-returning-executable)
also includes the linked code and the application result.

## Check the four writes many times

The [short client](client.hthr), [explicit plan](reuse.hthr) and
[inferred plan](inferred.hthr) prove the **same heap equation** over
the same source and premises. The first needs no hints. To reuse the
work, put the split of the input and the statement forms in a separate
module. Each form records the selector, any parentheses and what
follows the field. For instance, `p->active.count++;` goes through

```hthr
Phrase::Line::mk(Phrase::Target::mk(b"p", false, b"active", [b"count"]), Phrase::Value::update(true))
```

In the first pass, `c_scan` checks the token list, yielding `scanned`.
Then choose one of two proof goals.

| Goal | Proof | Use |
| --- | --- | --- |
| `scope.read(src) = Some(plan)` | `by c_assignments(lines, scanned)` | Check the exact order, types, offsets and values of a proposed plan. |
| `scope.read(src) = Some(scope.lower(lines))` | `by c_resolve(scanned)` | Let the field table choose those instructions. The tactic still proves successful resolution. |

Name this second theorem `checked`. The effect proof becomes

```hthr
by c_compiled(checked, by c_writes(g), ⟨by c_reload(old), Triv⟩)
```

Changes to the heap argument, permissions or postcondition can reuse
`checked`. Changing the field table calls for a new resolution proof.
Changing the source bytes also requires a new scan. [The block proof](program.hthr)
requires at least one statement and checks end of input. It uses the
same [grammar](syntax.hthr) as `c_init`. Missing fields, an ambiguous
base and a callback assigned to a counter fail before any heap proof.

[The application](../threadpool/user.hthr) uses this split for a
single null store whose plan also participates in the comparison
with a complete [C callback](../threadpool/application.hthr).

## Replace a block and compare every cell

[The replacement](change.hthr) reverses the four statements and
changes the parentheses. The entire comparison proof is

```hthr
by c_equivalent(checked, after)
```

The arguments are the successful reads of the two C inputs. The
[conclusion](replacing.hthr) quantifies over **all** permission maps
and initial heaps. For the example the base address and callback value
are arbitrary too. Both runs return `None` on exactly the same inputs.
When successful, the final heaps agree at every address, including
unknown cells and all indexed pointer fragments. The result does not
compare the order of intermediate writes, the reason for a failure or
observations by another thread.

[`c_reorder`](../tactic/reorder.hthr) finds the next requested action
in the remaining list. It may move that action past a write only if
the actual byte ranges are disjoint. [The swap proof](exchange.hthr)
accounts for the read in each increment or decrement.
[Composition](replacing.hthr) allows an arbitrary prefix and suffix
of these actions. A later read can overlap either write. See the
[repeated-action tests](../tactic/reorder_tests.hthr).

[The alias counterexample](alias.hthr) binds `p` and `q` to the same
four-byte unsigned field. It proves the two orders give different
results even though both addresses are writable.

| Initial value | `p->n=0; q->n++;` | `q->n++; p->n=0;` |
| --- | --- | --- |
| Zero | Low byte 1 | Low byte 0 |
| Uninitialized | Succeeds and stores 1 | Fails on the first read |

These proofs compare the single-threaded field interpreter. They
require ordinary, nonvolatile fields, a fixed layout and no intervening
calls. Rejection means the rule could not justify an edit. It need
not imply a counterexample. For example, two overlapping stores of
the same value can require a different proof.

### Compare two files

If the files include their type declarations and function signature,
[derive the field table from C](../record/README.md#compare-two-files).
For two blocks with a supplied table, run

```sh
python3 examples/c/field_edits.py examples/c/writes/before.inc \
  examples/c/writes/after.inc examples/c/writes/layout.json --out target/c-edit
```

The [driver](../field_edits.py) reads [before](before.inc), [after](after.inc)
and a [field table](layout.json). It generates the two parses and
the `preserves` theorem in `target/c-edit/comparison.hthr`, then checks
the theorem and all its dependencies in both kernels. The accompanying
`report.json` includes input digests and replay results. For this
example both kernels checked 759 entries in 73 ms and 5.88 s respectively.

The JSON table is a **layout assumption**. Use byte offsets and object
sizes for the target build. The model supports four- and eight-byte
unsigned fields, four-byte enum tags and eight-byte pointers. Use a
dotted key for a nested selector. The type name on a tag or pointer
must match its input. A numeric input with `value` denotes a constant.
Without it the theorem quantifies over every value of that width.
Pointer arguments can be null. The object addresses and pointer
values remain symbolic and can alias.

Try moving a write before the read it depends on or changing an input
name. An unresolved field fails at `resolved`. An unproved swap or
different operation fails at `preserves`. [The regression tests](../assignment_checks.py)
include six assignments with symbolic integers of both widths. They
also change the order of two dependent operations, substitute a
different variable, reverse an increment and remove a write.

## How much follows from that proof?

| Result | Read the proof | What still needs checking |
| --- | --- | --- |
| Source execution | [Execution](execute.hthr) and [trace](actions.hthr) | Supply a valid interface and values for the parameters. |
| Exact typed heap | [Ordered assignments](block.hthr) | Prove any claimed preservation. A scalar can tear a pointer and a later assignment can overwrite the same field. |
| Bytes in a machine layout | [Trace projection](traced.hthr) and [write projection](lower.hthr) | Provide an initial representation. A compiler that delays, combines or reorders stores needs a separate argument about the instructions. |
| Actual displacements | [Projection example](projection.hthr) | `by c_lower` folds nested offsets. It requires the same order, widths, locations and encoded values. |
| Protected stack and heap together | [Frame proof](stack.hthr) and [request example](../submit/framed.hthr) | A stack slot used as scratch must lie outside live C storage and miss the saved frame. Prove the permissions and the actual instruction path separately. |

The reader accepts named pointer and scalar inputs, unsuffixed zero for
pointers and unsigned fields, and discarded postfix increments or
decrements on 32- and 64-bit unsigned fields. A destination starts at a
named pointer and follows one `->` and zero or more `.` selectors. It
requires a declared path, natural field offset alignment and space in
the declared record. The caller checks the actual type declarations,
the base alignment and object lifetimes, which union member is in use,
and the identity of each pointer input. This is sequential reasoning
with no hidden calls, volatile accesses, atomics or racing writes.

Run `python3 examples/c/tactic_checks.py` after setting up
[the proof tools](../tactic/README.md#check-the-tactics). Try replacing the callback with a pointer
of another type, or write one byte of the count before reusing the
initial value. The regression suite requires both proofs to fail.
