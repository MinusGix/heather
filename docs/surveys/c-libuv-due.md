# Does changing one comparison change the timer result?

In [libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/timer.c),
`uv_timer_get_due_in` reads its timer and follows a pointer to a second
object. We kept both versions of each compiler's input and asked three
questions.

* Can Heather derive a result from the existing C and an initialized heap?
* Does the code in each object implement that result for every such call?
* Can the same caller use an edited version with a different guard?

For these definitions the answer to all three is yes. GCC changed the
instructions after the edit. Clang emitted exactly the old instructions.
The two compilers also disagree on how many comparisons are necessary.

```c
uint64_t uv_timer_get_due_in(const uv_timer_t* handle) {
  if (handle->loop->time >= handle->timeout)
    return 0;

  return handle->timeout - handle->loop->time;
}
```

The [driver](../../examples/c/due_select.py) changed the `=` in `>=` to
one space in a private copy of each expanded translation unit. The
remaining source intervals stay put. As a control we also compiled the
untouched `.i` files with the same code generation flags. Each reproduced
the entire corresponding original object byte for byte on this run.
The driver requires equality of the selected instructions, so that
incidental differences in object metadata need not invalidate that check.

## What the proof reads

A [reader in Heather](../../examples/c/due/source.hthr) consumes the
selected typedefs, member declarations and complete body. The parameter's
name has to match each path. The pointer type on the first record must name
the second record. Both integer fields must be ordinary `uint64_t`.
[Examples rejected by the reader](../../examples/c/due/controls.hthr)
include a volatile pointer, a wrong member, an incompatible pointer and a
write through the parameter. They are outside this reader's scope.

The [source relation](../../examples/c/due/heap.hthr) takes one argument
and one heap. A defined call requires two live readable regions, the
pointer in the first, and the initialized deadline and clock. Matching
address bits alone do not establish the pointer. These facts determine
the same two words on every evaluation of the paths. Reads are ordinary
and the records stay still throughout the call. The model makes no
prediction for a missing link, a dead object or a concurrent update.

Let `x` be the deadline and `y` the clock, both unsigned. When `x = y`,
the original returns zero at the guard. The edited body falls through
and subtracts equal numbers. Both return `max(x − y, 0)` in mathematical
integers. This includes the high bit of either word. The
[arithmetic proof](../../examples/c/due/delay.hthr) and `replacement`
give both directions of the source relation, including the unchanged heap.

## What the instructions do

Both drivers agreed on each layout. The position of the clock moved by
480 bytes between the two ABIs. Sizes and offsets are in bytes.

| x86-64 build | Timer size | Loop pointer | Deadline | Loop size | Clock |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux, System V | 152 | 8 | 128 | 848 | 544 |
| Windows, MinGW | 160 | 8 | 128 | 472 | 64 |

The measured code used GCC 14 and Clang 22 with `-O3`. The instruction
counts include `ret`.

| Provider | Instructions | How it selects the result |
| --- | ---: | --- |
| GCC, original | 9 | Subtract, compare `y` to `x`, use zero for unsigned `y >= x` with `cmovae` |
| GCC, edited | 9 | Subtract, compare `x` to `y`, use zero for unsigned `x < y` with `cmovb` |
| Clang, both | 6 | Clear the result register. Subtract the clock from the deadline and select the difference with `cmovae` if there was no borrow. |

For example, the first Clang load on Linux reads the pointer at
`rdi + 8`. The subtraction itself loads the clock at `rcx + 544`.
On Windows the first load uses `rcx + 8` and the subtraction uses
`rdx + 64`. [The address proof](../../examples/c/due/loads.hthr)
gets the inner address from memory. The clock is never an extra
argument. The read permission covers the three eight-byte fields
and the return word. The write permission is empty.

For each original and edited object, the [certificate](../../examples/c/due/file.hthr)
connects the read source to the symbol, object bytes, decoder, layout and
execution. `Certificate::implements` reaches a return respecting the
calling convention. Its result register and heap characterize exactly
the defined source outcomes. [The machine theorem](../../examples/c/due/machine.hthr)
lifts this to an undisturbed run with the code loaded, the required
features, layout and rights, an upward copy direction and a valid
return address. Replays for Linux and Windows checked 29,672 and 29,692
entries respectively, with zero axioms, unfinished proofs or dependents.

The build process, choice of source intervals, enclosing declarations
and compiler measurements remain trusted inputs. The proof does not
derive a C layout from all the headers. The machine theorem concerns
the loaded function, independent of the host linker and event loop.

## Check the calls

We used a [client](../../examples/c/due/client.c) compiled separately
with each compiler. Each unchanged caller object ran against both
providers, before and after the edit. The edited object preceded the
archive on the link line. [The link check](../../examples/c/due_clients.py)
verified the member in the original archive, the client's call destination
and the provider instructions in the resulting executable. These checks
and the native runs are observations outside the theorem.

Each of the 16 links ran 65,536 small input pairs, 256 pairs including
width and sign boundaries, and three starts on a live timer with delays
of 0, 23 and `UINT64_MAX`. The live test reads `uv_now` from the loop and
accounts for the deadline saturating. All **1,052,720 calls** returned the
expected values and left the three fields intact. The Windows runs used
Wine. No claim about Microsoft's compiler or the correctness of
`uv_timer_start` follows.

[Negative controls](../../examples/c/due_checks.py) require failure at
the relevant declaration. A reversed guard fails the source check.
An aligned, in-bounds but different clock location fails the access proof.
A signed conditional move fails the result proof. Changing the object
without changing the claimed instructions fails the byte comparison.

Follow the [reproduction instructions](../../examples/c/README.md#change-the-timer-comparison).
The [setter and getter experiment](c-libuv-updates.md) gives a separate
proof for a caller that writes a field before reading it.
