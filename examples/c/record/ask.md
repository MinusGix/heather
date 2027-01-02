# Ask a new question about a compiled C function

The [record importer](README.md#infer-a-contract-from-one-file)
proves a proposed contract from one C file or two revisions. Use
[`record_ask.py`](../record_ask.py) to check a claim of your own
against those proofs. A question can concern one field of a larger
update. Each successful answer is a Heather theorem.

## Try it

Build the [editor and proof extractor](../tactic/README.md#edit-a-proof).
Run the commands below at the repository root in the same environment
as [the importer](README.md#check-the-compiled-files). Use new output
directories.

```sh
cargo build --release -p heather-k1-modules --example proof_edit --example proof_slice
python3 examples/c/record_edits.py examples/c/record/begin/before.c \
  examples/c/record/begin/after.c --infer --compile all --require-both \
  --out target/begin-proof
python3 examples/c/record_ask.py target/begin-proof --out target/begin-answers
```

After `Loaded`, enter one question per line. End input with Ctrl-D
on an empty line on Unix. For a noninteractive run give the questions
on standard input or repeat `--ask 'p->status == BUSY'`.

```text
p->status == BUSY
p->active.count == old + 1
keep p->data
keep p->notify
p->status == 7
```

The original and the edit both write the status and increment the
counter. GCC and Clang can also choose different schedules. One
question here checks **24 claims**. Four concern the two files on
the two layouts. Twenty concern the ten objects, each checked against
both source versions under its own ABI.

For a quick source run omit `--compile all --require-both` in the first
command or give `--source-only` to the second. The latter does not
load the machine modules. By default the command needs two-kernel
receipts for all selected objects. It refuses to drop an object from
a question silently.

## What a question means

| Input | Claim at the end of the function |
| --- | --- |
| `p->status == BUSY` | The field has the typed value of the declared enum constant. The name is looked up in the checked C interface. |
| `head->next == tail` | A pointer field has the entry argument's value. This includes the pointer target type. |
| `p->status == 7` | The enum has the indicated numeric value. Unsigned fields also accept constants that fit. Literal zero can denote a null pointer. |
| `head->pending == old - 1` | There is an initial typed read of this very field. Its final value is the old word minus one modulo the field width. Addition uses the same rule. |
| `p->length == length + 1` | An unsigned input parameter supplies the starting word. The width comes from the parameter. |
| `keep p->notify` | Given an initial typed read of this field, the caller gets it back. [Disjointness](README.md#prove-that-a-field-survives-a-call) covers all its bytes. |

Questions use a small assertion language. Write a selector, `==`
and a declared name or decimal number. An unsigned input or `old` can
also have a decimal number added or subtracted. Decimal inputs range from 0 to 2⁶⁴ − 1. Counter arithmetic
uses the field width. The named inputs and constants retain their
types. The tool does not apply C's usual arithmetic conversions to
compare values of different types. `keep` requests a proof that
the function writes elsewhere. It requires no initialized value at
the time the question is posed. The caller supplies that premise
when using the answer.

The [front end](../record_questions.py) translates a question to
a selector and a small Heather term. You can inspect them directly
in `question1.hthr`. [`Expect` and `Matches`](expect.hthr) define
the meaning of the right side. [`c_predict`](../tactic/predict.hthr)
checks it against a named result. The proof works for any source
with the specified checked interface. Each use then supplies the
actual signature and the proved effects of that file.
[`Answers`](../tactic/predict_return.hthr) adds the same claim to an
existing call proof with its access trace. It proves return with
both a typed source read and a corresponding machine word. All
[entry premises](README.md#find-the-destination-from-the-c-signature)
still apply.

## Ask about a whole caller

[Check the three packet files](../two_calls/README.md#link-the-three-files)
with `--caller`. You can also start with
[a saved build](../two_calls/README.md#check-a-saved-build).
From the repository root, ask about the state at the return from
[`deliver`](packet/deliver.c).

```sh
python3 examples/c/record_ask.py target/packet-linked \
  --out target/delivered --ask 'p->kind == kind' \
  --ask 'p->length == length + 1' --ask 'p->data == data'
```

| Question | How the proof gets the answer |
| --- | --- |
| `p->length == length + 1` | `describe` stores its `length` argument. `advance` increments that value, modulo 2⁶⁴ on LP64 and 2³² on LLP64. |
| `p->length == old + 1` | Unproved. `old` names the value at the outer entry. The first call overwrites it before the second call reads the field. |
| `p->kind == kind` and `p->data == data` | The first call writes both fields. The second call's write misses them, so both values survive it. |
| `keep p->data` | Unproved for this implementation. Omit the assignment to `data` in `describe` and recheck the caller. Now `keep p->data` succeeds and `p->data == data` is unproved. |
| `packet->length == length + 1` | Unproved. `packet` is a parameter of `advance`. Use the caller's spelling `p`. |

[`c_alias`](../tactic/predict_chain.hthr) checks that the two names
pick out the same field, using both interfaces, the shared declarations
and the proof of the forwarded address. `c_predict_chain` finds a typed
value either among the last function's results or among the earlier
values that it preserves. It checks the expectation against the caller's
arguments and initial heap. A `keep` question instead checks separation
from the writes of **both** functions.

[The observation](../two_calls/observation.hthr) includes the machine
representation of the field in the returning thread's memory. The
[general rule](../two_calls/property.hthr) takes a property of the
initial heap, final heap and returning machine state. It derives that
property from the same execution as the outer return. All the
[entry conditions](../two_calls/library.hthr) still apply.

One pass over the three successful questions checked 37 claims apiece.
Two were about the source and 35 covered all the linked builds. The
session opened in 41.0 seconds. The three edits took 244–966 ms each.
These times exclude the final export and replay. Both kernels checked
the dependencies of all 111 claims in 17,278 entries. The editor and
standalone exports matched byte for byte.

## What to do with a failed question

Try `p->active.count == old + 2`, `keep p->status`, then a correct
question. A failed check does not become a premise for another edit.
`Unproved` means the rules did not establish the question. A store of
the same value, for instance, can defeat the disjointness proof.
A counterexample would need separate evidence. `Invalid` identifies a
malformed request. Unexpected checker errors stop the run.

The [edit session](../proof_session.py) pins the imports and submits
each question as a complete buffer. The arena kernel checks each
successful edit immediately. At end of input the tool combines all
accepted questions in `answers.hthr`, exports the proof and compares
it byte for byte with a standalone check. It replays the entire
export in the arena kernel and all answer dependencies in both kernels.
See `answers/proof.k1`, `answers/slots.tsv`, `diagnostics.txt` and
`report.json`. Exit status 0 means every question succeeded, 1 means
at least one was invalid or unproved, and 2 signals an input or
checking error. A batch with no successful questions has no combined
proof.

Use a fresh import after changing a C file. The questions refer to
the bytes in the indicated receipt. The tool checks module and object
hashes against that receipt. It does not search for a newer version
of the original source on disk.

## Time to ask another question

These runs used the release binaries on a shared four-core Linux
machine. Each row starts a new editor. The time range measures a
successful question from the start of translation to the editor's
reply, including writing the buffer. It excludes startup, the initial
import of C and its objects, and the combined export and replays at
end of input.

| Function | Open | Checked questions | Time per question | Claims replayed | Entries in both kernels |
| --- | ---: | ---: | ---: | ---: | ---: |
| [`activate`](before.c), source only | 3.61 s | 6 | 14–34 ms | 12 | 1,452 |
| [`finish`](finish.c), five objects | 26.17 s | 3 | 66–209 ms | 21 | 14,851 |
| [`begin`](begin/before.c) and [edit](begin/after.c), ten objects | 27.31 s | 5 | 94–210 ms | 120 | 15,267 |

The last run used the import from [the callback example](README.md#keep-a-callback-across-an-edit).
It asked the five questions above and inserted four unsuccessful ones
after the counter question. `p->active.count == old + 2` took 77 ms
and `keep p->status` took 639 ms. Both requests were rejected.
Both subsequent preservation queries succeeded. The `activate` session
included one repeated success, two syntax errors and four unproved
questions. All three exports matched the standalone files byte for byte.

The [query generator](../record_questions.py) resolves the expectation
under a signature hypothesis. A failed lookup can otherwise open the
parser on the entire source while trying to reconcile types. In two
passes over three rejected `resize` questions, checking directly with the
file took 1.16–2.10 seconds apiece. Checking once with an abstract file
and then supplying the actual signature took 19–186 ms each. The latter
also shares one proof between revisions.
