# Ask a question about a C loop

The update in [score.c](../syntax/score.c) multiplies the running score
by 33, then adds one byte. Does it matter if the addition goes first?
Try both the proposed change and a rearrangement that preserves the result.

From the repository root with Clang installed, build the checker and
[load the C file](../README.md#prove-a-fold-over-an-array) once.

```sh
cargo build --release -p heather-k1-cli --bin heather
cargo build --release -p heather-k1-modules --example proof_edit --example proof_slice
python3 examples/c/read.py examples/c/syntax/score.c score \
  --load target/my-score --infer-fold
python3 examples/c/fold_ask.py target/my-score --out target/my-answers \
  --ask '7, (acc + x) * 33' --ask '7, 32 * acc + (x + acc)'
```

| Proposed seed and update | Checked conclusion |
| --- | --- |
| `7, (acc + x) * 33` | On the one-byte input `[1]` the C function returns 232 and this formula gives 264. |
| `7, 32 * acc + (x + acc)` | The C function returns this fold for **every** input, including overflow. |
| `8, acc * 33 + x` | On `[]` the C function returns 7 and the proposed result is 8. |
| `7, 231 + x` | Every single byte agrees. On `[0, 0]` the function returns 7,623 and the formula gives 231. |

Omit `--ask` to try one line at a time. End input with Ctrl-D for the
combined export and replay, or pipe in [an example session](score.txt).

```sh
python3 examples/c/fold_ask.py target/my-score --out target/more-answers \
  < examples/c/contract/score.txt
```

Each line has a seed, a comma and an expression in `acc` and `x`. Use
unsigned constants in decimal or hex, parentheses, and `+ - * ^ |` with
C precedence. The formula uses unsigned result-width arithmetic, widening
the element `x` if needed. The C definition goes through its own type checker.

## Replace the C function

Use `replace FILE` instead of a formula. Keep the same name, array element
width, result width and 64-bit count. Each edit is compared with the
original, so you can keep editing the same file and ask again.

```sh
python3 examples/c/fold_ask.py target/my-score --out target/compare-score \
  --ask 'replace examples/c/syntax/rearranged.c' \
  --ask 'replace examples/c/syntax/weighted.c'
```

| Replacement | Conclusion checked about the two C definitions |
| --- | --- |
| [Accumulate in a different order](../syntax/rearranged.c) | `Agree` gives one common, unique return for every array and matching length. |
| [Multiply the new byte too](../syntax/weighted.c) | `Disagree` gives unique returns 232 and 264 on `[1]` and rules out `Agree`. |

[Both theorems](pair.hthr) concern two separate parses of actual expanded
C. The [editor](../fold_replacement.py) takes a fresh snapshot of the
replacement and uses Clang on the original target and language dialect.
For a custom build, supply a preprocessed `.i` file. The editor does not
repeat database flags or assume two compiler versions have the same
preprocessor. The report names the compiler and records the raw and
expanded snapshots for every submitted edit. The saved baseline can also
come from the GCC reader.

A failed loop check leaves **Unproved**. Try changing `i++` to `i += 2`.
The [equation tactic](../tactic/expect.hthr) reports “increment the index
by one and repeat the test”. Even when an update looks different on a
sample, the editor needs a proof that both C loops implement their
recurrences before it can claim a disagreement. Changing the signature
or using an expression outside the supported grammar leaves **Invalid**.

## What each answer means

| Answer | Evidence |
| --- | --- |
| **Proved** | A proof equates the seeds and the updates at arbitrary `acc` and `x`. [Revision](revise.hthr) transports the original proof through the entire fold. |
| **Refuted** | An explicit list and count, a proof of the C function's unique result on those inputs, a proof of the proposed result and a proof they differ. [Uniqueness](unique.hthr) rules out the proposed universal claim. |
| **Unproved** | The tactic could not establish equality of updates and the search found no witness. For example `(x \| 255) - 255` vanishes on bytes, but `ring` alone does not use that bound. |
| **Invalid** | The input is outside the formula language. |

The host [searches](../fold_questions.py) lists of length zero, one and
two over 0 through 3. Passing these 21 trials proves nothing by itself.
A proposed witness must survive the [digit checks](../digits/word.hthr).
For example, on `[1]` the 64-bit sum is 1 while repeated subtraction
from zero gives 18,446,744,073,709,551,615. Heather checks that subtraction
by adding 1 back modulo the word width. The [multiplication rule](../digits/multiply.hthr)
checks the low digit and every carry in turn. A [test](../fold_query_checks.py)
alters one carry and requires Heather to reject the proof.

The existing 64-bit [FNV-1a benchmark](../../../bench/programs/fnv1a/fnv1a.c)
also works. Increasing its multiplier by one changes the result on `[0]`
from 12,638,153,115,695,167,455 to 8,887,390,081,332,271,876.

```sh
python3 examples/c/read.py bench/programs/fnv1a/fnv1a.c fnv1a \
  --load target/my-mix --both --prove-as fnv1a
python3 examples/c/fold_ask.py target/my-mix --out target/mix-answers \
  --ask '0xcbf29ce484222325, 0x100000001b4 * (acc ^ x)'
```

## What to check on disk

Use a fresh directory for each run. `report.json` records input hashes,
individual answers and timings, and the roots selected from `answers.hthr`.
During editing, Heather checks one proposed proof against the open imports.
At EOF the editor checks the successes together, a fresh process rebuilds
the same module and the two exports must match byte for byte. Both kernels
then replay `answers/proof.k1`, including the C import and its dependencies,
with a reference allowance of 40 million steps per declaration. An input
or proof integrity error stops the run. The commands above intentionally
return 1 when any answer is refuted, unproved or invalid. A session with
all claims proved returns 0. Execution and replay errors return 2.

In a run of the 26 lines in `score.txt`, opening the imports took 2.027 s.
The 15 proofs had a median response time of 19.4 ms and the nine refutations
27.8 ms. One formula was unproved and one invalid. Those wall times are for
individual questions after opening, excluding the final export and replay.
Both kernels checked all 24 conclusions and their dependencies in 1,980
entries with no axioms or unfinished declarations. Timing depends on the
machine and other activity. These are C source claims. They assume the
reader's array model and the chosen preprocessed definition and say nothing
on their own about the bytes emitted by a compiler.
