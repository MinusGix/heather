# The spelling pass over `lib/`

A plan. Nothing of it has been run on `lib/`, apart from `std/algebra` and
`std/analysis`, which are done. The decisions are in
[the surface plan](surface-plan.md), and the issue is [[one-spelling-pass]].

The short version: a script does the seven rewrites that can't change a term. Then
`scripts/same-terms` shows that nothing changed, file by file. `lib/` has to be frozen
for about an hour, if the script is finished before. Everything that takes judgement
(`rw` in place of `J`, numerals, sums, powers) stays out of the pass and is done folder
by folder afterwards.

## What was tried

On a copy of `lib/` from 2026-12-24, a script of 90 lines did rows 1 to 7 of the table
below, on the text and without a parser. It took two and a half minutes for 1013 files.
33 files didn't parse afterwards and a few more didn't check. Those were put back, and
the others were compared:

| Part | Files changed | Checks with `--deny-axioms` | Terms |
|---|---|---|---|
| `std` | 311 of 408 | yes | the same, in all of its 17 top files |
| `k1` | 21 of 23 | yes | the same |
| `c0` | 14 of 25 | yes | the same |
| `x86` | 414 of 511 | yes | the same |
| `native` | 33 of 46 | yes | the same, in all of its 13 top files |

So the pass is possible with a script, and the errors of a script are found.

## Which rewrites

How often each old form is in the library now, counted in the text without comments. The
last column is what the trial left. Most of that is in the files that were put back, and
the rest is work for the script.

| # | From | To | `std` | `x86` | `native` | `k1` | `c0` | Left |
|---|---|---|---|---|---|---|---|---|
| 1 | `\|x: A\| e` | `λ x => e`, `λ(x: A) => e` | 5528 | 15690 | 563 | 144 | 1030 | 4228 |
| 2 | `a == b` in a statement | `a = b` | 9615 | 8006 | 354 | 181 | 1227 | 8180 |
| 3 | `let x = e`, `have h = e` | `:=` | 4096 | 4960 | 128 | 124 | 1030 | 1580 |
| 4 | `theorem t: P = proof;` | `theorem t: P { proof }` | 1963 | 0 | 0 | 0 | 77 | 177 |
| 5 | patterns `Zero`, `Succ(m)` | `0`, `m + 1` | 2360 | 206 | 148 | 155 | 378 | 496 |
| 6 | `Pi(\|x: A\| P)` | `∀ x: A, P` | 434 | 0 | 0 | 63 | 105 | 291 |
| 7 | `Exists::mk(a, b)` | `⟨a, b⟩` | few | 0 | 0 | 0 | 0 | |
| 8 | `Exists<A>(λ x => P)` | `∃ x: A, P` | 138 | 0 | 25 | 0 | 0 | all |
| 9 | `And<P, Q>`, `Or`, `Iff` | `P ∧ Q`, `P ∨ Q`, `P ↔ Q` | 1342 | 24 | 44 | 18 | 114 | all |

**A tenth row takes `generalizing` out.** An arm changes every fact about the value by
itself now, so `match n generalizing (h) { … }` is `match n { … }`. The word stays where it names something that
doesn't mention the value, for a hypothesis named with `with (ih)`. `lib/` has it in 1,964 places. Taking it
out of a copy everywhere, and putting it back where a file no longer checked, showed that nearly all of them can go.

**Three more spellings** came in since: `Pair<A, B>` is `A × B` (decided on 2026-12-24, and [the sign is built](../../issues/product-type-sign.md)), `Divides(d, a)` is `d ∣ a`, and `mul(a, b)` on `ℕ` is `a * b`, the same term since `*`
computes. `d ∣ a` is done in `lib/`. `mul(a, b)` is left for the pass, which has to add parentheses: `mul(a + b, c)` is `(a + b) * c`.

8 and 9 are to be added to the script. `Or<A, B>` with data in it stays as it is, since
`∨` is for propositions. `∀` is written for propositions. A function type stays
`(x: A) → B`.

**Row 2 is the one that needs care.** The count has the tests that give a `Bool` in it,
which stay `==`. Two things came up:

- `f(a == b, c)` can't become `f(a = b, c)`, since that gives the argument called `a`.
  It has to be `f((a = b), c)`. This was the reason for most of the files that parsed
  and didn't check. If `f` does have a parameter `a`, the file may still check and say something
  else. That is found by comparing the terms.
- The script changes `==` only in the statement of a `theorem` or a `have`. In types of
  fields, in `fn … → Sort` and in the function that `J` takes it doesn't know which of the
  two is meant. There, change it and let the check decide: a statement where a `Bool`
  belongs is an error, and the other way round too.

### One name for turning and joining equations

Decided by Minus on 2026-12-24: `h.symm` and `h.trans(g)`, and no other names. Today there are eleven, with 13,689 uses in 617 files:

| Today | Uses | Declared in |
|---|---|---|
| `flip(h)`, `chain(h, g)` | 3,565 and 5,693 | `std/core/loop.hthr`, and `chain` again in `std/crypto/sha2.hthr` |
| `sym(a, b, h)`, `trans(a, b, c, h, g)` | 1,310 and 2,201 | `std/num/sub_repr.hthr` |
| `path_sym`, `path_trans` | 155 and 320 | `std/sys/machine/path.hthr`, and with the points written in `std/category/groupoid.hthr` |
| `int_flip`, `int_chain` | 165 and 242 | `std/num/int.hthr` |
| `rel_symm`, `rel_comp_eq`, `data_sym` | 23, 4 and 11 | `std/core/relation/core.hthr`, `std/data/store/support.hthr` |

**A pass of its own** (Minus, 2026-12-24), since `h.symm` and `h.trans(g)` are built now. The tool is `scripts/equations`:

- `flip(h)` becomes the first of these that checks: `h` alone, since a proof of `a = b` is enough where `b = a` is expected, then `h.symm`, then `Eq::symm(h)`.
- `chain(h, g)` becomes `h.trans(g)`, else `Eq::trans(h, g)`. A `by …`, a `λ` or a `match` never goes before the dot.
- `Eq::symm` and `Eq::trans` are in `std::core::logic`. They are for a proof that only its goal tells apart, such as `f(_)`.

```heather
theorem times_one(n: Nat): mul(n, 1) == n = trans(mul(n, 1), mul(1, n), n, mul_comm(n, 1), mul_left_one(n));   // before
theorem times_one(n: Nat): mul(n, 1) == n = mul_comm(n, 1).trans(mul_left_one(n));                             // after
```

**The pass is `43b8398ed9`** (2026-12-24), one commit with what the commands below write, and nothing else: 14,036 calls in 665 files. **On a branch** that doesn't have it yet:

```bash
git merge 43b8398ed9^                               # all that came before it. Solve conflicts as always
cargo build --release -p heather-k1-cli
scripts/equations --jobs 2 lib/std lib/native lib/x86        # or only the folders with changes
target/release/heather fmt --write lib/std lib/native lib/x86
git commit -am "h.symm and h.trans(g) in this branch"
git merge -X ours 43b8398ed9                        # your side has this already
git merge origin/claude/next
scripts/equations --jobs 2 lib/std lib/native lib/x86        # for calls that came from other branches
```

On `claude/costs`, with 12 files of its own in `lib/`, the first run took 7 minutes for the folders of those files, beside other work. The merge had no conflict, and what then differed from the pass was those 12 files. The last run ends at once if there is nothing to do.

Without the first step, git sees a conflict in each line that `claude/next` has changed since your last merge. `-X ours` is right only for this one commit. If it brings a call to a proof that your branch has rewritten, the check of `lib/` says so.

If a proof doesn't check after that merge, take the file as it was on your branch, with the old names, and run the script on it again: `git checkout YOUR_OLD_COMMIT -- FILE`. The short form that fits depends on what is around it. This happened once in 28 files, in `outline_right.hthr`. If the small kernel's test names a new proof, see `crates/k1-cli/tests/unfinished/README.md`: `h.trans(g)` can take more steps than `chain(h, g)`.

The library has to check before. A second run changes nothing, and a file that is half converted comes out as if it had been done at once. It writes the files only at the end, so a run that is cut off can simply start again.
All of `lib/` took 46 minutes with `--jobs 3` and about 6 GB of memory. A folder takes much less, so name the ones that your branch changed. It ends with a
check of everything together, and names what is still wrong.

It leaves out the files that declare the old names, because there a call can mean the file's own: `std/num/int.hthr`, `std/sys/machine/path.hthr`, `std/category/groupoid.hthr`, `std/core/loop.hthr` and some others still have 446 calls. They go with the declarations.

The old names stay declared until every branch is through. Then they go, with their uses without a call, such as `sym<A>` as an argument, those in `examples/`, `bench/` and the tests, and the private copies: `slot_chain`,
`back` and `backwards`.

A name that a namespace declares for itself stays, such as `Eutt::trans`. `same_sym` and `same_trans` are about the `≈` of fractions, and go with [[rat-by-its-instance]].

### Not in the pass

These change the terms, so the comparison has nothing to say about them, and each needs
someone who reads the result:

| From | To | How often | Who |
|---|---|---|---|
| `J(λ …, p, h)`, `j(sym(…), …)` | `rw(h); p` | 596 | the owner of the folder. The statements can still be compared |
| `radd(x, y)`, `iadd(a, b)`, … | `x + y` | 5140 | with `num`, which has to declare its operators for its own functions first |
| `add(m, n)`, `mul(m, n)`, `pow(2, n)` | `m + n`, `m * n`, `2 ^ n` | 3100 | the same |
| `K.one + K.one`, `half(e)`, `K.sum(n, f)`, `Bound(x, e)` | `2`, `e / 2`, `∑ i < n, f(i)`, `\|x\| <= e` | 0 now | done in `std/algebra` and `std/analysis`, the only users |
| `Deriv::add(hf, hg)` | `hf.add(hg)` | not counted | done in `std/analysis`; elsewhere with the folder |

## Which tool does what

1. **`scripts/respell`**, to be written from the script of the trial. It works on text,
   takes files or folders, and can be run twice. It is used once for `lib/`, once for each
   branch that is open, and then deleted, like `scripts/k1-migrate.py`. A rewrite inside
   the formatter would know more, but the formatter would keep code that is needed for one
   day, and the trial shows that the text is enough where the result is checked.
2. **`heather fmt --write`** afterwards, on the files that the script changed. What it
   writes doesn't change.
3. **`scripts/same-terms OLD.k1 NEW.k1`** compares two files from `heather wire`,
   declaration by declaration.
4. **The parser** refuses the old forms in the same commit. This is what shows that none is
   left, in `lib/`, `examples/`, the tests and the documents. It needs a message for each,
   with the new form in it, as in "write `λ x => …`". Goals and errors then print the new
   forms only.

## How to show that every file says the same

`heather wire FILE -o out.k1` writes the declarations of a file and of all it imports as
the kernels read them, after the elaborator and the tactics. There are no names, comments
or spellings in it. If the old and the new file give the same declarations, they say the
same and prove it in the same way.

The bytes are often equal, but not always: `Succ(m) =>` leaves a `(λ _ => Nat)(m)` in the
term where `m + 1 =>` leaves `Nat`. So `same-terms` first reduces each λ that is applied. It
exits with 1 if a statement or a definition differs, and only reports a proof that
differs.

For the pass: one comparison for each top file, which is `lib/std/*.hthr`,
`lib/k1/entry.hthr`, `lib/c0/entry.hthr` and those of `x86` and `native`. What is not
reached from one of them is compared by itself. All must say "0 say something else, 0 have
another proof". A file that doesn't is put back and changed by hand, or left out and named
in the commit.

Then, as always: all of `lib/` from an empty cache with `--deny-axioms`, and the full
suite. `library_round_trip` in `syntax-v2` checks that each file is still formatted.

## How long `lib/` is frozen

Before the freeze, without disturbing anyone, on a copy: write `scripts/respell`, run it
until all files parse and compare equal, prepare the refusals in the parser, and change the
examples, tests and documents that can be changed already. That is most of the work.

During the freeze:

| Step | Machine time, 4 cores |
|---|---|
| Merge `master`, run `respell` and `fmt` | 5 minutes |
| Check all of `lib/` from an empty cache | 5 to 10 |
| Compare the terms | 10 |
| The full suite | 15 |
| Put back or repair single files, and check again | 10 to 20 |

About an hour. If it takes more than three, stop: put back what is not finished, merge the
rest, and freeze only those folders again. The old spelling is then refused in a later
commit.

**Open branches.** Nobody has to wait with work, only with merging. A branch with changes
in `lib/` first merges the `master` from before the pass, runs `scripts/respell` and
`heather fmt --write` on the files that it changed, commits, and then merges the pass. Where
both changed a line they now made the same change. `scripts/drop-mk` did the same for
`MkThing`.

## Order

1. Steps 3 to 5 of the notation and `claude/no-silent-syntax` are on `master`, since each of
   them changes the parser.
2. `scripts/respell` on a branch of its own, tried on a copy.
3. The coordinator names a time, and the machine-code, optimizer, reader and object-file
   branches merge or say that they will bring their files along.
4. The freeze: one commit for the script's changes, a second one for files changed by hand,
   and a third one where the parser refuses the old forms. Reading the second is enough.
5. Folders are given out, with the table "Not in the pass" as the list of what is left.
