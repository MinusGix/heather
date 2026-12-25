# The spelling pass over `lib/`

The tool is ready, [`scripts/respell`](../../scripts/respell), and tried on a copy of all of `lib/`. It has not been run on `lib/` itself, apart from
`std/algebra` and `std/analysis`, which were done by hand. The decisions are in [the surface plan](surface-plan.md), and the issue is [[one-spelling-pass]].

It does the rewrites that don't change what is said, and compares the terms of each declaration by itself. Where one is another term, it leaves the place as it was. What takes judgement (`rw` in place of `J`, numerals, sums, powers) stays out and is done folder
by folder afterwards.

## How to run it

**Take be9144655 or later.** Before that, the script doesn't end on `GhashBlocks`, `MemchrAvx`, `Sha256Blocks` and `Sha256Rounds` in `x86/Thread/Programs`, because it compared equal parts of a term again and again.

Build the tools first. Don't build while the script runs, since it starts them again and again:

```bash
cargo build --release -p heather-k1-cli
cargo build --release -p heather-syntax-v2 --example respell
cargo build --release -p heather-k1-modules --example same_terms --example brackets
```

All files:

```bash
scripts/respell lib/std lib/k1 lib/native lib/x86
scripts/respell --root lib/c0 --without logic lib/c0     # it has an `And` of its own
scripts/respell --without bool lib/x86/Thread/SendAll.hthr
target/release/heather fmt --write lib/std lib/k1 lib/native lib/x86 lib/c0
```

The files of one branch, before it merges the pass:

```bash
FILES=$(git diff --name-only --diff-filter=d $(git merge-base HEAD COMMIT_BEFORE_THE_PASS) -- 'lib/*.hthr' ':!lib/c0')
scripts/respell $FILES && target/release/heather fmt --write $FILES
```

- It checks several files at once: `--jobs N`, and three quarters of the cores if nothing is said. Each takes about 1 GB of memory.
- `--without receivers,values` leaves rules out, and `--only-calls` stops after the rules for `()` and the dot.

- The library has to check before. Every file is checked as it would be then. Where a declaration has an error or is another term, the script finds the rule and the places that cause it, and leaves those as they were.
- A second run changes nothing. It works before `scripts/equations` or after it: on `std/data/list` and on `std/number` both orders gave the same files, byte for byte.
- A proof that takes more than twice as long without `generalizing`, and more than 50 ms, keeps it. The script lists these. The times are measured, so one near the limit can fall on the other side in another run.

## What it did to a copy

On `lib/` of d574007cd with `std/text`, on 4 cores, on 2026-12-25: `std`, `k1`, `native` and `x86` took 55 minutes, without `receivers`. 1598 of 1780 files change, in 20 rounds, and nothing has an error or is another term at the end. The first round takes half of the time, and its files are checked side by side.
Below is the trial before.

On `lib/` of b001d6708 without `std/text`, on 2 of 4 cores, with the full suite beside it:

| Part | Files changed | Time | What was left as it was |
|---|---|---|---|
| `std`, `k1`, `native`, `x86` | 1512 of 1653 | 43 minutes | 618 `generalizing`, 111 `Bool::and`, `or` and `not`, 23 `= true` and 15 others |
| `c0` | 25 of 25 | 21 seconds | 45 `generalizing` |

Everything checks afterwards, and no declaration of any file is another term. The script prints each place that it left, with the reason. Most reasons are "another term":

- **`Bool::and(a, b)`** in `x86` and `native`. `designation && := Logic::and;` in `x86/Init/Basic.hthr` links the sign to a class there, for modules that import it.
- **`= true`** between two values of a type that computes to `Bool`. Without it the term says `Bool`, and before it said the longer name of the type.
- `x86/Thread/SendAll.hthr` came out unchanged, because the proof that breaks isn't the one with the `&&`. With `--without bool` it works.

**The full test suite ran on that copy**, with the converted library in place of `lib/`: 1343 passed, 1 failed, 12 ignored. The one was `real_modules_elaborate_alike`, which reads five files with the parser in Heather that
the script had not left out. With these as they were, it passes, and all of `std` and `k1` check. The suite was not run again. So nothing else reads the text of `lib/`.

**The `()` of calls** came last, and was tried alone, with `--only-calls`, on `lib/` of 747776e17 with `std/text`: 471 files, 11 minutes on 2 cores, nothing left out, and no other term.
It works by itself, before or after the others.

| Rule | From | To | Places |
|---|---|---|---|
| `calls` | `r.nullable`, `buttons.size` | `r.nullable()`, `buttons.size()` | 799 |
| `calls` | `two_positive()`, `hf.neg()` | `two_positive`, `hf.neg` | 411 |
| `values` | `t: Scope()`, `BitVec::zero()` | `t: Scope`, `BitVec::zero` | 7351 |

The checker says which is which ([[parentheses-of-a-call]]). `values` is a rule of its own, since one could also want `fn zero()` in the declaration. Most of its places are types in `lib/native`.

**`receivers`** writes `a.signed_le(b)` for `BitVec::signed_le(a, b)`, for functions and not for theorems. It is the last rule, since `Bool::and(a, b)` is to become `a && b` first. The checker looks up what `x.f` would be, and only the same function counts. It stays as it was

- where `x` is a number, a `λ` or a tuple, or has a type that only `T::f` knows,
- where `T::f(x, …)` gives the changed `x` with its answer, since `x.f(…)` changes `x` itself. `T::f(&mut x, …)` does become `x.f(…)`.

**Ten files have a second reader.** The parser written in Heather (`lib/k1`) reads `std/core/logic`, `bool`, `option`, `pair` and `result`, `std/data/list/core` and `list`, `std/data/store/support`, and `k1/kernel/level` and `expr`, and
`crates/k1-corpus/tests/k1_in_k1.rs` compares what it finds. Each rule was tried alone on the five of `std/core`. The parser reads `=`, and none of the others that apply there. So the script leaves these files out, until that parser knows the forms ([[parser-in-heather-reads-the-notation]]).

## Which rewrites

How often each old form was in the library on 2026-12-24, before the script, counted in the text without comments. The
last column is what a first script of 90 lines left, without a parser.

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

**Three more** came in since. `Pair<A, B>` is `A × B` ([[product-type-sign]]). `f(x) = true` is `f(x)` where it is a claim. And `∀ i: ℕ, i < n → P` is `∀ i < n, P`, with `∃` alike. The script does all ten rows and these.

**And these came on 2026-12-24.** How often each is in the library without `std/text`:

| From | To | Rule | Places | Left as it was |
|---|---|---|---|---|
| `Cons(x, Cons(y, xs))`, `Nil` | `[x, y, ..xs]`, `[]` | `list` | 9401 | 4 |
| the same in patterns | `[x, y, ..xs]`, `[]` | `cons` | 8909 | 0 |
| `Bool::and(a, b)`, `Bool::or(a, b)`, `Bool::not(a)` | `a && b`, `a \|\| b`, `! a` | `bool` | 1920 | 111, and `SendAll` |
| `Nat` | `ℕ` | `nat` | 39121 | 1 |
| `iff_refl()`, `iff_sym(h)`, `iff_trans(h, k)` | `Iff::refl`, `h.symm`, `h.trans(k)` | `iff` | 56 | 3, the declarations themselves |

- `Bool::select(c, a, b)` stays. `if c { a } else { b }` is another term, although `Refl()` proves that they are equal.
- `Nil<A>`, where the type is written, stays too. `(a && b) = true` keeps its `= true`: a claim is `a ∧ b`, and that is another one.

Not in it: `mul(a, b)` on `ℕ` to `a * b`, `Rat` to `ℚ`, and `K.of_nat(n)` or `OfNat(n)` to `↑n`. For these one has to know what a name means at its place, so they go with the folders.

`Or<A, B>` with data in it stays as it is, since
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

1. **`scripts/respell`** drives `crates/syntax-v2/examples/respell.rs`, which reads a file with
   the parser and writes the new spelling into its text. It is used once for `lib/`, once for each
   branch that is open, and then deleted.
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

`scripts/respell` does the same comparison for each file that it changes, with `crates/k1-modules/examples/same_terms.rs`, and also counts a proof that differs. To check the script itself, one can compare all at once, as follows.

One comparison for each top file, which is `lib/std/*.hthr`,
`lib/k1/entry.hthr`, `lib/c0/entry.hthr` and those of `x86` and `native`. What is not
reached from one of them is compared by itself. All must say "0 say something else, 0 have
another proof". A file that doesn't is put back and changed by hand, or left out and named
in the commit.

Then, as always: all of `lib/` from an empty cache with `--deny-axioms`, and the full
suite. `library_round_trip` in `syntax-v2` checks that each file is still formatted.

## How long `lib/` is frozen

Before the freeze, without disturbing anyone, on a copy: prepare the refusals in the parser, and change the
examples, tests and documents that can be changed already. The script is done.

During the freeze:

| Step | Machine time, 4 cores |
|---|---|
| Merge `master`, run `respell` and `fmt` | 45 minutes |
| Check all of `lib/` from an empty cache | 5 to 10 |
| The full suite | 15 |
| Put back or repair single files, and check again | 10 to 20 |

About an hour and a half. If it takes more than three, stop: put back what is not finished, merge the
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
2. `scripts/respell` on a branch of its own, tried on a copy. Done.
3. The coordinator names a time, and the machine-code, optimizer, reader and object-file
   branches merge or say that they will bring their files along.
4. The freeze: one commit for the script's changes, a second one for files changed by hand,
   and a third one where the parser refuses the old forms. Reading the second is enough.
5. Folders are given out, with the table "Not in the pass" as the list of what is left.
