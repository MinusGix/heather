# How Heather is tested

What runs, where the result of `master` comes from, and where to read it. CLAUDE.md §2
says which run fits which change.

The design from October 2026, whose sections issues and older documents cite by number,
is about the toolchain before 19 December 2026. Read it with
`git show legacy-final-2026-12:docs/infrastructure/testing-architecture-design.md`.
Its `--fast` and `--pr` runs, the choice of tests by what changed, and the published
images are gone.

## 1. The full run

`scripts/test` without arguments is the only complete one. In this order:

1. The tests of the scripts themselves.
2. The release build of `heather`, and `heather fmt --check lib`.
3. The check of the library, `lib/std`, `lib/native`, `lib/k1`, `lib/x86` and `lib/c0`,
   without axioms. The tests are built at the same time.
4. Clippy, where every warning is an error.
5. Every test binary, several at once as far as memory allows
   (`scripts/run-test-binaries`), and the doc tests.

`scripts/test --checks` stops after step 4. If a step before the tests fails, the run
ends there and says `== stopped at: … ==`. Otherwise it ends with
`== suite: N passed, M failed, K ignored ==`. Without that line, or with
`INCOMPLETE` in it, the suite did not finish, whatever passed before.

Clippy stops nothing. What it says stands above that last line, with
`== lints: passed ==` or `== lints: FAILED ==`, and a lint makes the run fail even if every
test passes. `scripts/test --lints` runs clippy and `scripts/issue check` alone, in a few seconds after an edit.
GitHub runs the same with the newest stable Rust, whose clippy often knows more. If yours is
older, a line says so and gives the command that uses GitHub's.

## 2. The check of `master`

Several branches can each pass and still fail together after they are merged. So the
full run is repeated on `master`.

`scripts/sentinel run` takes the newest commit of `master` into a checkout of its own,
`target/sentinel/checkout`, and runs `scripts/test` there. The build of an earlier run
stays, the cache of checked modules doesn't, so the library is always checked from
nothing. What you have changed in your own checkout plays no part.

For each failure that the previous record doesn't have, it then

1. runs that test alone. If it passes, the record says so, and nothing more is done:
   it depends on the load of the machine or on another test
2. runs it on the last commit that had a full run. If it fails there too, no commit is to
   blame: this machine differs from the one before
3. halves the commits of `master` between the two until it has the one that broke it. Only
   merges and commits made directly on `master` count, so the answer is a merged branch.
   A commit that doesn't build is passed over.

A lint is a failure like the others, and gets its commit too.

It exits with 0 if everything passed, 1 if something failed, 2 if the suite didn't finish
and 3 if it could not make or publish the record.

| Command | What it does |
| --- | --- |
| `scripts/sentinel run --local` | Fetches `master` and checks its newest commit. Publishes nothing |
| `scripts/sentinel run --local COMMIT` | The same for an older commit of `master` |
| `scripts/sentinel publish` | Publishes the last record made in this checkout |
| `scripts/sentinel run` | Fetches `master`, checks its newest commit and publishes the record |

## 3. The record

`target/sentinel/latest.json` names the commit, the date, the counts, every failure with the
command that repeats it, the commit that broke it, and the last commit where everything
passed. It is written before the suite, after it and after the search, so a run that is
cut off still says what it knew. `running` without an end means that the result is unknown.

Publishing adds one commit with that file to the branch `claude/sentinel-status` on
GitHub. It never overwrites the branch, and it refuses if a newer commit of `master`
already has a record there.

`scripts/master-status` fetches the published record and shows it, or the local one if that
is newer. `scripts/test` does so below every run, at most one fetch an hour, and says of
each test that failed whether it fails on `master` too:

```text
Failed here, and on master too: goals::prints_the_context
Failed here, but not on master at 5c5c183a8: tactics::omega_bounds
```

If the record is older than the failure you are looking at, run that one test on `master`
yourself. If it fails there, add it to [`master-failures.json`](master-failures.json) with the
full commit, the date in UTC, the number of failures and what you ran, and file an issue. The entry
is shown until the next full run of `master`.

## 4. GitHub

`.github/workflows/web.yml` does what `scripts/test` does
after a push to `master` or `claude/next`, unless it changed only `issues/` or `work/`.
Several machines share the work:

| Job | What it does |
| --- | --- |
| `library` | `scripts/test --library`: the scripts' own tests, and all of `lib/` from nothing. The others take over the checked modules |
| `lints` | `scripts/test --lints` |
| `small-kernel`, `programs`, `race`, `cli`, `rest` | `scripts/test --part PART`. `PARTS` in `scripts/run-test-binaries` says which file is where, and one that isn't named there is in `rest` |
| `result` | Prints the counts of all parts together and what failed |

`claude/next` is where finished branches are tested together before they go to `master`. A run that has started
ends, and of the pushes that come meanwhile the newest is next. It uses the newest stable
Rust, so a new lint can turn it red without a change here. It doesn't write the record of §3,
but `scripts/master-status` asks GitHub how the last run on `master` ended, and shows that too.

`.github/workflows/nightly.yml` has what takes too long for each push: the checker in Lean over all
of `std`, mistakes in the small kernel that a test has to notice (`scripts/kernel-mutants --kind chosen`),
and damaged declarations, other ones in each run (`scripts/kernel-damage`). It starts by hand, and at the
top of the file is what it needs to start each night. If a part fails on `master`, `scripts/master-status`
names it, and so does the end of every `scripts/test`.

## 5. Before a branch is merged

Two branches can each pass and only fail together: one has a new case of a type, the other
a `match` over that type, and git sees no conflict. `scripts/try-merge` merges what you have
committed into the newest `claude/next`, in the checkout of §2, and says what fails there:

| Command | What it tries |
| --- | --- |
| `scripts/try-merge` | Your commit, merged into `claude/next` |
| `scripts/try-merge claude/a claude/b` | These branches of GitHub, one after the other |
| `scripts/try-merge claude/a -- -p heather-k1-cli --test cli` | The same, with these tests |
| `scripts/try-merge --onto master` | Merged into `master` |

It runs `scripts/test --checks`, and then the tests that read all of `lib/` or the examples and
every test file that one of the two sides has changed since they parted. What fails runs again
without the branch, so it can say `It passes on claude/next alone`. It ends with
`== merge: nothing new fails ==` or with the number of new failures.

It leaves out `library.rs`, the small kernel's lists, which take several minutes. Those, and
everything else, are for the full run on your branch. The first run builds in the new
checkout, which takes some minutes and up to 20 GB. A later one builds and checks what differs.
