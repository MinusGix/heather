---
title: The reader takes a function that asks for memory and prints
status: closed
labels: [native,reader]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

`by read` makes `Asking(f)` for a function that asks for memory, such as `push` of a [RawVec](../lib/std/memory/vec/raw.hthr): its code computes `f`, or it comes to a `take` of more places than a word can count. It refuses a function that is also lent something from outside:

```heather
fn f(v: &mut RawVec<u64>, out: &mut Output) → u64 { v.push(1); out.send(b"x") }
```

`main` of every program with a `Vec` is one of these, so [last_first](../lib/native/examples/last_first.hthr) with `Vec` waits for it.

**Why it isn't the same with one more register.** If the program runs out of memory, what it has printed is a beginning of what `main` prints. The step that puts the memory in proves that from a run of the old program that comes to its end. If the old program asks for too much, it has no such run. So the reader has to say it: at that point, what was printed is a beginning of what `f` prints in the source.

**What is there.** `Arrives` in [read_or.hthr](../lib/native/read_or.hthr) has this in it already (`Runs_short::before`), and for a function that is lent nothing it is trivial. All theorems there take a claim `P` about the things from outside at the point where the code stops. [read_loud.hthr](../lib/native/read_loud.hthr) has the claim: for every way out, what each thing is at last (`Within`), that the rest only adds to it (`All_add`), and the theorem for loops.

**What it takes in the reader:**

1. Each destination carries what the things are at last, as a term of the source.
2. After `let x = first; rest`, where `first` may stop: a proof that `rest` only adds to what the things in `x` were asked. It is about the source alone, without words, since a list there can be longer than a word counts. `Thing::ask` adds one request, a `match` has both arms, and a loop keeps it from round to round (`Loop::rule`).
3. Code that can't stop keeps the theorems of read.hthr. Then only the few places after a `take` need 2.

**Done when** `last_first` with `RawVec` in the place of `RoomVec` is read as `Asking(main)`.

## Log

### 2026-12-25

Built as described: [stops.rs](../crates/elab-v2-arena/src/tactics/read/stops.rs) has the claims (1 and 3) and [later.rs](../crates/elab-v2-arena/src/tactics/read/later.rs) the walk through the source (2). `last_first` with `RawVec` is read, and it is one of ten of the fourteen programs of [through.hthr](../crates/k1-cli/tests/through.hthr) that are ([test](../crates/k1-cli/tests/through.rs)). The other four have a number in ℕ in a loop or a pair, which has nothing to do with this ([question 107](../docs/questions.md)).

Two things were different from the plan. A call can stand in the source twice, once opened and once by its name, so what is known of its things is known of the call and isn't a new variable. The first version had one there, and the proof in a retry loop ("a signal came, so there is one signal less") didn't fit any more. And `Result<RawVec, Error>` beside an output had to be held in registers, with an empty block for an error.
