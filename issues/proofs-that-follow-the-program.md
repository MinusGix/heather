---
title: A proof about a program should read along the program
status: open
labels: [proofs, tactics, design, ergonomics, ask-minus]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-proof-modularity]
---

Minus, 2026-12-24, about [cat.hthr](../examples/world/cat.hthr):

> The bodies of the proofs should be more... hmm... programmatic. [...] like `let same = Loop::Each_same(...)` is verbose and opaque. Then the `by ground(...)` too. Ideally we'd in some sense be unwrapping logically in a way that you could just naturally read.

> needing this much for a simpler logic is troublesome.

## What it looks like today

`cat` is one loop. Its theorem says that the output grows by the texts of the files, the errors by the complaints, and that the answer is whether all went well. The idea of the proof is one sentence: *each round does this for one file*. This is the proof:

```heather
let same := Loop::each_same(cat::loop<R, D, O, E>, Refl(), λ names now => match now {
    (disk, out, errors, fine) => {
        let left := (Files::found(disk, names)).fst;
        (O.text(out) ++ (map(left, shown)).flatten, (E.text(errors) ++ (map(left, complaint)).flatten, fine && all_bit(left, well)))
    }
}, λ name rest now => match now {
    (disk, out, errors, fine) => by ground(Files::found_eq(disk, Cons(name, rest)), List::flatten, one_does(disk, name, out, errors), append_assoc)
}, names, (disk, (out, (errors, true))));
by ground(same, cat, append_nil, List::flatten, Files::found_eq<D, R>(_, Nil))
```

Four things make it hard to read:

1. **The loop is a value with a name that nobody wrote,** `cat::loop`, and its state is a tuple in an order that one has to know.
2. **What stays true is said backwards.** `each_same` wants something that doesn't change from round to round: what was written, *with what the names that are left will add*. A person says it forwards: after these files, this was written.
3. **The proof repeats what the program does,** such as `(disk, (out, (errors, true)))`, the state at the start.
4. **`by ground(…)` is a list of names.** It says what was used and not what for.

## One way it could read

The proof goes along the program. Each loop has a place, with the names of the source:

```heather
{
    follow cat {
        for name in names, done {
            keeps
                out.text = was.out ++ done.flat_map(λ file => file.text)
                ∧ errors.text = was.errors ++ done.flat_map(complaint)
                ∧ fine = done.all(λ file => file.trouble = None);

            by print_file_does(disk, name, out)
        }
    }
}
```

- `follow cat` opens `cat`. What has no loop is computed, as `ground` does now.
- `for name in names, done` is the loop of the source. `done` is what it has been through, and `disk`, `out`, `errors` and `fine` are its variables.
- `keeps` is what is true before each round and at the end. At the start it is shown with `done = []`, and at the end `done` is `names`. If it is what the theorem says about `done` in place of `names`, it could be left out.
- What follows proves one round, with the test of the loop and of each `if` as hypotheses.

If a step can't be shown, the message says which one, in the words of the source: "after the round for `name`, nothing shows that `errors.text = …`".

## Not a second language

Minus, 2026-12-24, about the block above:

> `follow` is an intriguing idea, but I think does need more sketching of how it works, what it lets us write sanely, how we nicely do proper proof programming with it, and so on. Like, we could make `follow` a tactic for transforming the goal from the unfolded `cat` definition with then other tactics or theorems for "transfer property across loop" or "accumulate properties across loop" etc. To avoid making a secondary DSL

So the block with `for` and `keeps` is out, and the same comes from three ordinary things:

1. **`follow cat;` is one step.** It puts the text of `cat` in the place of the call in the goal, and computes what can be computed. What is left is a goal about its loop, with the names of the source.
2. **Theorems carry facts through a loop,** and are used with `apply` like any other. They ask for their parts by name:

   | | Says | Asks for |
   | --- | --- | --- |
   | `Loop::keeps(I)` | what is true before each round is true at the end | `?start`, `?round` |
   | `Loop::adds(f)` | if a round for `x` adds `f(x)`, the loop adds `xs.flat_map(f)` | `?round` |
   | `Loop::finds(p)` | the loop stops at the first `x` with `p(x)`, or there is none | `?round` |

   One can write such a theorem oneself, for a kind of loop that isn't in the list.
3. **What is left is a goal about one round,** for any tactic.

```heather
{
    follow cat;
    apply Loop::keeps(λ done now =>
        now.out.text = was.out ++ (disk.reads(done)).flat_map(text)
        ∧ now.errors.text = was.errors ++ (disk.reads(done)).flat_map(complaint)
        ∧ now.disk = disk.after(done));
    ?start := by ground();
    ?round := λ name done now => by ground(print_file_does(now.disk, name, now.out));
}
```

`apply` with named goals works today, and [checksum](../bench/programs/checksum/checksum.hthr) is proved with it. What is missing:

- **The state of a loop has names.** `now.out`, and not the second part of a pair of pairs. If the elaborator makes a loop's state a [tuple with names](tuples-with-names.md), taken from the source, goals say it this way by themselves.
- **`done`.** The rules today speak of the names that are *left*. Forwards one speaks of those that are done, which needs `reads(done ++ [name])` in terms of `reads(done)`, once for each such function.
- `follow` itself, as [a typed function](../docs/metaprogramming/tactics-in-heather-design.md) like other tactics.

[The sketch of the whole file](../docs/library/cat-after.hthr) leaves its proofs open until this is designed.

## The design

[Proofs that follow the program](../docs/tactics/proofs-that-follow-the-program-design.md), 2026-12-24: four ways on the four programs, what goals and messages look like, what to build in which order, and questions 421 to 427.
All four proofs exist, written by hand in this shape and checked: [examples/loops-sketch](../examples/loops-sketch/loops.hthr). They needed no new language, and show which five gaps make them noisy.
The theorem that covers `cat`, where a file depends on the disk after the files before it, is `Loop::reads`.

### What is there

- **The theorems** ([loop.hthr](../lib/std/loop.hthr)): `Loop::keeps` is one theorem for every loop, `Loop::reads` is the one for `cat`. The four programs, [the first steps](../examples/first-steps/loops.hthr) and the [proof guide](../docs/proof-guide.md) use them.
- **Goals and `apply`** (2026-12-24): a goal says what the instance says ([[goal-is-a-field-of-a-known-instance]]), and `apply` takes from the goal what a loop starts with and what is wanted of its result ([[apply-finds-what-the-goal-says-about-a-value]]). So [`checksum`](../examples/loops-sketch/checksum.hthr) reads as in the design, with `now.totals` for the state since the tuples with names.
- **`if less: _`** takes the next test from the goal ([[rules-for-an-if-that-uses-its-test]]). With it, [a plain binary search](../examples/loops-sketch/plain_search.hthr) has a proof whose round is one line.
- **Next** is `ground` with a function that stays closed, and then the new proof for `cat_does`. After that `follow`.

## What to compare

- The three things above, and how far one gets with them alone.
- **`while … keeps hi <= n` in the program itself** ([[loop-invariant-in-source-k1]]). A fact that the program needs, for `xs[m]`, belongs there. A fact that only a theorem needs belongs to the theorem. Can both have the same words?
- **Rules for each loop,** as now, with better names and forwards. The least work.
- **Going through the program step by step,** as proofs about programs in Rocq and Lean do ("we are at this line, and this holds"). It scales to long functions, and says a lot that nobody wants to read.
- **What `Account` does for running times** ([lib/std/cost/native](../lib/std/cost/native/examples.hthr)): a value whose shape follows the code. It has the same trouble with names.
- A theorem that says the same as the function that it is about shouldn't need a proof with more ideas than that.

## The programs to try it on

`cat` (one loop, several things that change), `checksum` in [bench/programs/checksum](../bench/programs/checksum/checksum.hthr) (two loops, words), the union-find of [Kruskal](../bench/programs/kruskal/kruskal.hthr) (facts that the program needs too), and binary search (`while` with two variables).

## Done when

A design compares at least three ways on these four programs, with the whole proof each time, and says what the message is when a step fails. Then Minus chooses.
