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
        (O.text(out) ++ joined(map(left, shown)), (E.text(errors) ++ joined(map(left, complaint)), fine && all_bit(left, well)))
    }
}, λ name rest now => match now {
    (disk, out, errors, fine) => by ground(Files::found_eq(disk, Cons(name, rest)), joined, one_does(disk, name, out, errors), append_assoc)
}, names, (disk, (out, (errors, true))));
by ground(same, cat, append_nil, joined, Files::found_eq<D, R>(_, Nil))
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

[A sketch of the whole file](../docs/library/cat-after.hthr) has it in context.

## What to compare

- **`while … keeps hi <= n` in the program itself** ([[loop-invariant-in-source-k1]]). A fact that the program needs, for `xs[m]`, belongs there. A fact that only a theorem needs belongs to the theorem. Can both have the same words?
- **Rules for each loop,** as now, with better names and forwards. The least work.
- **Going through the program step by step,** as proofs about programs in Rocq and Lean do ("we are at this line, and this holds"). It scales to long functions, and says a lot that nobody wants to read.
- **What `Account` does for running times** ([lib/std/cost/native](../lib/std/cost/native/examples.hthr)): a value whose shape follows the code. It has the same trouble with names.
- A theorem that says the same as the function that it is about shouldn't need a proof with more ideas than that.

## The programs to try it on

`cat` (one loop, several things that change), `checksum` in [bench/programs/checksum](../bench/programs/checksum/checksum.hthr) (two loops, words), the union-find of [Kruskal](../bench/programs/kruskal/kruskal.hthr) (facts that the program needs too), and binary search (`while` with two variables).

## Done when

A design compares at least three ways on these four programs, with the whole proof each time, and says what the message is when a step fails. Then Minus chooses.
