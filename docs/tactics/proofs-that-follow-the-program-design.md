# Proofs that follow the program

A design, 2026-12-24, for [this issue](../../issues/proofs-that-follow-the-program.md). **Agreed the same day, and being built.** [Section 10](#10-questions) has the answers.

Minus, about the proof of [`cat`](../../examples/world/cat.hthr): "Ideally we'd in some sense be unwrapping logically in a way that you could just naturally read." And about a block with its own words for loops:
"we could make `follow` a tactic for transforming the goal from the unfolded `cat` definition with then other tactics or theorems for 'transfer property across loop' or 'accumulate properties across loop' etc. To avoid making a secondary DSL".

Code here is marked. **Checked** code is in [`examples/loops-sketch`](../../examples/loops-sketch/loops.hthr), which the tests check without axioms. A **sketch** is how it could look, and no program has read it.

## 1. In short

- **`follow f;` is one step.** It opens `f` in the goal up to its first loop. `rw(f)` does most of that today. What it lacks is the names of the variables.
- **Ordinary theorems carry facts through the loop.** Four are written and checked, forwards: what is true before each round is true at the end.
- **What is left is a goal about one round,** for any tactic.
- **All four programs have a checked proof in this shape,** with today's Heather: `cat`, `checksum`, binary search and the walk of union-find. The proofs follow the program. The noise that is left comes from a few gaps, and only one of them is about `follow`.
- **I recommend this way.** The most useful piece to build first is not `follow` but an `apply` that sees by itself what the goal says about the end of the loop.

## 2. `follow`

### What it does

`follow cat;` replaces the call of `cat` in the goal by its text, computes what can be computed, and stops at the first loop, or at the first `if` or `match` on something unknown. Calls of other functions stay closed.

In the words of [the design for tactics](../metaprogramming/tactics-in-heather-design.md#10-what-minus-said-and-what-follows) it is a *step*: `follow cat; rest` is `rest`, moved along the equation of `cat`. Nothing is searched, and there is nothing to prove about it.

### What a goal looks like after it

This is the goal of `cat_does`, printed by today's `rw(cat)`. The other two parts of it are left out:

```
goal: O.text(Loop::run(cat::loop<R, D, O, E>, (names, (disk, (out, (errors, true))))).snd.fst) == O.text(out) ++ (map(…, shown)).flatten ∧ …
```

It is all there: the loop, where it starts, and what the goal wants of its end. One can't read it, since `.snd.fst` is `out`, and `cat::loop` is a name that nobody wrote. After `follow` (sketch):

```
goal: now.out.text = out.text ++ (map(files, shown)).flatten ∧ now.errors.text = … ∧ now.fine = all_bit(files, well)
where now is the end of
    for name in names                    // cat.hthr:44
    from (disk: disk, out: out, errors: errors, fine: true)
```

And `while` in binary search:

```
today:  Found(xs, c, n.toNat(), Loop::run(lower_bound::loop(xs, c, n, fits), (0, n)).fst.toNat())

after:  goal: Found(xs, c, n.toNat(), now.lo.toNat())
        where now is the end of
            while lo < hi && hi <= n     // search.hthr:16
            from (lo: 0, hi: n)
```

A round shows it even more. This is one of four goals in `cat`, and it says "the output grows by what this file has":

```
today:  O.text((if !one<R>(now.fst, name, now.snd.fst, now.snd.snd.fst).fst { (one<R>(now.fst, name, now.snd.fst,
        now.snd.snd.fst).snd.fst, (one<R>(now.fst, name, now.snd.fst, now.snd.snd.fst).snd.snd.fst, (…, false))) }
        else { (…, now.snd.snd.snd) }).snd.fst) == O.text(now.snd.fst) ++ shown(reads<R>(now.fst, name).fst)

after:  goal: then.out.text = now.out.text ++ shown(reads(now.disk, name).fst)
        where then is what one(now.disk, name, now.out, now.errors) leaves
```

So **the names need two things**: a [tuple with names](../../issues/tuples-with-names.md) as the state of a loop, and a way to print a value that occurs often once, under `where`. The elaborator knows the names already, and drops them.

### A function that calls another

`cat` calls `one` for each file, and `one_does` says what `one` does. Nobody wants to see the inside of `one` again.

- `follow cat` doesn't open `one`. In the goal of a round it is a call.
- The theorem is used by its name: `by ground(one_does)`. It should fit itself to the call in the goal.

Today one has to write `one_does(disk, name, out_now, errors_now)`. Without the arguments, `ground` first *opens* `one`, and then finds no call that the theorem could be about. The rule that I'd want: **a function with a theorem in the list stays closed** ([question 425](#10-questions)).
It also keeps proofs of large programs small: each function is opened once, in the proof of its own theorem.

### An `if`

`if on: xs[m] < c { … } else { … }` in a proof takes the program's step already, when the test is the program's. In a loop that fails for two reasons:

- After a round, the state is a pair `((if …).fst, (if …).snd)`, with the program's `if` in it once for each variable. The step doesn't look there. [The issue](../../issues/rules-for-an-if-that-uses-its-test.md) has three lines that show it.
- `xs[m]` contains a proof that `m` is in range. The one in the program was found from the facts there, and the one in the proof from others. The kernel doesn't take them for the same.

The step can't repair the second by itself, and I take a rule from it: **a proof must never have to repeat an expression of the program that has such a proof in it.** So the test comes from the goal: `if on: _ { … } else { … }` is about the next test in it ([question 424](#10-questions)).

## 3. The theorems

**Built**, in [`lib/std/loop.hthr`](../../lib/std/loop.hthr). One theorem is for all loops:

```heather
apply Loop::keeps(length::loop, λ done out => out = len(done));
```

It takes the loop and what a round keeps. The state before the first round and what one wants of the result come from the goal (piece 2). Without `apply` one writes them: `Loop::keeps(length::loop, λ done out => …, (xs, 0), Q = λ out => out = len(xs), round = …)`. The loop decides what the claim is about, and what there is to prove. For `for x in xs` that is

```heather
start: Keeps([], s)
round: ∀ done: List<A>, ∀ x: A, ∀ now: S, Keeps(done, now) → Keeps(done ++ [x], body(x, now))
end:   ∀ now: S, Keeps(xs, now) → Q(now)
```

where `done` is what the loop has been through. For `for i in n` the claim gets the number of the round in its place, also if `n` is a word. For `while` it only gets the state, `round` also gets the test, and `end` that the test fails.

- **How one name can do for all.** `Loop::Kind` is a class of loops, and its instance for `Loop::each(body)` says what `Claim`, `Start`, `Round` and `End` are there. A new kind of loop gets one instance, and no new theorem for users to learn. Nobody writes `same = Refl()` or a name such as `whole` any more, since the instance has the parts of the loop.
- **Why `end` goes on to `Q`,** and doesn't stop at `Keeps(xs, …)`. So the theorem always ends in `Q(Loop::run(l, s))`, for a `while` too, whose test must have failed. That is the form in which `apply` finds `Q` in the goal.
- **What is trivial needs no word.** `by ground` tries `start` and `end` if they are left out.
- **What it took.** A goal showed as `Pair<List<ℕ>, ℕ>.Round(λ done out => …)`, and `omega` stumbled over it. Now [a goal says what the instance says](../../issues/goal-is-a-field-of-a-known-instance.md) (piece 1b).

### If a round depends on the rounds before

What a file gives in `cat` depends on the disk, and each file that is opened leaves another disk. "A round adds `f(name)`" is false then, and with `Loop::keeps` one needs a lemma about `found(disk, done ++ [name])` for each function like `found`. I wrote it that way first, and it is no pleasure.

What covers it is one function, which goes through a list while something changes:

```heather
fn List::through<A, B, D>(xs: List<A>, world: D, step: D → A → Pair<B, D>) → Pair<List<B>, D>

let (files, after) := names.through(disk, reads);          // each file, read from the disk that the ones before it left
```

And the theorem speaks of what was *read*, and no longer of the names:

```heather
theorem Loop::reads(l, world: S → D, step: D → A → Pair<B, D>, Keeps: List<B> → S → Sort, xs, s, Q,
    start: Keeps([], s),
    round: ∀ read: List<B>, ∀ x: A, ∀ now: S, Keeps(read, now) → {
        let (b, after) := step(world(now), x);
        let then := body(x, now);
        world(then) = after ∧ Keeps(read ++ [b], then)
    },
    end: ∀ now: S, {
        let (read, after) := xs.through(world(s), step);
        world(now) = after → Keeps(read, now) → Q(now)
    }
): Q(Loop::run(l, (xs, s)))
```

In words: *`world` is the disk among the variables. If each round reads one thing from it with `step`, then what is true of the things read so far is true at the end of all of them.* No lemma about `done ++ [name]` is left, only the laws of `map` and `++`.

For something that only grows, `Kept::adds` (section 7) has a round without `so_far`: `seen(then) = seen(now) ++ adds(b)`. For `cat` this is word for word what `one_does` says. `each_adds` in [`std::world::text`](../../lib/std/world/text.hthr) does this for what doesn't depend on the rounds before.

### What a loop doesn't change

Often one also wants to know that something is as before. [No word is needed for it](../../issues/theorems-say-what-changes.md), at a loop as little as in a theorem:

- **What the loop never assigns** needs nothing. It isn't part of the state, so it is the same in the goal before and after. `n` and `x` in the walk of union-find are such.
- **What it assigns only in some rounds** needs a sentence, because it depends on what happened. In `cat`, `errors` stays as it was *if all went well*. That is one more thing that the loop keeps (checked, `cat_is_quiet`):

```heather
Loop::keeps(cat::loop<R, D, O, E>, λ _ now => now.fine = true → now.errors = errors, …, round = …)
// with names:  apply Loop::keeps(λ _ now => now.fine → now.errors = errors);
```

It says more than `cat_tells`, which speaks about the *text* of `errors`: two values with the same text needn't be the same. Most callers only need the text.

### `Loop::finds`

It has no loop yet that it could be about. `return` inside of a loop is refused today ("use a block tail expression instead of return"), and so the new `cat`, which leaves the loop with `?`, can't be written either. Underneath it is prepared: a round can end the loop with a result (`Pass::Done`),
and `Loop::rule` asks for what is true of it. When `return` works, `keeps` gets one more part: `?left`, a goal for each way to leave the loop early. I expect `finds` to be a small theorem on top of that.

## 4. Four ways, on four programs

### Way A: `follow`, and theorems about loops

**Sketch.** It needs the pieces of [section 6](#6-what-to-build-in-this-order). `follow` and `?end` are new, `?start` and `?round` are named goals as today.

`cat`. What is seen, and what one file adds to it:

```heather
{
    follow cat;
    apply Loop::reads(reads, λ files now =>
        now.out.text = out.text ++ files.flat_map(shown)
        ∧ now.errors.text = errors.text ++ files.flat_map(complaint)
        ∧ now.fine = files.all(well));
    ?start := by ground();
    ?round := λ files name now so_far => by ground(so_far, one_does);
}
```

`checksum`. Two loops, in the order of the program:

```heather
{
    let all := ∑ x ∈ xs, x;
    let left := λ(i: u64) => ∑ x ∈ drop(xs, i.toNat()), x;      // the sum of what comes from a place on
    follow checksum;

    // sixteen at a time
    apply Loop::keeps(λ now => now.totals.sum() + left(now.i) = all);
    ?start := Lanes::sum_start();
    ?round := λ now more so_far => Lanes::sum_next(so_far);
    ?end := λ now over so_far => {
        // one at a time
        apply Loop::keeps(λ now => now.total + left(now.i) = all);
        ?start := so_far;
        ?round := λ now more so_far => List::sum_next(so_far);
        ?end := λ now over so_far => List::sum_end(so_far);
    };
}
```

Binary search. `Between` says that all numbers below `lo` are smaller than `c`, and none from `hi` on:

```heather
{
    follow lower_bound;
    apply Loop::keeps(λ now => Between(xs, c, n, now.lo, now.hi));
    ?start := Between::all(xs, c, n);
    ?round := λ now more so_far => {
        let (lo, hi) := now;
        let m := lo + (hi - lo) / 2;
        if less: _ {
            so_far.after(sorted, fits, m, by omega, less)
        } else {
            so_far.before(sorted, fits, m, by omega, by omega, less)
        }
    };
    ?end := λ now over so_far => so_far.found(over);
}
```

The line `let m := …` is in the program too. It can be repeated, since it has no proof in it, but it would be nicer if the round came with the names of the program's own `let`s.

Union-find. `Walk` says that the walk is still below the same top, and that the steps that are allowed are enough:

```heather
{
    follow root;
    apply Loop::keeps(λ now => Walk(n, top, depth, x, now.parents, now.at, now.left));
    ?start := Walk::begins(leads, inside);
    ?round := λ now more walk => if on: _ { walk.climbs(more, on) } else { walk.stays(on) };
    ?end := λ now over walk => walk.ends(over);
}
```

| | |
| --- | --- |
| **One reads** | What the loop keeps, then why. Each loop is one `apply`, and what follows the loop is in its `?end` |
| **If a step fails** | The message of the tactic that fails, in the goal of that round. [Section 5](#5-what-the-messages-say) has real ones |
| **Underneath** | A call of a theorem. `follow` adds one step along an equation. The kernel sees the same term as today |
| **It costs** | Five small pieces, four of which other proofs want too |

### Way B: today's Heather, forwards

**Checked.** The same proofs, without anything new. This is the one for `cat`, whole:

```heather
{
    apply Loop::reads(cat::loop<R, D, O, E>, Refl(), λ now => now.fst, reads<R, D>, λ files now => match now {
        (_, out_now, errors_now, fine) => out_now.text = out.text ++ (map(files, shown)).flatten ∧ errors_now.text = errors.text ++ (map(files, complaint)).flatten ∧ fine = all_bit(files, well)
    }, names, (disk, (out, (errors, true))));
    ?start := ⟨flip(append_nil(O.text(out))), flip(append_nil(E.text(errors))), Refl()⟩;
    ?round := λ files name now so_far => match now {
        (disk, out_now, errors_now, fine) => {
            let ⟨shows, says, fine_is⟩ := so_far;
            rw(map_append, map_append, List::flatten_append, List::flatten_append, all_bit_append, -append_assoc(O.text(out), _, _), -append_assoc(E.text(errors), _, _), -shows, -says, -fine_is);
            by ground(one_does(disk, name, out_now, errors_now), reads, append_nil, List::flatten, all_bit)
        }
    };
    ?end := λ now _ all => all;
}
```

The others are whole in [checksum.hthr](../../examples/loops-sketch/checksum.hthr) (14 lines with its statement), [search.hthr](../../examples/loops-sketch/search.hthr) (14) and [root.hthr](../../examples/loops-sketch/root.hthr) (13). They are nearly way A now: the state has names, `apply` reads the goal, and `if less: _` takes the test from it. Only `follow` is `rw(checksum)`. [plain_search.hthr](../../examples/loops-sketch/plain_search.hthr) is a binary search for any order, written as plainly as one can, and its proof has 12 lines.

- `checksum` shows what the direction does. The proof before it began with the *second* loop, because the first had to say what the second will do with its result. Forwards, the first fact is called `by_sixteen`, and the second loop starts with it. [`checksum_by_hand` in the race](../../bench/programs/checksum_by_hand/checksum_by_hand.hthr) has this proof now.
- It also shows what the *facts* do. Minus about the older proof: "The proof feels overly complex and indirect, should take some lessons from the cat code. the `let laws: CommMonoid` ... why does that have to be defined at all, etc. Wonky." The laws, `flip`, `chain` and `rw(next)` were there because the library's facts were equations about `left`. Now they say what a round needs: [`sum_start`, `sum_next` and `sum_end`](../../lib/std/data/list/sum_loop.hthr) take `so_far` and give the same claim after the round. So **a fact for a loop should have the form of its `start`, `round` or `end`**, and the arithmetic in it (`next = i + 1`) should be a default.
- `cat` got a little *longer* than [it is today](../../examples/world/cat.hthr): 11 lines for 10, and 829 characters for 625. It says forwards what it does, but the state is written as a tuple three times, and the laws of `++` are called by name.
  So the direction alone doesn't answer Minus. The names and the way in which `one_does` is used do.
- In the two others, the `if` had to be a theorem that is told what to prove, and its test came back as `leb(Succ(…), …) = true`. Five lemmas were there only for that. `if less: _` took their place.
- **A proof that a statement mentions is left to it.** `Between::after` says something about `xs[m]`, with the proof `here` that `m` is in range. If the call gives that proof, it is another one than the program's, and `less` doesn't fit. As `{ here: … }`, `less` tells which it is.

| | |
| --- | --- |
| **One reads** | The same story as in A, with positions in place of names |
| **If a step fails** | The right line, and a state that one has to decode |
| **Underneath** | As in A |
| **It costs** | Nothing in the checker. The theorems are in `lib/std/loop.hthr`, and what adds up over `++` gets its lemma |

### Way C: everything in the program

**Sketch**, as in Dafny or Verus. The program says what it keeps and what it gives, and the theorem falls out:

```heather
fn lower_bound(xs: List<u32>, c: u32, n: u64, fits: n.toNat() <= len(xs), sorted: Sorted(xs)) → (found: u64, is: Found(xs, c, n, found)) {
    let mut lo = 0;
    let mut hi = n;
    while lo < hi keeps so_far: Between(xs, c, n, lo, hi) {
        let m = lo + (hi - lo) / 2;
        if less: xs[m] < c {
            lo := m + 1;
            keeps so_far.after(sorted, fits, m, by omega, less);
        } else {
            hi := m;
            keeps so_far.before(sorted, fits, m, by omega, by omega, less);
        }
    }
    (lo, so_far.found(by omega))
}

fn checksum(xs: List<u32>) → (total: u32, is: total = sum(xs)) {
    let n: u64 = BitVec::ofNat(len(xs));                         // needs len(xs) < 2^64 now, for a program that never did
    let mut totals: Lanes<u32, 16> = Lanes::all(16, 0);
    let mut i: u64 = 0;
    while i.toNat() + 16 <= n.toNat() keeps so_far: totals.sum() + left(xs, i.toNat()) = sum(xs) {
        totals := Lanes::both(+, totals, Lanes::load(xs, i.toNat(), 16, by omega));
        i := i + 16;
        keeps by ground(so_far, take_lanes);
    }
    let mut total = totals.sum();
    while i < n keeps so_far: total + left(xs, i.toNat()) = sum(xs) {
        total := total + xs[i];
        i := i + 1;
        keeps by ground(so_far, take_one);
    }
    (total, by ground(so_far, none_left))
}

fn cat<…>(disk: &mut D, names: List<Text>, out: &mut O, errors: &mut E) → (fine: Bool, does: Cat(was, names, out, errors, fine)) {
    ghost let was := (disk: disk, out: out.text, errors: errors.text);
    ghost let mut files: List<Reading> := [];
    let mut fine := true;
    for name in names, done keeps so_far:
        (files, disk) = done.through(was.disk, reads)
        ∧ out.text = was.out ++ files.flat_map(shown)
        ∧ errors.text = was.errors ++ files.flat_map(complaint)
        ∧ fine = files.all(well)
    {
        ghost files.push((reads(disk, name)).fst);
        if ! one(&mut disk, name, &mut out, &mut errors) { fine := false; }
        keeps by ground(so_far, one_does, List::through);
    }
    (fine, so_far)
}

fn root(k: ℕ, parents: &mut Buffer(u32, k), n, x: u64, ghost top, depth: ℕ → ℕ, leads: Roots(n, up(parents), top, depth), inside: x < n) → (at: u64, is: at = top(x) ∧ Roots(n, up(parents), top, depth)) {
    let mut at = x;
    while next := parents[at].resize(64); next != at keeps walk: Walk(n, top, depth, x, parents, at) decreases depth(at) {
        parents[at] := parents[next];
        at := next;
        keeps walk.climbs(…);
    }
    (at, walk.ends(…))
}
```

| | |
| --- | --- |
| **One reads** | One text. For `root` this is the best of all ways: the counter `left` and the test `at < n` go away, since the facts are there when the program needs them |
| **If a step fails** | "`keeps` isn't true after this round", at the line in the program |
| **Underneath** | The state gets a proof, which isn't there at run time. The result is a pair with a proof |
| **It costs** | `ghost` values, `keeps`, results with a proof, and a reader of native code that leaves out all three. The largest of the four |

What speaks against it as the only way: a program can have *several* theorems, and here it has one, chosen when it was written. `cat` gets two in [its new version](../library/cat-after.hthr): one for when all is well, and one for what each answer means. `checksum` would ask each caller for `len(xs) < 2^64`, which only the theorem needs.
And whoever reads the program reads its proof too.

### Way D: from line to line

**Sketch**, as in Iris, VST or Lean's `mvcgen`. The proof is at a line of the program, and a step goes to the next. One theorem about `Shows(code, Q)` for each form of code, and a tactic that uses the one that fits:

```heather
{
    steps lower_bound;
    // at `while`: lo = 0, hi = n
    while_ (λ (lo, hi) => Between(xs, c, n, lo, hi));
    ?start := …;
    { let_ m; if_ less; { set_ lo; close so_far.after(…) } { set_ hi; close so_far.before(…) } }
    // after `while`
    close so_far.found(…);
}
```

I didn't write the other three out. They look alike, with a step for each line, and that is the finding: **it says a lot that the program has said.** It earns its place where the state is *not* a value: memory that is shared, pointers, several threads.
There one needs a logic with its own rules anyway. For functions like these four, `follow` computes all the lines between two loops in one go. [`Account`](../../lib/std/cost/native/loops.hthr), the way in which running times are proved, has the same shape and the same trouble with names.

### Side by side

| | A: `follow` | B: today, forwards | C: in the program | D: line by line |
| --- | --- | --- | --- | --- |
| The proof has | the ideas | the ideas, and tuples | the ideas, inside of the program | the ideas, and the lines |
| Several theorems about one program | yes | yes | no | yes |
| Facts that the *program* needs (`xs[m]`) | no | no | **yes** | no |
| New words | `follow`, `if on: _` | none | `keeps`, `ghost` | one for each form of code |
| A new kind of loop | a new theorem | a new theorem | the language | a new theorem and a new step |
| Fits "a tactic is a typed function" | yes | yes | it isn't a tactic | yes, with a type for code in the middle |

The block `follow cat { for name in names, done { keeps …; } }` from the issue read well and is out, since it was a language of its own. Way A has all that it had, except that `done` and `now` are ordinary parameters.

## 5. What the messages say

Three mistakes in the checked proofs, and what today's Heather says. They are better than I thought.

**A round doesn't keep what I claim.** I forgot in `cat` that `errors` grows, and wrote `errors_now.text = errors.text`:

```
cat.hthr:127:13: error: ground: can't prove `E.text(complain(errors_now, name, ?191)) == E.text(errors)`
```

This is exactly the reason, followed by 25 lines of facts. In way A it would say where it comes from:

```
cat.hthr:127: the round for `name` doesn't keep `now.errors.text = errors.text`:
    can't prove `(complain(now.errors, name, why)).text = errors.text`
    where one(now.disk, name, now.out, now.errors) went wrong with `why`
```

**The wrong half in binary search.** The right line, and the right reason: what is expected is that the number at `m` is smaller, and what is found is that it isn't. It is written so:

```
expected: leb(Succ(xs[now.fst + (now.snd - now.fst) / 2].toNat()), c.toNat()) == true
   found: leb(Succ(xs[now.fst + (now.snd - now.fst) / 2].toNat()), c.toNat()) == false
```

**The start of the second loop in `checksum`.** The right place, and a goal of 400 characters, in which the run of the first loop occurs four times.

So **messages need no work of their own.** A named goal says which part failed, and names for the state repair the rest. There is one exception: if the hidden parts of a theorem don't fit, the error is at the statement of the whole proof ("type mismatch", and not where). That cost me the most time.

## 6. What to build, in this order

Each is useful without the ones after it.

| | Piece | What it does | Touches |
| --- | --- | --- | --- |
| 1 | **The theorems.** Built | `Loop::keeps` for every loop, `Loop::reads` and `List::through`, in [`lib/std/loop.hthr`](../../lib/std/loop.hthr). New proofs go forwards | the library |
| 1b | **A goal says what an instance says,** and not `….Round(…)`. Built. [Issue](../../issues/goal-is-a-field-of-a-known-instance.md) | goals of `Loop::keeps`, and of every class that has a claim as a field. Those with a sign, such as `x ≈ y`, stay | `calls.rs`, `goals.rs` |
| 2 | **`apply` sees what the goal says about a value.** Built. If a theorem ends in `Q(t)`, and `Q` is one of its parameters, `apply` takes `Q` from the goal by looking for `t` in it | `?end`, for loops and for every induction theorem. The start of the loop comes from the goal too. [Issue](../../issues/apply-finds-what-the-goal-says-about-a-value.md) | `goals.rs` |
| 2b | **`apply` for a goal with an arrow.** Built. [Issue](../../issues/apply-leaves-no-goals-if-the-goal-has-an-arrow.md) | claims such as `now.fine → …` | `goals.rs` |
| 3 | **The next test in the goal,** `if on: _`, also in the parts of a pair. Built. The goal has the names of the facts where the program has its own proofs of them, and `omega` reads `¬(P ∧ Q)`, for the end of `while a && b`. [Issue](../../issues/rules-for-an-if-that-uses-its-test.md) | rounds with an `if` | `condition.rs`, `facts.rs` |
| 4 | **A function with a theorem in the list stays closed,** in `ground` | `by ground(one_does)` | `ground` |
| 5 | **Names for the state of a loop,** as [tuples with names](../../issues/tuples-with-names.md). Built by the notation session. Underneath they are the pairs of before | goals, messages, `now.out` | `loops.rs`, printing |
| 5b | **What a loop keeps** is found where the program needs it. Built, see [section 11](#11-what-a-loop-keeps-found-by-heather) | `xs[m]` in a binary search, and what comes after a loop | `kept.rs` |
| 6 | **`follow`** | the rest: it stops at the first loop, and prints it under `where` | a step like `rw` |

1 to 4 make the four proofs short. 5 and 6 make them readable.

## 7. "Proper proof programming"

Where does one write an ordinary *function* that builds such a proof? **When several proofs have the same parts, and one wants to put them together.** In `cat` the loop keeps three things, each of a well known kind. So let "something that a loop keeps" be a value:

```heather
// Checked: loops.hthr
struct Kept(body, world, step, s) {
    says: List<B> → S → Sort,                                                        // what is true after `read` was read
    start: says([], s),
    round: ∀ read x now, says(read, now) → says(read ++ [(step(world(now), x)).fst], body(x, now)),
}

fn Kept::adds(seen: S → Text, adds: B → Text, each: …) → Kept(…)                     // something grows
fn Kept::all(fine: S → Bool, test: B → Bool, …, each: …) → Kept(…)                   // something was true each time
fn Kept::and(one, other: Kept(…)) → Kept(…)                                          // both
```

These are three small functions. `adds` proves once and for all that growing texts add up, with the laws of `++`, and `and` puts two such proofs together. The proof of `cat` is then a list of what it keeps (checked, here without the arguments that A would find by itself):

```heather
Kept::and(Kept::adds(λ now => now.out.text, shown, ?out),
    Kept::and(Kept::adds(λ now => now.errors.text, complaint, ?errors),
        Kept::all(λ now => now.fine, well, Refl(), ?fine)))
```

What is left are four goals about one round, without `so_far` and without any law of lists. Each is one part of `one_does`, and all four have the same proof.

It needs no new language: a proof is a value, so functions make proofs, and their type says that they are right. The other places where I'd write such a function:

- **For a new kind of loop.** `Loop::reads` is one: it is proved from `each_rule`, and the user never sees how. A loop that goes over two lists, or that doubles its step, gets a theorem in the same way.
- **For the parts of a large invariant.** `Walk` in union-find has four fields and three functions: `climbs`, `stays` and `ends`. The proof about the program calls them, and one can read it without knowing the fields.
- **To compute a claim, and not only its proof.** `Kept::says` is computed from the parts. Nobody writes the long `∧`.

Is `Kept` better than one `λ files now => … ∧ … ∧ …`? For three things of known kinds yes. For `Between` or `Walk`, where the parts need each other, no. I'd teach `Loop::keeps` first.

## 8. `while … keeps` in the program, and the proof beside it

They answer different questions, and both are needed:

- **What the program needs to run belongs into the program.** `xs[m]` needs `m < len(xs)`. The union-find reads `parents[at]`, and needs `at < n`. Today the program tests such facts again in each round (`hi <= n`, `at < n`), or counts down a number that only shows the end (`left`).
- **What only a theorem says belongs beside it.** That `at` is still below the same top doesn't matter to anyone who runs it.

They meet in one rule: **what the program keeps, the proof has.** `while lo < hi keeps hi <= n` puts `hi <= n` into the state. `Loop::keeps` then gives it to `?round` and `?end` as a hypothesis, next to the test. Nobody proves it twice, and the claim gets shorter: `Between` loses its field `fits`.

For union-find the line goes right through the middle:

| Fact | Who needs it | Where |
| --- | --- | --- |
| `at < n`, and every parent is below `n` | the program, for `parents[at]` | `keeps` in the program. For the parents it is best in the type: a struct with the buffer and the proof, as `Buffer(A, n)` has its length |
| No walk goes in a circle | the program, to end without a counter | `decreases depth(at)`. `depth` is a function that only proofs use, so this one needs `ghost`, or stays a counter |
| The top stays the same, the way gets shorter | the theorem | beside it, in `Walk` |

So I'd build `keeps` in programs as [its issue](../../issues/loop-invariant-in-source-k1.md) has it, with the same word and nothing else of way C. `ghost` can wait until a program needs it that isn't union-find.

**Since then** Heather finds nearly all such claims by itself, so there is no word (429 and [section 11](#11-what-a-loop-keeps-found-by-heather)). The rule is the same: what the program keeps, the proof has.

## 9. What I'd do next

1. The theorems are in the library. `checksum` gets the proof in its new order, and `lower_bound` the proof that it finds the right place, which it doesn't have yet.
2. `apply` that takes the claim from the goal, and `if on: _`. Done, see the table in section 6.
3. Then the long proof about Kruskal on lists of words. It has more loops than these four programs together, and is the first large test. Its walk to the root is done with `root_is`.

## 10. Questions

Minus answered on 2026-12-24, "build it":

- **421:** "Dunno. I like the current version. There may be a better notion, unsure." So `follow f;` is built as recommended, and nothing else should rest on its exact form. Whoever has used it in ten proofs writes down here what was in the way.
- **422:** "Aim for one name yeah, there may be nuances that need distinct names but usually you should be abstracted over caring about that." Built with a class, see section 3.
- **423, 424:** yes.
- **425, 426, 427:** as recommended.

**421. Is `follow f;` right as a step that opens `f` up to its first loop, and does nothing else?** It doesn't go into the loop, and doesn't open the functions that `f` calls.
*Recommended: yes.* The alternative is that `follow` also uses the loop's theorem, as in `follow cat keeping (λ files now => …)`. That is one line less, and one can't see where the loop's goals come from.

**422. May one name do for all loops?** `Loop::keeps` for `for x in xs`, for `for i in n` and for `while`. What the claim gets differs: `λ done now`, `λ i now`, `λ now`.

```heather
apply Loop::keeps(λ now => …);            // or Loop::while_keeps, Loop::each_keeps, Loop::count_keeps
```

*Recommended: yes.* The loop says which it is. A distinct name stays only where the proof has to say something else, and then the name says what.

**423. Does the state of a loop become a tuple with names?** `now.out` in place of `now.snd.fst`, with the names of the source. *Recommended: yes*, with the pair of today underneath, so that the old rules and their dozens of uses stay as they are. If two variables have the same name, the later one gets it, as in the source.

**424. May a proof say "the next test in the goal"?**

```heather
if less: _ { … } else { … }
```

*Recommended: yes.* `less` has the test as its type, and the editor shows it. One could write the test too, as today, and it is compared with the one in the goal. The danger is that a changed program silently changes which test is meant. Its two branches then no longer fit, and the error is there.

**425. Does `ground` leave a function closed if it is given a theorem about it?** `by ground(one_does)` uses the theorem and doesn't open `one`. `by ground(one_does, one)` does both. *Recommended: yes.* It may slow or break some proofs that rely on both, so it needs one run over the library.

**426. Is `keeps` only for what the program needs?** One *can* write all of `Between` behind `while lo < hi keeps …`, and nothing would forbid it.
*Recommended: yes, as a rule of style:* the program says what it needs to run, the theorem what it does. Then a program has as many theorems as one likes.

**427. Do we want `ghost` values,** variables that a program carries only for its proof, such as the list of files read so far in way C? *Recommended: not now.* The proofs beside the program get by without them (`through` is that list). The one place where I missed them is the end of the walk in union-find.

**429. May a loop say what it keeps, without a name?** The plain binary search has `hi <= len(xs)` in its test only because `omega` has no other way to know it:

```heather
while lo < hi && hi <= len(xs) { … }          // today
while lo < hi keeps hi <= len(xs) { … }       // what I asked for
while lo < hi { … }                           // what one would like to write
```

Minus, 2026-12-24, as the coordinating session passed it on: "I lean towards that just having to be declared in the while loop or something maybe? Thoughts? I feel like 99% of the time that should just be inferred if relevant or solved for via omega?" The trial in section 11 says that this is right: every case that the repository has is found. So the third line, and no word for now. It is built.

## 11. What a loop keeps, found by Heather

Built on 2026-12-25, in [`kept.rs`](../../crates/elab-v2-arena/src/kept.rs), after a trial with all loops of the repository. [kept.hthr](../../crates/k1-cli/tests/kept.hthr) has an example of each case, and [kept.rs](../../crates/k1-cli/tests/kept.rs) the messages.

```heather
while lo < hi {
    let m := (lo + hi) / 2;
    if xs[m] < key { lo := m + 1; } else { hi := m; }      // needs `hi <= len(xs)`, and nobody says it
}
```

**When.** Only when `omega` can't show something that a function with a loop needs, such as `m < len(xs)` for `xs[m]`. A function that checks without it isn't touched.

**How it guesses.** With `<=` and `<`, each variable that the loop changes is compared with

1. its own value at the start
2. each side of the tests: that of the `while`, and those of the `if`s in the body. For a `for`, what it goes over
3. the names in those sides, such as `n` in `i < n - j`

**If that isn't enough,** there is a second round, for a loop that starts at any place:

```heather
let mut i := from;
while i < n && xs[i] != 10 { i := i + 1; }
if from < i { xs[i - 1] } else { 0 }          // keeps `i <= max(from, n)`
```

`i <= n` isn't true at the start, since `from` can be larger. So a variable is also compared with the bound of its own test or its start, if that is farther, and downwards with `min`. That is always true at the start. Only a variable that stands alone on one side of a test gets such a guess, and only if the other side stays the same.

**What it keeps.**

1. What isn't true at the start goes. Usually fewer than ten are left.
2. The function is read again, and the rest is assumed in the body. The proofs there say what they used.
3. Only what was used has to be kept, and what those proofs use in turn. What a round breaks goes, and what had used it gets another proof.
4. The function is read a second time, with just the claims that are needed, and without one that follows from the others. In nearly all cases that is one for each loop. For `partition` in quicksort it is `i <= j ∧ j < hi`.

If something *after* the loop needs a claim, or a loop around it does, step 2 runs once more with that claim on the list. If the claim turns out wrong, the few others are settled at the end of the loop, so that what comes after it only sees those that are kept. There is no order of loops to choose: all loops of a function are guessed about at once.

### What a proof sees

The claim has to be a part of the loop's state, with its proof, since `xs[m]` in the body has that proof in it. So the state of such a loop is a record of the library, `Loop::KeptState(λ now => now.hi <= len(xs))`, with the variables and the proof. Nobody has to know:

- **`now` is still the variables.** `now.lo`, `let (lo, hi) := now;`, and `f(now)` for a function of the pair work as before. Proofs about the changed programs stayed as they were. Where one had taken `hi <= n` out of the test, or had an `if` to open, it got shorter.
- **The other way works too.** `(0, len(xs))` is a state where one is expected, and `omega` proves the claim for it.
- **`omega` knows the claim** in `?round` and `?end` of `Loop::keeps`, and after the loop.
- **It is shown** where a goal is shown:

  ```
  goal: (lo + hi) / 2 < hi
  context:
    the loop keeps: lo <= hi ∧ hi <= len(xs)          at a `?goal` in the body: all that it could keep
    now: (lo: Nat, hi: Nat), and the loop keeps now.hi <= len(xs)          in a proof about the loop
  ```

- **If the program is wrong,** the message says what was missing:

  ```
  nothing here shows that this position is in range: counterexample to k - 1 < len(xs) [len(xs) = 0, k = 1]
  It would follow if each round of the loop kept `k <= len(xs)`, which is true at the start
  ```

- **After a loop,** a message says `i < len(xs) [len(xs) = 0, i = 0]`, where it used to print the whole loop in the place of `i`.

**A narrower state.** A theorem about the loop from *any* state, as `Loop::run(f::loop(…), (row, i)) = …` for all `row` and `i`, needs the claim for `i` as a hypothesis as soon as the loop keeps one. Most proofs start where the program does and don't notice. [parts.hthr](../../bench/search/parts.hthr) has two that would, about `find_line`. So a test in a function that others prove things about is better left there until they agree.

**The danger** is a proof beside the program that uses such a fact without saying so. If the program stops needing `xs[m]`, the fact goes, and an `omega` in the proof fails. So the rule of 426 stays: what the theorem needs, it says itself, in its own claim.

### What it was good for

77 `while` and 143 `for` loops belonged to the current language. 21 tests had a part that was only there for a proof, and 11 `if`s in or after a loop always passed.

| | Found | Gone from the programs |
| --- | --- | --- |
| Tests of loops | 18 of 21. The others need something that the function has to ask for: `x < n` in `root` (twice), `j <= len(ys)` in `copy_rest` | 13. Five in [`lib/native/examples`](../../lib/native/examples/loops.hthr) stay, since they are there to show what the optimizer does with such a test |
| `if`s that always pass | 9 of 11. `count < m` in Kruskal's algorithm (twice) follows from `count <= i`, and `i` is the number of the round, which isn't in the state | 9 |

`wanders` in `loops.hthr` has a test `hi <= n` that looks like the others and that a round breaks. It isn't found, as it should be.

### What it costs

- **Nothing for a program that checks without it.**
- **Time to check, where it is needed.** The function is read about twice more: once with all guesses, and once with the claims that are needed. That is at most three times the work (`lower_bound` and `sieve` in `bench/programs`), and for `quicksort`, `heapsort` and `kruskal` about a sixth more. The trial had guessed less, since it counted the `omega` calls and not how long one takes in a body with terms such as `a[j]` ([issue](../../issues/omega-reads-the-proofs-in-a-term.md)). A program with a real mistake pays the first of the two before its error comes.
- **Nothing at run time.** The claim is a proof. The compiler's reader [says it in the code](../../crates/elab-v2-arena/src/tactics/read/facts.rs) as something `known`, which makes no instruction. So the optimizer still knows `j < n` in the sieve, and computes `n - i` once and not `n - j` in each round. And a theorem about running time gets the claim, as [the one about the sieve](../../lib/std/cost/native/sieve.hthr) does. Of the eight programs in `bench/programs` that lost a test, `lower_bound`, `heapsort`, `insertion_sort` and `kruskal_lists` have the same machine code as before, since the optimizer had dropped the test already. The other four are shorter, the sieve by half.

### What is left over

| | Example | What helps |
| --- | --- | --- |
| Two counters that go up together | `base64_lent`: `i` by 3 and `o` by 4 | A word in the head: `while i.toNat() + 2 < len(xs) keeps 3 * o.toNat() = 4 * i.toNat() { … }`. `omega` proves it, and that `o + 3 < len(to)` follows if `to` is long enough. Then that test can go too |
| A variable against the number of the round | `count <= i` in Kruskal's algorithm | The claim would have to be about both, and the state only has the variables |
| The length of a list that the loop writes to | `new[i] := 1` for a `List` | `Buffer(A, n)` has its length in the type |
| What is in a list | `up < n` in `root`, `x < n && y < n` and `road < m` in Kruskal's algorithm | Not a claim about numbers. A type that has the proof |
| What a function gives | `if lo <= m && m < hi` in quicksort, where `partition` gave `m` | Its result type says it: `→ (m: u64, inside: lo <= m ∧ m < hi)` |
| That a walk ends | `0 < left` in `root` | `decreases` with a number that only the proof has |
| `for x in &mut from` with a `return` in it | | Its state is made in another way, and nothing is guessed there |

So there is one real example for the word today. *Recommended:* leave it until there are more like `base64`.
