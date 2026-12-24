# The fast kernel: same rules, much faster

Status: **approved 2026-12-21. All seven steps of §11 are built.** "Today" below means
`a1815456e`, before any of it. Steps 4 and 7 differ from the approved plan:
[numbers](#what-changed-while-building-it), [words](#what-changed-for-words).

## 1. The design in brief

The fast kernel should be able to run Rattle's x86 model and check a compiler. Today
it can't work out `31 mod 256`, or add 1 and 1 as 64-bit words. Four changes fix
that. **They add no rules.** Built correctly, they let you prove nothing new:

1. **Evaluate lazily and share results.** Work out each argument at most once, and
   only if it's needed. A function that is called twice with the same arguments gets
   the same environment, so what its body worked out the first time is there.
2. **Real numbers.** Store numbers of any size directly, and do arithmetic on them
   directly.
3. **Packed words.** Hold a known `BitVec` as bits while computing. `BitVec` itself
   doesn't change.
4. **Compare before unfolding.** For `f(a) == f(b)`, try `a == b` first.

There are no solvers in the kernel, and it never guesses what a definition does. Each
fast operation is tied to a Heather definition by equations that the kernel checks
with its ordinary rules (§4).

The elaborator needs the same speed. It has its own evaluator, which fails on the
same sums before the kernel sees them (§8).

## 2. What I measured

I wrote a throwaway evaluator (140 dense lines, outside the repository) that runs
sums with no unknowns, using the library's own definitions as the checker exports
them. It adds the changes one at a time.

| Computation | Kernel today | + lazy sharing | + numbers | + packed words |
| --- | --- | --- | --- | --- |
| `mod(31, 256)` | out of fuel | 0.6 ms | 0.01 ms | 0.01 ms |
| `mod(255, 256)` | out of fuel | 25 ms | 0.01 ms | 0.01 ms |
| `pow(2, 20)` | out of fuel | 1.4 s | under 0.01 ms | under 0.01 ms |
| `pow(2, 64)` | the literal is refused | gave up | under 0.01 ms | under 0.01 ms |
| 24 doublings of 0 | about 14 s with extra fuel | 0.02 ms | 0.03 ms | 0.02 ms |
| 8-bit 200 to word and back | fails | 1.5 ms | 0.05 ms | under 0.01 ms |
| 64-bit add | depth limit | crashed | 0.8 ms | under 0.01 ms |
| 64-bit shift left by 13 | depth limit | crashed | 35 ms | under 0.01 ms |
| 100 rounds of shift, xor, add on 64 bits | not tried | crashed | 1.6 s | 0.4 ms |
| 1,000 rounds of the same | not tried | crashed | gave up | 4.8 ms |

What this says:

- **All three evaluation changes matter.** Laziness fixes repeated work, numbers fix
  arithmetic, and packed words make long runs of machine code practical.
- **Finished numbers must be written back** into the shared result. Without that,
  turning a 64-bit number into a word and back never finished, even with fast
  arithmetic.
- **Deep evaluation needs its own stack on the heap.** The crashes above are my
  prototype running out of the Rust stack.

The prototype checks no types, has no real fuel accounting and stops at 128 bits.
Treat its times as evidence about the approach, not as a forecast. The 64-bit
arithmetic, both mixing runs and a large remainder matched answers computed
separately in Python.

## 3. Numbers

**In terms.** A literal can have any size. Values below 2^64 stay inside the 24-byte
node as now. Larger ones go in a side table. Each number has exactly one spelling, so
comparing literals stays a direct comparison.

**While evaluating.** A number is a pair: *how many successors*, and *what's left*.

| Term | Held as |
| --- | --- |
| `5` | 5, nothing left |
| `Succ(Succ(x))` | 2, then `x` |
| `4096 + x` | 4096, then `x` |

This replaces wrapped successors. Comparing `4096 + x` with `Succ(4095 + x)` becomes
one subtraction instead of 4,096 steps. It also works when `x` is unknown, and it
doesn't look at `x`.

`+` needs no registration. Library addition unfolds to a recursion whose step only
adds a successor. The evaluator recognizes that exact step, as it already recognizes
the paired countdown in
[`value.rs`](../../crates/k1-arena/src/value.rs), and takes all the steps at once.

**The big-number code.** Heather's kernels use no outside libraries, and I'd keep it
that way. We need add, subtract, multiply, divide, compare and shift. For division,
the kernel checks each answer by multiplying back (`q * d + r == n` and `r < d`), so
a bug in the division code can't cause a wrong result.

## 4. Fast operations

### What changed while building it

The rest of this section is the plan as approved. Two things turned out simpler:

- **Nothing is registered.** There is no `#[kernel(mul)]` attribute, and proof files
  record no roles. When a definition of the right shape is added, the kernel tries the
  equations itself. If they fail, it stays an ordinary definition. A role in the file
  would have needed the same check, plus a format change and slower caching for every
  file that uses `num::nat`.
- **Only three operations need equations:** `mul`, `divmod` and `BitVec::digit`.
  Subtraction and comparisons became fast once the paired countdown could take many
  steps at once. Power multiplies once per unit of the exponent, which is enough.

**What you give up:** nothing tells you if a change to the library loses a shortcut.
Sums would just get slow again. A test checks that all three library definitions still
have theirs.

This isn't the old kernel's probing. That one classified whatever a definition
produced on special unknowns. Here the equations are fixed in advance, and terms read
off the definition are only guesses that the equations must confirm.

### How one is justified

Take `mul`. The library defines it by recursion. The kernel has native
multiplication, and is told "this constant is `mul`". Before accepting that, it checks
these equations with its ordinary rules, where `m` and `n` are **unknowns**:

```
mul(0, n)        ==  0
mul(Succ(m), n)  ==  n + mul(m, n)
```

If both hold, then `mul(300, 300) == 90000` already follows from the rules. Use the
second equation 300 times, then the first. The native version skips those steps.

This needs no new assumption about the logic. An equation on unknowns is an equality
between two functions, and applying equal functions to equal arguments is already a
rule. So the shortcut stands for a derivation that exists, just a very long one.

**This is stronger than my earlier plan.** That plan had division justified by a
theorem, plus an unproved claim that closed numbers always compute to literals.
Division can use equations too, so the claim is no longer needed.

### The first list

| Operation | Equations | Library definition |
| --- | --- | --- |
| multiply | 2 | `mul` |
| subtract (stops at 0) | 3 | `sub` |
| less or equal | 3 | `leb` |
| equal | 4 | `same` |
| power | 2 | `pow` |
| divide with remainder | 3, and one for its step | `divmod` |
| halve with remainder | 2, and two for its step | `BitVec::digit` |

`div`, `mod`, `min`, `max` and `half` are defined from these, so they become fast
without entries of their own. Bitwise operations on plain numbers aren't listed,
because the port maps Rattle's word operations to `BitVec`.

### Rules for the kernel

- **The list is fixed in the kernel.** A library picks which constant plays each role.
  It can't add a new role.
- **Each entry is checked using only entries accepted before it.** An operation never
  helps to justify itself.
- **It fires only on known numbers.** Otherwise ordinary reduction continues.
  Subtract and the two comparisons can also cancel successors that both sides share.
- **It never evaluates an argument the definition would ignore.** `mul(0, slow)` is 0
  without touching `slow`, as the
  [reduction contract](k1-reduction-contract.md) requires.
- **Registered constants take no universe parameters.**

In the library, an attribute marks the definition:

```heather
#[kernel(mul)]
fn mul(a, b: Nat) -> Nat { ... }
```

The proof file records which constant has which role. Whoever wrote the file isn't
trusted: replaying it checks the equations again.

### Why this isn't the old kernel's mistake

The old kernel ran a definition on special unknowns and classified whatever came out.
Two of those probes collided, and it accepted a proof of `False`. Here the kernel is
told which operation is meant, and it checks fixed equations through the same path as
any theorem. There is no probing code.

## 5. Machine words

`BitVec(n)` and all its proofs stay as they are. **Packing exists only while
evaluating:**

- A word whose bits are all known is held as a width and a number.
- If something matches on it, it opens one bit at a time as `BCons`.
- When the kernel has to write one down as a term, it writes `BitVec::ofNat(value)`.
  Files and the small kernel never see a packed word.

Operations are checked as in §4, using equations on the first bit:

| Operation | Checked on |
| --- | --- |
| `ofNat`, `toNat` | one bit and the rest |
| `add_bits`, `sub_bits` | one bit, the carry or borrow, and the rest |
| and, or, xor, not | one bit and the rest |
| shift by one | "the low `k` bits of `x`", itself checked bit by bit |
| shift by a count | repeated shift by one |

Multiplication and comparison already go through `toNat`, so they need no entries.
Shifts were the open question in the
[Rattle document](../native/rattle-x86-model-design.md). They work.

A word that is unknown is never opened, even if its width is known. The rules don't
allow it: `BCons(head(x), tail(x)) == x` is a theorem, not something that holds by
computation.

### What changed for words

- **Nothing names an operation**, as for numbers. A type counts as a word type if it's a
  chain of two-valued bits indexed by its length, whatever it's called.
- **The kernel has no gates and no adder.** It reads a table off the definition: what
  comes out for each combination of bits, and the next carry. Equations confirm the
  table. Adding and subtracting are the same code with different tables.
- **Shifts by one** are checked with two unknown words, one a bit longer than the other.
  The rest of the shifted word is read off the definition and confirmed.
- **When written down**, a word is its first bit and `ofNat` of the rest. A result has
  to show its constructor.
- **All bits of a word are worked out together.** This is the one place where the kernel
  may do work the definition would skip: asking for one bit of `x + y` works out both
  words. The answer can't change, but a proof could reach its limit if an unused bit is
  very expensive. The rest of the rule holds. An empty word never looks at the other
  arguments, and `f` in `zip_with(f, x, y)` runs only on pairs of bits that occur.
- **Words over 16,384 bits** aren't packed, because opening one bit by bit copies it
  each time.

## 6. The evaluator

Today a function call copies the body with the argument written into it. The new
evaluator keeps the body as it is and carries a list of what each variable stands for.

| Part | What it does |
| --- | --- |
| **Value** | A result whose outermost shape is known: function, constructor, pair, number, word, type, or something stuck on an unknown |
| **Delayed argument** | A term and its variable list. Evaluated on first use, then replaced by its value |
| **Stack** | Kept on the heap, with a limit, so deep evaluation gives an error instead of a crash |
| **Writing back** | Turns a value into a term, only when a term is needed |

Terms stay in the arena exactly as now. Values belong to checking one declaration and
are dropped afterwards.

The type checker then works on values too. Types become values, and going under a
binder adds an unknown. When two stuck terms are compared, the type of each argument
comes from the type of the head, so the kernel no longer infers it again.

### The type of an open term

The kernel remembers the type of each term while it checks one declaration. For a term with variables, that is only
right where the variables are the same ones. The key is the term, together with **the context from the innermost
variable that it mentions**. It was the whole context until 2026-12-24. A value used below a binder and beside it then
had its type worked out twice, and one inside of it four times: 20 `if`s with a `let` in each ran out of steps.

```
Γ, t, u, w    ⊢  f(t)      is remembered under   Γ, t
Γ, t, u′, w′  ⊢  f(t)      is found there
Γ, t, u       ⊢  f(t)      is another term: `t` is written as the variable one out, and above as two out
```

**Why the key says enough.** Two facts about the code, and what follows from them:

1. *A variable stands for one place in one context.* `fresh` makes a new cell for each variable, and `extend` gives the
   same environment only for the same cell on the same environment. So no two variables ever share one. (The number of a
   variable is new each time, too, but the key doesn't rest on that.) `enter_local` alone adds to the context, each time with a new variable, and it is added and taken away only at
   the inner end. So as long as a variable is in the context, everything outside of it stays as it was, and once it is
   taken away it doesn't come back. An environment is a list from the inside out and never changes either. The
   environment that ends with a variable therefore says which variables are outside of it, in which order.
2. *Inferring a type looks at the context only through the variables of the term.* `infer_node` reads the type of a
   variable, which belongs to its number (`var_ty`). It delays parts of the term in the current environment, where
   evaluation looks up the variables of that part and no others. When it writes a type back as a term (for `λ`), it
   keeps the environment with it, so the positions mean the same later.

Take a term in two contexts with the same key. The same spelling and the same environment from the innermost variable
on give each variable of the term the same number in both, by 1. The two runs then read the same things, by 2, and
infer the same type. What is farther in is a variable that the term doesn't mention, so neither run reads it.

- **What about variables that only the type mentions?** For `p: Nat → n = n`, the type of `p(0)` is about `n`, which
  isn't in the term. But `n` is outside of `p`, or `p` could not have that type. So by 1 it is in every context that `p` is in.
- **A `let`** is written `(λ u. body)(value)`. To the checker `u` is a variable like others. Its value only matters
  once the function is applied, and that is evaluation, which has environments of its own.
- **When a variable goes out of scope,** the types that mention it stay in the table, but no context ends with
  that variable again, so nothing finds them. If one were used by mistake, it would name a variable that isn't in the context:
  `quote_value` refuses to write that.
- **A key by position would be wrong:** `f(0)` has the same spelling for every `f` that is one variable out.

**How the innermost variable is known.** Each node has a bit for each variable from outside, made from those of its
parts when the node is made. A binder moves them by one. The last bit stands for all variables from 63 on. It stays
set below a binder, so for such terms the answer can be a variable farther in than the true one. That key
is longer than needed, and still right.

**Tests.** [`remembered.rs`](../../crates/k1-modules/tests/remembered.rs) lets the kernel doubt this on all of std,
x86, k1 and native. Wherever a term comes up in another context, it works the type out again
([`recheck.rs`](../../crates/k1-arena/src/recheck.rs)), and both have to be spelled the same: 12.8 million types on
2026-12-24. The random terms of [`agree.rs`](../../crates/k1-arena/tests/agree.rs) are doubted in the same way, and the
small kernel has to agree about them. A key by position, a key that is one variable too short, and a term that forgets
one of its variables are each noticed.

[`contexts.rs`](../../crates/k1-arena/tests/contexts.rs) has the same term in two places where its variables have
different types, up to 140 binders deep, and claims the wrong type for one of the two. Such a claim is *accepted* when a
type is remembered from too far out, or outlives its variable. So a mistake here isn't only refused by luck.
`scripts/kernel-mutants --kind chosen` puts in 14 such mistakes, and five for calls, and a test notices each. `scripts/kernel-damage --fast`
compares two versions of this kernel on damaged declarations of std. It can't tell anything about the far bits, since the library
hardly nests so deep.

**Another way** was built at the same time, on `claude/reader`: work out the variables of a term when its type is
first asked for, and keep them in a table. It needs no memory in the nodes and is exact for more variables. But looking
them up costs more than it saves: of the four files below, three take 0.4 to 2.1 % more instructions than without
remembering, and with the bits in the nodes none takes more than 0.2 % more.

**What it gives.** 40 `if`s with a `let` check, where 20 ran out of steps. The library has few such places, since the
elaborator writes the most common ones without a binder. All of std takes 1.4 % fewer kernel steps, and x86 1.5 %. The
time for all of it differs by less than it does from run to run. In instructions, to check one file with its imports in
the cache:

| File | Instructions |
| --- | ---: |
| `x86/Proofs/Encode/Parsed.hthr` | −9.6 % |
| `std/crypto/aes.hthr` | −0.8 % |
| `std/memory/store/table.hthr` | −0.6 % |
| `x86/Thread/Memory.hthr` | +0.2 % |

A node takes 32 bytes, and not 24. The most memory that a check of std or x86 needs changed less than it does from run
to run.

### The value of a call

The evaluator keeps one delayed argument for each open call and environment, so a call that is written twice in one body
is worked out once. Since 2026-12-24 (question 104) it goes by the environment **from the innermost variable that the
call mentions**, too. In

```heather
let rows := table(4, λ i => table(4, m(i)));
λ i j => entry(rows, i, j)
```

the value of `rows` is written out where it is used, below `i` and `j`. It mentions neither, so it is now computed once.
Before, it was computed again for each `i` and `j`, and in a recursion that multiplied.

**Why the key says enough.** It is simpler than for types, since nothing has to be inferred:

- What a call computes depends on the term, on the entries of the variables in it, and on the universes that the
  environment came with. `lookup` is the only way from a term to its environment, and it takes the entry of the variable
  that is written there. The delayed parts of a call get the same environment.
- An environment is a list from the inside out, and what it says is never changed. So the row of the innermost variable fixes
  every entry outside of it, and the universes, which are those of the end of the list.
- The same term with the same row therefore looks up the same entries. What is farther in is never looked up.

The kernel now takes two calls as equal in more cases without computing them, since they are the same delayed argument.
A wrong key would therefore be worse than for types: `a_wrong_call_would_prove_a_false_equation` in
[`recheck.rs`](../../crates/k1-arena/src/recheck.rs) damages one, and `g(0)(1) = g(0)(2)` passes.

**Tests.** `remembered.rs` doubts the calls like the types. Wherever a call was found in another environment, it is
written out in both, and has to be the same term. If somebody computed it, it is computed once more in the second one, and
has to be the same in every part. For that, calls go by their whole environment, so nothing remembered from elsewhere
gets into the comparison. On 2026-12-24 these were 27.0 million calls, 10.0 million of them computed again. A type is worked
out again without remembered calls, too. Otherwise a wrong call could hide a wrong type.

`contexts.rs` has calls whose arguments differ near, far, or only outside of the innermost variable, calls in two universes, and types
that are calls themselves. Of the 14 mistakes above and five more for calls, one says something about how far a check of the
library can be trusted: a kernel that forgets the universes of a remembered call checks all of std, x86 and native, and still accepts a function
from `Unit.{0}` to `Unit.{1}`. No test of this kernel had noticed it.

**What it gives.** The kernel takes 10.0 % fewer steps for std, 10.3 % for x86 and 6.0 % for native. One proof takes
noticeably more, `Cat::whole` with 7.5 million steps for 5.0. In time that is little: to check one file with its imports
in the cache takes 1.3 % fewer instructions for `Parsed.hthr`, 0.4 % and 0.3 % fewer for `table.hthr` and `Slots.hthr`,
and 0.7 % more for `Memory.hthr`. What counts is that no `let` can multiply the work anymore, whatever stands around it.

## 7. Comparing terms

Order of attempts for two terms of a known type:

1. Same term: equal.
2. Proof-like types (`Unit`, `Empty`, `SEq`, `SEmpty`, `Squash`): equal, with no
   evaluation. As now.
3. Functions, pairs and structures: compare by applying or projecting. As now.
4. **New:** the same definition on both sides: compare the arguments. If they match,
   stop. If not, unfold both and continue.
5. Otherwise, compare the outermost shapes.

Step 4 only adds a quick way to say yes. A "no" there never rejects anything.

It matters for proofs about programs, where both sides mention the same large
function. Today `mul(200, x) == mul(100 + 100, x)` fails with a depth error, because
the kernel unfolds both sides 200 times.

The risk is wasted work: failing on the arguments and then unfolding, at every level.
The kernel remembers its answers within a declaration and counts the work as fuel.

**Built,** in [`calls.rs`](../../crates/k1-arena/src/calls.rs), with three additions:

- **Definitions unfold one at a time, the newest first.** The two sides often start with
  different functions, where one unfolds to a call of the other. An older definition
  can't mention a newer one, so this order can't step past the call they share.
- **An attempt has a limit:** an eighth of the remaining fuel, and at most about a
  million steps. A function may ignore an argument that would never finish.
- **"Equal" answers are remembered too.** Otherwise, when a function ignores the one
  argument that differs, the rest are compared again after unfolding. Nested calls
  doubled the work at every level.

The elaborator does the same in its own
[`calls.rs`](../../crates/elab-v2-arena/src/calls.rs). An attempt there never fills in a
hole: `f(?a)` can equal `f(b)` without `?a` being `b`.

**The kernel can also say what holes must be.** In `Refl()` for `decode(encode(i)) == ?`,
often only evaluating both sides tells what a hole is. The elaborator then asks the
kernel to compare them with the holes as variables. Where one side is a hole, or stuck
on one, the kernel notes the two sides there and goes on as if they were equal:

```
next(?f(x))  ≟  next(add(x, 1))      gives back   ?f(x) ≟ add(x, 1)
```

The elaborator fills its holes from those few pairs. It used to evaluate both sides
itself, with a question to the kernel every few steps. That took longer than checking the
whole proof. The code is in [`matching.rs`](../../crates/k1-arena/src/matching.rs). It is
off whenever a declaration is checked, and the kernel then compares the filled-in sides
as it always does.

## 8. The elaborator

`elab-v2-arena` has its own evaluator in
[`conversion.rs`](../../crates/elab-v2-arena/src/conversion.rs), written the same way
as the kernel's old one. A function returning `BitVec(mod(31, 256))` fails there with
"fuel", and one returning `BitVec(mod(255, 256))` with "depth". So a faster kernel
alone wouldn't be enough.

1. **Done.** When the elaborator meets a finished term (no holes and no unknowns) that
   turns out to be expensive or deeply nested, it asks the kernel. Ordinary types
   never get that far, so they cost nothing extra. Fast multiplication and division on
   known numbers go to the kernel at once. The code is in
   [`ask.rs`](../../crates/elab-v2-arena/src/ask.rs). It remembers the answers until the
   declaration ends, also those from attempts that it undid.
2. **Later,** it runs on the same evaluator, treating holes as unknowns, and its own
   copy is deleted.

The elaborator isn't trusted, so neither step affects what you have to believe. For the
same reason it doesn't compare two finished sides of a proof. The kernel does so anyway
when it checks the declaration. Only if it refuses does the elaborator look closer, to
say where.

## 9. Fuel, memory and errors

- **Fuel counts work actually done.** Reusing a result costs 1. Today it costs as much
  as the first time, which is why `mod(63, 256)` can use up 10^18 fuel in almost no
  time.
- **Big numbers pay by size, before computing.** `pow(2, 2^40)` is refused up front
  rather than filling memory. There is a fixed maximum size as well.
- **Delayed arguments count towards a memory limit.**
- **Running out is reported as running out,** with the declaration's name and which
  limit it hit. It never says "rejected".

**This drops a guarantee.** Some tests require both kernels to run out of fuel at
exactly the same point. They'd be replaced by tests that both give the same *answer*
whenever both finish.

## 10. Checking with the small kernel

`k1` gets no fast arithmetic. It needs one change: reading numbers above 2^64 and
taking 1 away from them. Otherwise it couldn't even open a file that mentions 2^64.

Some proofs will then be too slow for it. `heather replay` should handle that openly:

- If a declaration runs out of fuel, record it as **not independently checked** and
  carry on, instead of stopping.
- End with the full list, including everything that depends on those declarations.
- Exit with a failure unless the caller asked for a partial check.

So you always know which results rest on the fast kernel alone.

## 11. Order of work

Each step lands separately, and the library must still check after each one.

| Step | Done when |
| --- | --- |
| 1. **Done.** Report limits honestly, and make `replay` continue and list what it couldn't check | an out-of-fuel proof no longer says "rejected" |
| 2. **Done.** New evaluator, **beside** the old one | both agree on every declaration in the library |
| 3. **Done.** Switch over, delete the old evaluator, count fuel by real work | `std` checks no slower than now; `mod(255, 256)` passes |
| 4. **Done.** Numbers of any size, and the first operations | the numbers column in §2 passes in the real kernel |
| 5. **Done.** The elaborator uses the kernel for finished sums | `BitVec(mod(255, 256))` works as a type |
| 6. **Done.** Compare arguments before unfolding | a proof that needs it: `mul(200, x) == mul(100 + 100, x)` passes without it, on the old kernel too, when `heather check` shares repeated terms |
| 7. **Done.** Packed words | 1,000 mixing rounds check in the real kernel |

Steps 5 and 6 can run alongside 4. Porting Rattle's *definitions* can start any time.
Running them needs step 4, and long runs need step 7.

**Tests that must exist before a step lands:**

- Each fast operation compared with ordinary reduction on small inputs, and with a
  separate big-number library on random large ones, especially around 2^64.
- Attempts to register the wrong thing, all refused: `add` as `mul`, swapped `True`
  and `False`, a definition wrong at only one number, an operation justified by itself.
- False claims about big numbers, all refused.
- Ignored arguments that would never finish, still ignored.
- The full library through both kernels.

## 12. What this adds to what you trust

| Part | Why you'd believe it |
| --- | --- |
| New evaluator | compared with the old one on the whole library, then with `k1` |
| Big-number code | small, tested against another library; division checks itself |
| Native operations | equations checked by the kernel |
| Opening and packing words | equations checked by the kernel, plus tests |

The fast kernel was 3,064 lines before this and 3,430 after step 3. It was about 4,220 after step 6 and was 4,915 after
step 7. Combining words 64 bits at a time and raising numbers to powers brought it to about 5,010. These counts
include the crate's command-line tool. Without it the kernel is 4,851 lines. I'd set a **ceiling of 5,000** and stop
to rethink if we pass it. By the first count we just have, so that conversation comes before anything more is added. On 2026-12-23 it is at 5,706 lines without the tool, 150 of them for matching holes, and the conversation is still to be had. The old kernel's shortcuts alone were about 5,600.

The argument in §4 can be proved in Lean: any function that satisfies the equations
gives the native answer on every literal. The rules it uses are already in
[`lean/k1`](../../lean/k1/README.md). That proof wouldn't cover the Rust code, but it
would settle the design.

When steps 3, 4 and 7 land, each updates the table in
[the trust base](../trust-base.md).

## 13. Decided

All three were agreed on 2026-12-21.

1. **Give up identical fuel counts between the two kernels?** I recommend yes. It
   can't be kept while also counting real work.
2. **Let `k1` read numbers above 2^64, without arithmetic?** I recommend yes. The
   alternative is that it can't open those files at all.
3. **Replace the evaluator rather than keep both?** I recommend yes. The old one stays
   only until the comparison in step 2 passes. Two for good would mean two things to
   trust.

## 14. What I checked

- 45 defining equations for the numbers and words above, by `Refl()`: all accepted by
  today's kernel. They cover every operation in §4 and §5, including division, halving
  and shifts.
- 9 equations that shouldn't hold by computation: all refused. Some are false, and
  some are true theorems that need a proof.
- One equation written as an equality of functions, the form used in §4: accepted, and
  a wrong version refused (one of the 9).
- The failures quoted in §7 and §8: run on today's build.
- The rules used in §4 are all in the Lean version of K1. I read them there, and did
  not write the proof.

That was the prototype. Results from building steps 1 to 3, the same day:

| | Result |
| --- | --- |
| Old and new checker on 17 library roots | same verdict on every declaration |
| The same on library proofs broken at random, several rounds | no disagreement |
| New checker and `k1` on 2,300 broken proofs | no disagreement, 20 at a limit |
| Kernel time | about 3 to 8 times less |
| `heather check` from start to finish | 14% less time on `std`, 21% on `c0`, 25% on `sys` |
| Library roots that check | all 28 |
| Newly passing: `mod(255, 256)`, 8-bit round trip, 64-bit `1 + 1` | accepted |
| Still out of fuel after step 3 | `pow(2, 20)`, 64-bit add and shift of large words |

The last two rows of library results were measured after merging the module-by-module
`heather check`. The old kernel also passes all 28 roots there. Several used to fail
because plain `heather check` elaborated everything in one go, so the new kernel gets
no credit for them. The sums are its own: each failed on the old kernel under the same
command.

Results from step 4:

| | Result |
| --- | --- |
| Numbers column of §2 | passes, except the 100 mixing rounds |
| Mixing rounds on 64 bits | about 20 ms and 1.07 million steps each, so 9 fit in one declaration's budget. More need step 7 |
| 400 random sums up to 1,500 bits, many near a power of two | all match Python |
| 28 of them made wrong by one | all refused |
| Each equation switched off in turn | a test fails, except for two that hold by how their terms are found |
| Library roots that check | all 28, and all of `std` imported together |
| `heather check` on `std` | about a third less time, mostly from the elaborator fix below |

**A fix in the elaborator.** It only noticed that two terms were the same when they
shared a table entry. Otherwise it unfolded both. Whether they shared one came down to
luck, and one proof in `swiss_table` passed with 0.4% of its budget left. Adding a kind
of term changed the luck, and other proofs began to fail. It now
compares terms as written before unfolding. That proof's file now needs about 2 million
steps at most, down from almost 10 million.

**Not done:** `omega` and `heather build` refuse literals of 2^64 or more, with a clear
message. Matching on a very large number in a pattern still runs out of depth.

Results from step 5:

| | Result |
| --- | --- |
| `BitVec(mod(255, 256))` as a type for `BitVec(255)`, also when the width is inferred | accepted |
| Widths such as `pow(2, 80)`, or `mul(5000, 5000) + n` with `n` unknown | accepted |
| Widths that are wrong by one | refused as a type mismatch |
| Time to check all of `std` | unchanged |

**Determinism.** Hash tables in the toolchain now use a fixed hash instead of a random
seed per run. No result depended on the seed before, and a test keeps it that way. The
elaborator's table of shared terms is now exact and starts empty for each declaration,
so a proof's cost doesn't depend on hash collisions or on what was checked before it.

Results from step 6, over all of `std`:

| | Before | After |
| --- | --- | --- |
| Elaborator steps | 559 million | 354 million |
| Kernel steps | 49 million | 45 million |
| The most expensive proof, of 10 million steps allowed | 9.4 million | 4.5 million |
| `eg_preview_spec` in `std::data::egraph`, which was the most expensive | 9.4 million | 0.13 million |
| Time to check | 20 to 22 s | 18.4 s |

`BitVec(mul(5000, n))` and `BitVec(mul(4000 + 1000, n))` are now the same type to the
elaborator, which used to run out of depth. The proofs generated for `std` didn't change.
When two such calls really do differ, the answer can still be "ran out", not "no".

Results from step 7:

| | Result |
| --- | --- |
| 1,000 mixing rounds on 64 bits | accepted, and refused with one bit of the answer wrong |
| Steps for that proof | under 0.4 million, about what one third of a round cost before |
| 20,000 rounds | accepted, in about 0.2 s more than 1,000 |
| 1,000 rounds of xorshift, which also shifts right | accepted |
| 100 rounds on 512 bits | accepted |
| Every operation on every word up to 3 bits, against `k1` | same answers |
| Words up to 512 bits, against separate code in the tests | same answers |
| 1,500 broken definitions, against `k1` | same answers, including 138 that stay fast and compute something else |
| Library roots, and the proofs generated for `std` | all 28 pass, and the proofs didn't change |
| Time to check `std` | unchanged |

A thread with an ordinary stack stops at 160 levels of nesting, so a word of about 160
bits written bit by bit is too deep there. `heather` uses larger stacks and allows 4,000
levels. Numbers are the better way to write long words either way.

Two things the design had missed:

- **Spelling.** The old kernel stored each term once, so it saw at a glance that two
  copies of `2^64 - 1` were the same. Delayed terms lose that, and the checker began
  counting. Each delayed term now gets a number for its spelling when first compared.
- **Depth.** Each level of a nested term must count once against the depth limit.
  Counting the checker's internal calls refused proofs the old kernel accepted.
