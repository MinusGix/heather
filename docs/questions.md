# Questions for Minus

What waits for a decision, and what is worth reading for it.

Answer by number, in any order: "61 yes, 65 delete them, 91 comments: …". Work goes on with the recommendation where that can be undone later.
The column "Waits" says what can't.

## Quick ones

A yes takes the recommendation. The link has the reasons.

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **61** | Does a map carry the proof that it is well formed? Then its laws need no premise, and nobody can build a broken one | Yes | The proofs about trees, maps and heaps |
| **60** | Do the arms of a `match` change the hypotheses without being asked? Today one writes `match n generalizing (h)`, and `lib/` has the word on 1,800 lines | Yes | The next work on the language |
| **62** | How does one write a tactic or a generator in Heather? | As an ordinary function that returns `Tac`. The kernel checks what comes out | Tactics in Heather |
| **66** | May a file say that something must be refused? `failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }` | Yes, after a check reports every error | |
| **63** | Does the old theory of the K0 kernel come back? It was 1,773 theorems | No. Prove those facts for K1's own rules | |
| **64** | Export proofs to Lean soon? | Yes, and Lean before Rocq | |
| **65** | What happens to the old examples and showcases? None of the 33 programs in `docs/showcase` checks | Delete what nobody brings back, keep a list of what each one showed, and test the rest | |
| **68** | Are interaction trees still a focus? | No: "steady", and mathematics in third place | |
| **69** | May four small syntax ideas be closed? They are `x \|> f`, `Result<T, enum EOF \| Unexpected(Char)>`, `type WellFormed(d: D) = …` and `instance Default<Nat> ⟨0⟩` | Yes | |
| **25** | Where are the library's checked modules kept? The first `heather build` checks the compiler's proofs, 41 seconds. With a cache in each project, each new project would wait that long | The library's in one place for all projects, a project's own in its `target/cache` | |
| **26** | `heather run` lets the kernel compute the bytes and starts them. Should it also check the written proof about them, as `heather build` does? It would take twice as long | No | |
| **180** | `ℕ` has two products: `a * b` doesn't compute under `Refl()`, and `mul(a, b)` does. Should there be one? `theorem t: 3 * 5 = 15 { Refl() }` would check | Yes. Large numbers are multiplied directly now, so the reason for two is gone | |
| **181** | What is `Divides(d, n)`: `n % d = 0`, or `∃ k, n = d * k`? | The first, as now. It can be evaluated, and `Divides::factor(h)` gives the `k` | |
| **182** | May one write `d ∣ n`, and `a ≡ b (mod n)` for `a % n = b % n`? | Yes, both | |
| **183** | Numbers mod a prime are a field without an order, where `x⁻¹` needs `¬(x ≈ 0)`. Real numbers can't have that one, since nothing decides whether a real number is zero. Is `Field` the name for the first kind, next to `OrderedField`? | Yes, and `lib/std/algebra/field.hthr` is the place for both | |
| **184** | Fast arithmetic mod `2^255 - 19`: are all limbs of a number the same size? | Yes, five of 51 bits. Ten of 26 and 25 bits in turn can come with vectors | The second multiplication |
| **185** | Does a program hold such a number as a record of five words, or as a list with a proof of its length? | A record in programs, the list inside the proofs | The first compiled version |
| **186** | Does it get a declaration of its own, `field def Fe25519 = 2^255 - 19 limbs 5 x 51;`? | No. A value `Layout { … }`, and a function that makes the program from it | |
| **240** | Should `heather verify` check a whole project again with the small kernel, without a cache? | Yes | |
| **241** | May a theorem be used above the place where it is written? You decided yes on 13 December, for the old toolchain | Inside one file, for theorems. Circles between files later, if packages need them | |
| **242** | Should `scripts/test --changed` run only the crates that depend on a change? | Yes, and the full run stays the last check | |
| **243** | Do you still use the build machine `furnace`? | If not, its issue is closed | |
| **244** | Do the areas "language" and "infrastructure" get milestones? | Yes, two: *every error is reported and names what is missing*, and *after a change to one proof the answer comes in about a second* | |

Reasons: [60 to 69](infrastructure/issue-review-2026-12.md#questions-for-minus),
[180](../issues/nat-times-sealed-in-refl.md), [181 and 182](../issues/divides-and-congruence-notation.md),
[183](../issues/division-mod-a-prime.md), [184 to 186](native/field-arithmetic-design.md#questions),
[240](infrastructure/projects-and-packaging-design.md#6-decisions-for-minus),
[241](../issues/declarations-in-any-order.md), [242](../issues/testing-architecture.md), [243](../issues/furnace-concurrent-jobs.md),
[244](../issues/enabling-area-directions.md). 25 and 26 are in the compiler design on the branch `claude/object-files`.

## Needs some thought

### 111. May `attempt` change what it is lent?

`h.attempt(λ => …)` is agreed: run a piece, and if there is no memory, get `None`. The piece only reads what is outside. The new form may change it:

```heather
h.attempt_change(&mut shop, λ shop => shop.add(r))
```

The compiler refuses the piece if it asks for memory after its first change. So after a `None`, nothing has changed.

- (a) Only `attempt`. An import into five tables then needs an extra type that carries the room for each table.
- (d) Both. *Recommended.*

Read: [the import, written three ways](native/memory-design.md#a-sixth-program-an-import-that-touches-five-tables).
Waits: nothing before the compiler's part of the memory work.

### 95. May ownership go into the compiler now?

Step 2 of the [order of work](language/ownership-k1-design.md#12-the-order-of-work-and-the-questions): a new folder `lib/native/owning/` with the check and its proof, and
[twelve operations and two types](native/place-operations.md) in `lib/native/op.hthr`, which the reader, the optimizer and the machine code share.

- (a) Yes, once those three have no objections. *Recommended.* The prototype has the check and its proof, and the later questions (45, 91, 93) don't change this step's shape.
- (b) After you have read the design closely.

Waits: everything after it, up to a `Vec` that grows in a compiled program.

### 91. May a `&mut` be copied?

```heather
let b := a;          // a: &mut Vec<u64>
b.push(1);
a.push(2);           // (a) fine, both names lead to the same vector
                     // (b) refused: `a` was given to `b`, as in Rust
```

- (a) Yes. Rings and graphs of references can be written. When a call is refused, the reason may be a copy far above it.
- (b) No. You lean to this: "if they both need mut then you've made a mistake". *Recommended.* Two references that one may use are then always apart, so nobody has to prove it for a list of them.
  Allowing copies later breaks no program.

The design has (b) now. Read: [one ring, written both ways](language/ownership-k1-design.md#4-things-that-arent-trees). With numbers as links it loses little, because their bound is proved and costs no test at run time.
One safe thing is refused: reading `xs[0]` through an older reference after `xs[i] := 2`, unless `i ≠ 0` is known.

### 45. When does one hear that a function can't be compiled as written?

```heather
fn both(xs: List<u64>) → List<u64> { sorted(xs) ++ reversed(xs) }       // both want to take `xs`. Fine in a proof
```

- (a) When it is compiled.
- (b) Always, for each function that could be compiled.
- (c) Your idea, as we understood it: a plain parameter is whichever fits. The compiler has a version that reads `xs` and one that takes it, and picks one at each call without searching. `&` or `move` at the parameter settles it.
  If neither fits, the refusal comes at that call. No copy is ever put in. *Recommended.*

The price of (c): whether `map(xs, f)` can reuse the memory depends on whether `xs` is used further down. `map(move xs, f)` settles that too.
Read: [the four functions it was worked out on](language/ownership-k1-design.md#a-plain-parameter-whichever-fits). Waits: the surface of ownership, step 5.

### 93. Traits on references

`fn sum<A: Add>(xs: List<A>)`, called with `A` as `&mut u64`, where `add` writes through its argument. `sum` doesn't know that it changes anything.

- (a) Refuse a trait on a reference if one of its methods writes. *Recommended for the start.*
- (b) Every generic function carries along what may be changed.

You said that this needs thought. Nothing will be built that depends on it. [The question in the design](language/ownership-k1-design.md#questions).

### 67. What does a program without an end mean?

- (a) A tree of results, `CoTree<B>(E)`. You agreed to it on 31 October.
- (b) `Run<S>`, which shows the state after each step. It comes from the design for files and the terminal.

They answer different questions. *Recommended:* `Run` for a `while` that needn't end, such as a server, and `CoTree` for a `partial fn` that calls itself and returns a value.
Read: [programs that may never end](language/outside-world-design.md#9-programs-that-may-never-end).

## Worth reading

In this order. The parts named are enough to object to the design.

1. **[Ownership](language/ownership-k1-design.md)**: §1, §2, the programs in §3, and §6. It has your answers now, and the compiler is built on it next.
2. **[Memory](native/memory-design.md)**: §1, §2, and in §11 the program with five tables. You have agreed to its questions, except 111.
3. **[What to bring back first](infrastructure/issue-review-2026-12.md#what-to-bring-back-first)**: fifteen things that the change of kernels lost, in order. Is the order right?
4. **[The review of the two kernels](kernel/k1-review-2026-12.md)**: "The short version" and "What is left".
5. **[A small elaborator that does a lot](elaborator/small-elaborator-design.md)**: §1, §2 and §6. It has been a proposal since 22 December.

Files that show the style of new library code. The others will be written like them:

- [gcd.hthr](https://github.com/MinusGix/heather/blob/claude/number-theory/lib/std/number/gcd.hthr) and
  [chinese.hthr](https://github.com/MinusGix/heather/blob/claude/number-theory/lib/std/number/chinese.hthr): number theory, and
  [its README](https://github.com/MinusGix/heather/blob/claude/number-theory/lib/std/number/README.md) with an example of each part
- [sums.hthr](https://github.com/MinusGix/heather/blob/claude/costs/lib/std/cost/sums.hthr): how long programs take
- [multiset.hthr](https://github.com/MinusGix/heather/blob/claude/finite/lib/std/finite/multiset.hthr): finite things

## For later

Nothing waits for these.

- [Linked views](../issues/linked-views.md): one claim, seen simply or in detail, with a proof that the views agree.
- Proof certificates that travel with a binary and are cheap to check.
- No outside linker.
- Checking properties of outside C code.

## How to keep this file

For everybody who works on Heather:

- A question for Minus goes here, as soon as it can't be settled by trying it. Give it a number that nobody uses, an example, the choices and your recommendation.
  If it has a longer text, link it.
- Say what waits for it. If nothing does, go on with your recommendation.
- When it is answered, write the answer into the design or the issue, and delete the question here. This file only has what is open.
- "Worth reading" stays short: five documents, with the parts that matter.
